#!/usr/bin/env python3
"""Build and query the dependency graph of the canonical Lean module. Signed GPT Astra · 2026-11-25T05:40:47Z."""
import argparse
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'ledger' / 'DEPENDENCIES.json.gz'
LEAN_PROBE = 'import ProjectC\nimport Lean.Util.FoldConsts\nopen Lean\n\nrun_cmd do\n  let env ← getEnv\n  let some target := env.getModuleIdxFor? ``claimLedger | throwError "ProjectC was not imported"\n  let localNames := env.constants.toList.filterMap fun (n,_) =>\n    if env.getModuleIdxFor? n == some target then some n else none\n  let out ← IO.FS.Handle.mk "OUTPUT_PATH" IO.FS.Mode.write\n  let kind : ConstantInfo → String\n    | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom"\n    | .opaqueInfo _ => "opaque" | .recInfo _ => "recursor" | .inductInfo _ => "inductive"\n    | .ctorInfo _ => "constructor" | .quotInfo _ => "quotient"\n  let ledgerNames := claimLedger.flatMap (fun item => item.lean)\n  let mut pending := (localNames ++ ledgerNames).toArray\n  let mut seen : Std.HashSet Name := {}\n  while !pending.isEmpty do\n    let n := pending.back!\n    pending := pending.pop\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.find? n | continue\n    let origin := match env.getModuleIdxFor? n with\n      | some i => if i == target then "ProjectC" else toString env.header.moduleNames[i.toNat]!\n      | none => "Lean kernel"\n    out.putStrLn s!"N\\t{n}\\t{kind ci}\\t{origin}"\n    let structural : List Name := match ci with\n      | .inductInfo v => v.ctors\n      | .ctorInfo v => [v.induct]\n      | .recInfo v => v.all\n      | _ => []\n    let groups := [("type",ci.type.getUsedConstants.toList),\n      ("body",((ci.value? (allowOpaque := true)).map (fun e => e.getUsedConstants.toList)).getD []),\n      ("structure",structural)]\n    for (tag,deps) in groups do\n      for dep in deps do\n        out.putStrLn s!"E\\t{n}\\t{tag}\\t{dep}"\n        if !seen.contains dep then pending := pending.push dep\n  for item in claimLedger do\n    out.putStrLn s!"C\\t{item.id}\\t{repr item.status}\\t{String.intercalate "|" (item.lean.map toString)}"\n  out.flush\n'


def build(lake_dir):
    source = ROOT / 'lean' / 'ProjectC.lean'
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        if (lake_dir / 'ProjectC.lean').resolve() == source.resolve():
            # Lake's trace checks the source and dependencies before reusing the audited module.
            subprocess.run(['lake', 'build', 'ProjectC'], cwd=lake_dir, check=True)
        else:
            # A caller may provide a separate Mathlib project as the build environment.
            (work / 'ProjectC.lean').write_bytes(source.read_bytes())
            subprocess.run(['lake', 'env', 'lean', '-R', str(work), '-o', str(work / 'ProjectC.olean'),
                            str(work / 'ProjectC.lean')], cwd=lake_dir, check=True)
        edges = work / 'edges.tsv'
        probe = work / 'Inspect.lean'
        probe.write_text(LEAN_PROBE.replace('"OUTPUT_PATH"', json.dumps(str(edges))))
        inherited = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                            cwd=lake_dir, text=True).strip()
        compiler = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=lake_dir, text=True).strip()
        subprocess.run([compiler, str(probe)], cwd=lake_dir, check=True,
                       env={**os.environ, 'LEAN_PATH': str(work) + os.pathsep + inherited})
        pack(edges, source)


def pack(raw, source):
    metadata = {}
    claims = {}
    with raw.open() as stream:
        for line in stream:
            row = line.rstrip('\n').split('\t')
            if row[0] == 'N':
                _, name, kind, module = row
                metadata[name] = (kind, module)
            elif row[0] == 'C':
                _, number, status, handles = row
                claims[number] = [status.removeprefix('ClaimStatus.'), handles.split('|') if handles else []]
    names = sorted(metadata)
    ids = {name: index for index, name in enumerate(names)}
    modules = sorted({module for _, module in metadata.values()})
    kinds = sorted({kind for kind, _ in metadata.values()})
    nodes = [[kinds.index(metadata[n][0]), modules.index(metadata[n][1]), [], [], []] for n in names]
    slots = {'type': 2, 'body': 3, 'structure': 4}
    with raw.open() as stream:
        for line in stream:
            if line.startswith('E\t'):
                _, name, role, dest = line.rstrip('\n').split('\t')
                nodes[ids[name]][slots[role]].append(ids[dest])
    for node in nodes:
        for edges in node[2:]:
            edges.sort()
    # Stable IDs in the source registry use the user-facing theorem name.
    # Lean qualifies private helpers with the declaring module and a scope number.
    private = collections.defaultdict(list)
    for name in names:
        match = re.fullmatch(r'_private\.ProjectC\.\d+\.(.+)', name)
        if match:
            private[match[1]].append(name)
    registry = {}
    for ln in (ROOT / 'ledger/REGISTRY.tsv').read_text().splitlines()[1:]:
        number,name,*_ = ln.split('\t')
        if name in ids:
            registry[number] = ids[name]
        elif len(private[name]) == 1:
            registry[number] = ids[private[name][0]]
        elif private[name]:
            raise ValueError(f'Ambiguous private registry entry {number}: {name}')
    qrows = (ROOT / 'ledger/OPEN_QUESTIONS.tsv').read_text().splitlines()[1:]
    questions = {}
    for row in qrows:
        number, items, sheets, category, answered, proof, handles, why, question = row.split('\t')
        tokens = re.findall(r"[\w.']+", handles)
        questions[number] = {'items':items, 'question':question, 'references':handles,
                             'matched':sorted({ids[n] for n in tokens if n in ids})}
    data = {'schema':1, 'generator_signer':'GPT Astra', 'generator_utc':'2026-11-25T05:40:47Z', 'canonical_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'kinds':kinds, 'modules':modules, 'names':names,'nodes':nodes, 'registry':registry,
            'claims':{k:[status,[ids[n] for n in refs]] for k,(status,refs) in claims.items()},
            'questions':questions}
    payload = json.dumps(data, ensure_ascii=False, separators=(',',':')).encode()
    with ARCHIVE.open('wb') as out:
        with gzip.GzipFile(fileobj=out, filename='', mode='wb', compresslevel=9,mtime=0) as gz:
            gz.write(payload)
    print(f'{len(names)} declarations, {sum(len(e) for node in nodes for e in node[2:])} typed edges')


def report(args):
    with gzip.open(ARCHIVE, 'rt') as stream:
        data = json.load(stream)
    names, nodes, modules = data['names'], data['nodes'], data['modules']
    ids = {name:index for index,name in enumerate(names)}
    project = modules.index('ProjectC')
    if args.subject.startswith('claim:'):
        status, roots = data['claims'][args.subject[6:]]
        print('Ledger status', status)
    elif args.subject in data['questions']:
        q = data['questions'][args.subject]
        print(q['question'])
        print('Recorded references', q['references'])
        roots = q['matched']
    elif args.subject.startswith('#'):
        number = args.subject[1:]
        if number not in data['registry']:
            retired = {'157': 'shield_refutes_half_volume', '246': 'shield_refutes_eighth'}
            if number in retired:
                raise SystemExit(f'Retired positive placeholder. Query {retired[number]} for its refutation.')
            raise SystemExit(f'Unknown or retired registry ID {number}')
        roots = [data['registry'][number]]
    else:
        if args.subject not in ids:
            raise SystemExit(f'Unknown declaration {args.subject!r}')
        roots = [ids[args.subject]]
    for i in roots:
        print('Root', names[i])
    if args.reverse:
        reverse = collections.defaultdict(list)
        for src, node in enumerate(nodes):
            for slot in range(2,5):
                for dest in node[slot]:
                    reverse[dest].append((src,slot))
    seen = set(roots)
    queue = collections.deque((i,0) for i in roots)
    while queue:
        src, depth = queue.popleft()
        if args.depth is not None and depth >= args.depth:
            continue
        edges = reverse[src] if args.reverse else ((j,slot) for slot in range(2,5) for j in nodes[src][slot])
        for dest, slot in edges:
            external = nodes[dest][1] != project
            if external and not args.external:
                continue
            print(depth+1, names[src], ['type','body','structure'][slot-2], names[dest], sep='\t')
            if dest not in seen:
                seen.add(dest)
                queue.append((dest, depth+1))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='command', required=True)
    b = sub.add_parser('build', help='Regenerate from the canonical source and the pinned Mathlib project')
    b.add_argument('--lake-dir', type=Path, default=ROOT/'lean')
    q = sub.add_parser('show', help='Trace a declaration, #stable-ID, claim:ID or Q-number')
    q.add_argument('subject')
    q.add_argument('--depth', type=int, help='Limit traversal to this many edges')
    q.add_argument('--reverse', action='store_true', help='Find dependents')
    q.add_argument('--external', action='store_true', help='Include reachable Lean and Mathlib declarations')
    args = p.parse_args()
    if args.command == 'build':
        build(args.lake_dir.resolve())
    else:
        report(args)
