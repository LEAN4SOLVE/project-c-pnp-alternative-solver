"""Compute terminal dependency components and reachable declared axioms for every active theorem."""
import argparse
from array import array
import csv
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def components(adj, reverse):
    """Kosaraju's algorithm with iterative DFS, including cycles through constructors."""
    visited = bytearray(len(adj))
    finish = []
    for start in range(len(adj)):
        if visited[start]:
            continue
        visited[start] = 1
        stack = [(start, iter(adj[start]))]
        while stack:
            v, edges = stack[-1]
            for w in edges:
                if not visited[w]:
                    visited[w] = 1
                    stack.append((w, iter(adj[w])))
                    break
            else:
                finish.append(v)
                stack.pop()
    component = [-1] * len(adj)
    groups = []
    for start in reversed(finish):
        if component[start] >= 0:
            continue
        tag = len(groups)
        group = []
        pending = [start]
        component[start] = tag
        while pending:
            v = pending.pop()
            group.append(v)
            for w in reverse[v]:
                if component[w] < 0:
                    component[w] = tag
                    pending.append(w)
        groups.append(group)
    return component, groups


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with gzip.open(ROOT / "ledger/DEPENDENCIES.json.gz", "rt") as stream:
        graph = json.load(stream)
    names = graph["names"]
    kinds = graph["kinds"]
    adj = [array("I", sorted(set(row[2] + row[3] + row[4]))) for row in graph["nodes"]]
    reverse = [array("I") for _ in names]
    for v, edges in enumerate(adj):
        for w in edges:
            reverse[w].append(v)
    component, groups = components(adj, reverse)
    deps = [set() for _ in groups]
    for v, edges in enumerate(adj):
        c = component[v]
        deps[c].update(component[w] for w in edges if component[w] != c)
    sinks = [c for c, out in enumerate(deps) if not out]
    terminal = {c: j for j, c in enumerate(sinks)}
    ax = [i for i, row in enumerate(graph["nodes"]) if kinds[row[0]] == "axiom"]
    ax_index = {v: j for j, v in enumerate(ax)}
    terminal_bits = [0] * len(groups)
    axiom_bits = [0] * len(groups)
    depth = [0] * len(groups)
    for c in reversed(range(len(groups))):
        if c in terminal:
            terminal_bits[c] = 1 << terminal[c]
        for v in groups[c]:
            if v in ax_index:
                axiom_bits[c] |= 1 << ax_index[v]
        for child in deps[c]:
            assert child > c
            terminal_bits[c] |= terminal_bits[child]
            axiom_bits[c] |= axiom_bits[child]
            depth[c] = max(depth[c], 1 + depth[child])
    # Stable groups of base dependencies; a terminal component can have several names.
    sink_labels = [" ".join(sorted(names[v] for v in groups[c])) for c in sinks]
    terminals = sorted(range(len(sinks)), key=sink_labels.__getitem__)
    # Independently trace individual declarations without using condensation results.
    # Validate both kinds of root and distinguish self-loops from endpoints.
    probes = ["energy_is_expected_violations", "xor3Cnf_iff_parity", "s164_local_parity_extraction_incomplete",
              "ResidualDiagram.replay_exact", "s170_affine_sample", "s170_equality_cut_width",
              "CoverSimulation.lower_bound_transfers", "s172_wellFounded_closure", "s173_charge_count"]
    by_name = {name: i for i, name in enumerate(names)}
    for name in probes:
        start = by_name[name]
        reached = {start}
        pending = [start]
        while pending:
            v = pending.pop()
            for w in adj[v]:
                if w not in reached:
                    reached.add(w)
                    pending.append(w)
        expected_ax = sum(1 << ax_index[v] for v in reached if v in ax_index)
        expected_roots = {terminal[component[v]] for v in reached if component[v] in terminal}
        assert axiom_bits[component[start]] == expected_ax
        assert terminal_bits[component[start]] == sum(1 << i for i in expected_roots)
    result = args.output / "theorem-roots.tsv"
    with result.open("w") as stream:
        w = csv.writer(stream, delimiter="\t", lineterminator="\n")
        w.writerow(["registry_id", "theorem", "longest_component_path", "terminal_components", "reachable_axiom_nodes"])
        for number, v in sorted(graph["registry"].items(), key=lambda z: int(z[0])):
            c = component[v]
            w.writerow([number, names[v], depth[c],
                        " | ".join(sink_labels[i] for i in terminals if terminal_bits[c] >> i & 1),
                        " ".join(names[v] for j, v in enumerate(ax) if axiom_bits[c] >> j & 1) or "(none)"])
    meta = {"canonical_sha256": graph["canonical_sha256"], "declarations": len(names),
            "components": len(groups), "cyclic_components": sum(len(g) > 1 or g[0] in adj[g[0]] for g in groups),
            "terminal_components": len(sinks), "active_theorems": len(graph["registry"]), "independent_traversals": probes}
    (args.output / "roots-summary.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(meta)


if __name__ == "__main__":
    main()
