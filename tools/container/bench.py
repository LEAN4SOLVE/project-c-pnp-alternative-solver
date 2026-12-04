#!/usr/bin/env python3
"""Re-measure the build levers after any toolchain or hardware change.
   usage: python3 tools/container/bench.py [--cold]
   --cold drops the page cache first (needs root) so the prewarm lever is visible.
   Writes a table in the same shape as tools/container/BENCH.md."""
import os, resource, subprocess, sys, time, shutil
R = os.environ.get("PROJC_ROOT", "/home/claude/lean/projc")
PROBE = os.path.join(R, "Bench.lean")

def write_probe(n=160):
    out = ["import Base\n", "namespace FableBench\n"]
    for i in range(n):
        out.append(f"""
theorem bench_{i} (x y z : ℝ) (h1 : x + {i+1} * y ≤ z) (h2 : 0 ≤ y) (h3 : 0 ≤ x) :
    x ≤ z + {i+1} * y := by
  nlinarith [h1, h2, h3, sq_nonneg (x - y), sq_nonneg (x + y), mul_nonneg h3 h2]
""")
    out.append("\nend FableBench\n")
    open(PROBE, "w").write("".join(out))

def run(label, thr, extra):
    env = dict(os.environ); env["PATH"] = "/root/.elan/bin:" + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(thr)
    b0 = resource.getrusage(resource.RUSAGE_CHILDREN); t0 = time.time()
    p = subprocess.run(["lake", "env", "lean"] + extra + ["Bench.lean"],
                       cwd=R, env=env, capture_output=True, text=True)
    w = time.time() - t0
    b1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (b1.ru_utime - b0.ru_utime) + (b1.ru_stime - b0.ru_stime)
    print(f"{label:<42s} thr={thr:<2d} wall={w:7.1f}s cpu={cpu:7.1f}s "
          f"par={cpu/max(w,1e-3):4.2f}x peakRSS={b1.ru_maxrss/1024:6.0f}MB rc={p.returncode}")
    return w

def prewarm():
    t0 = time.time()
    subprocess.run("find %s/.lake/packages %s/.lake/build/lib -name '*.olean' -type f -print0 "
                   "| xargs -0 -P 4 -n 64 cat > /dev/null 2>&1" % (R, R), shell=True)
    print(f"{'prewarm .olean':<42s} {time.time()-t0:7.1f}s")

write_probe()
if "--cold" in sys.argv:
    subprocess.run("sync; echo 3 > /proc/sys/vm/drop_caches", shell=True)
    print("page cache dropped")
    run("cold, no prewarm", 2, [])
    subprocess.run("sync; echo 3 > /proc/sys/vm/drop_caches", shell=True)
    prewarm()
    run("cold, after prewarm", 2, ["-D", "linter.all=false"])
prewarm()
for thr in (1, 2, 4):
    run("warm, default opts", thr, [])
run("warm, linters off", 2, ["-D", "linter.all=false"])
run("warm, Elab.async=false", 2, ["-D", "Elab.async=false"])
os.remove(PROBE)
