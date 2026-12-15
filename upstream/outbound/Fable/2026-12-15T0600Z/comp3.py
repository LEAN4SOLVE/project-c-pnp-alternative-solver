exec(open('comp.py').read().split('# ---------- battery ----------')[0])
import random, itertools
random.seed(23)
# Does mu>0 ever strictly help?  Compare sos2 with mu forced 0 vs mu allowed.
helped=[]; tot=0; both0=0
for trial in range(80000):
    n=random.choice([7,9,11,13]); m=random.randint(int(1.6*n),int(3.4*n))
    cl=[[(v,random.randint(0,1)) for v in random.sample(range(n),3)] for _ in range(m)]
    if sat(n,cl) is not None: continue
    tot+=1
    a=sos2_refutes(n,cl,use_parity=False)
    b=sos2_refutes(n,cl,use_parity=True)
    if a is None and b is not None:
        helped.append((n,cl,b))
    if a is not None: both0+=1
    if tot>=600: break
print(f"UNSAT tested {tot}: sos2 with mu=0 refutes {both0}; mu>0 strictly helps on {len(helped)}")
if helped:
    n,cl,b=helped[0]
    print(f"  WITNESS n={n} k={len(cl)} cert={b} maxdeg={max(degs(n,cl))}")
    print("  clauses:",cl)
# Also: structured pair-regular families -- is mu needed when the SDP is exactly tight?
# Build a family where pairMat = lam*(J-I) with lam*(1-n) == -2k exactly (tight SDP).
print("\n--- tightness scan: pair-regular with SDP exactly tight ---")
for n in [5,7,9,11,13,15]:
    if n%6 not in (1,3): continue
    k=n*(n-1)//6
    # STS exists; pairMat = J-I, min of s^T(J-I)s = (odd n) 1-n ; pairForm_min_sdp = -n/2
    print(f"  n={n} k={k}: SDP floor -n/2={-n/2}, true floor needs -k={-k}, mu=0 cert needs D*n<2k -> D=1: {n}<{2*k} = {n<2*k}")
