exec(open('comp.py').read().split('# ---------- battery ----------')[0])
import random
random.seed(11)
cats={'both':0,'sos_only':0,'pc_only':0,'NEITHER':0}
neither=[]
tot=0
for trial in range(60000):
    n=random.randint(6,13); m=random.randint(int(1.6*n),int(3.2*n))
    cl=[[(v,random.randint(0,1)) for v in random.sample(range(n),3)] for _ in range(m)]
    if sat(n,cl) is not None: continue
    tot+=1
    s = sos2_refutes(n,cl) is not None
    p = min_pc_degree(n,cl,4) is not None
    if s and p: cats['both']+=1
    elif s: cats['sos_only']+=1
    elif p: cats['pc_only']+=1
    else:
        cats['NEITHER']+=1
        if len(neither)<3: neither.append((n,cl))
    if tot>=400: break
print(f"UNSAT instances tested: {tot}")
for k,v in cats.items(): print(f"  {k:10} {v:4}  ({100*v/tot:.1f}%)")
if neither:
    n,cl=neither[0]
    print(f"\nFIRST INSTANCE DEFEATING BOTH LENSES: n={n} k={len(cl)} maxdeg={max(degs(n,cl))}")
    print("  clauses:", cl)
    print("  SOS2(+parity):", sos2_refutes(n,cl), " PC deg<=4:", min_pc_degree(n,cl,4))
    print("  PC deg 5:", pc_refutes(n,cl,5))
