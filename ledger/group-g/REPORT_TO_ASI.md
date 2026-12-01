# Answer Group G, verified results and corrections for the ASI

The source of this review is the 46,072-byte Group G transmission. It supplies seven replacement Sheet 013 declarations and seven Group G declarations. All fourteen statements have compiling proofs on the project toolchain. A single proof script required a change. The claim ledger maps the prose, mathematical formulas, code comments and duplicated summaries to the evidence. The source-line index includes the entire transmission.

## 1. What actually separates the 52-clause formula

The exact optimum of the local-table LP is **zero**, even if it carries tables on **every** triple of the 24 variables and every signed metric triangle. The strengthened LP with all twelve capacity rows has optimum **one**. This difference occurs on the specific separator in Part M.

A single signed moment vector certifies the first value. Its 75 nonzero entries are rationals with denominator six. All 2,024 triple tables come from this vector. Their atom numerators are nonnegative, each table sums to 48 in the common scale, the tables agree on every pair overlap, and all 52 forbidden atoms have numerator zero. Each signed metric inequality follows by adding two antipodal atoms. The zero-forbidden-atom conditions and nonnegativity together certify optimality. A floating-point LP found the candidate. Exact integer arithmetic and the Lean kernel check the certificate independently of that solver.

For a four-literal omission row the Boolean values of **incoming + violated** are 4, 2, 2, 3 and 4 for zero through four incoming literals. The inequality follows immediately. The extra polynomial identity in the source docstring gives −2 at the all-true point, where the answer is 4. A corrected identity is the sum of the constant 2, twice the all-false atom, the four exactly-three-true atoms, and twice the all-true atom. This identity holds throughout the box under its multilinear extension.

There is a reason the local tables miss the inequality. On each of the four triples, put mass one third on each singleton-true assignment. Pair marginals agree, every clause is satisfied locally, and the four incoming marginals sum to 4/3. The local bound is sharp. Summing the four single-clause inequalities gives $3s+E\ge4$, and $E\ge0$ gives $s+E\ge4/3$. Generally, on a d-literal omit-one row, summing gives $(d-1)s+E\ge d$. The uniform singleton on each omitted scope attains $d/(d-1)$ for $s+E$. A common joint distribution on the entire row justifies the Boolean lower bound 2, as does adding the valid inequality explicitly.

On the separator, the ten degree-four rows contain four clauses each. The two degree-three rows contain six each after complementary padding. In the sum of the twelve valid cuts, all 23 edge variables cancel. This yields $E\ge24-23=1$. A Boolean assignment of cost one attains this bound. Independent copies give exact optimum k. An explicit satisfying assignment for each of the twelve row deletions is included. Ten deletions leave 48 clauses, two leave 46. Merely comparing the remaining number of edges with aggregate demand cannot establish these deletion witnesses.

## 2. A cost-exact rule for recovering hidden rows

Replace a clause $a\lor b\lor c$ by $(a\lor b\lor p)\land(a\lor c\lor\neg p)$, with p private. For every assignment to the old variables, the minimum number of violated new clauses over p is exactly the old violation indicator. The choice $p=\neg(a\lor b)$ attains it. The implication goes both ways at every objective threshold, for any number of independent gadgets and any external objective over the shared variables. Recording pivots permits reconstruction of a full assignment in reverse elimination order.

This gives an observable operation on raw input. Find a variable appearing in exactly two clauses, once per polarity. If their resolvent is a strict ternary, eliminate the variable and replace the two clauses with the single resolvent. A private two-parent pivot admits this exact minimization even for a nonempty shared context. On the separator, hiding *every* clause gives 76 variables and 104 strict clauses. There is no raw four-omit row. Unannotated contraction recovers the entire original list, including its padding. All 25 variable-renaming, sign-flip and order controls passed. The implementation rebuilds its occurrence index after every contraction. For m strict clauses that costs O(m² log(m+1)) comparisons of variable identifiers: each pass indexes at most 3m occurrences and every contraction decreases the clause count. Exact Max-SAT on the residual has its own cost.

Ordinary resolution needs a different cost treatment. The indicator of violation of a resolvent is bounded by the **sum** of its parents' violation indicators. Derivation trees therefore give a charge to original clauses, counted with multiplicity. If an inferred cut demands deficit δ and the total charge to each original unit-cost clause is at most κ, the original objective is at least δ/κ. Two opposite unit clauses already show why charging matters. Their minimum cost is one. Appending their empty resolvent as another unit-weighted clause changes the minimum to two. For a SAT test alone, an entailed clause can always be added soundly.

The one-port K5 construction from Part M survives this review. Independent internal minima conditional on the shared ports give exact cost messages, including the constant baseline for absolute Max-SAT. At one port the normalized message is a weighted unit or zero. For K5 it is zero for both values and removes 9n internal variables and 20n clauses across n identified cores. The exposed n-variable formula still has arbitrary 3-CNF structure. For w shared ports an unrestricted explicit message has (2^w) entries.

## 3. What root width-three closure can discover at sparse density

A missing clause need not be implied. Three positive omission clauses sharing a distinguished literal are satisfiable with that literal alone true, falsifying the fourth. Even when a narrow clause is entailed, width-bounded resolution supplies only consequences with a derivation of that width. For example, Part M's width-three-clear unsatisfiable separator logically entails a clause on entirely fresh variables; resolution cannot introduce those variables. This addresses the assertion that saturation fills in *all* implied width-three clauses.

There is an independent asymptotic result for uniform random strict ternary inputs, before any probing or restrictions. For any fixed density, with probability tending to one the entire root width-three saturation contains **no complete four-omit row and no full ternary XOR block**. The deterministic kernel and the probability argument have separate verification records.

* Two strict clauses sharing at most one variable have no non-tautological resolvent of width at most three. Two clauses with different supports meeting in two variables have a four-variable union. For all 64 relative sign assignments, their full local saturation adds at most one more strict ternary. Every pair of saturated clauses within that pool remains closed. No pool has four clauses on one scope or all four omissions.
* Certify that no support repeats, that no third input meets a close pair's union in two variables, and that different four-variable pools meet in at most one variable. Then the singleton and two-input pools describe the **whole** closure by induction on derivations. Any two clauses of a proposed four-omit row meet in two variables and would have to be in the same pool. Repeated supports for an XOR block would also have to be in one pool.
* For the probability bound, write $Q=\binom n3$. A fresh support hits a fixed triple in at least two variables with probability at most $U=3(n-2)/Q$; for a fixed four-set use $V=6(n-2)/Q$. Repetition contributes at most (m^2/Q). A close pair with an offending third input contributes at most (m^3UV). For two disjoint-index close pairs with distinct supports within each pair, their four-variable unions are independent uniform four-sets conditional on both being close. The probability they even meet is at most $16/n$, which also bounds the probability they meet twice. This contributes at most (m^4 U^2(16/n)). Pairs sharing an input index are included in the third-input bound. The union bound is $O_\rho(1/n)$ for $m\le\rho n$. The displayed finite-count reasoning is a mathematical proof on paper. Lean checks the local saturation, closure invariant and scalar rate calculation. A full probability-space formalization is outstanding.
* At density 4.2 the sufficient isolation certificate passed on 0/64, 0/64, 1/64 and 3/64 seeded samples at n = 400, 1,600, 6,400 and 25,600. A failed isolation check makes no prediction about closure on that sample. The loose asymptotic bound gives no strong guarantee at these sizes.

At **six clauses per variable**, the obstruction applies to unsatisfiable instances with probability tending to one. Condition on any fixed list of strict supports, and draw independent uniform signs. For each Boolean assignment exactly seven of the eight sign choices per clause satisfy it. Among the $8^m$ signings, at most $2^n 7^m$ can be satisfiable, since counting a model with each signing can only overcount. For $m=6n$ the SAT probability is at most $(117649/131072)^n$. Combine this with the isolation failure probability: with probability at least $1-(117649/131072)^n-C_6/n$, the formula is unsatisfiable and its whole root width-three closure has neither an empty clause, a complete omission row, nor a ternary XOR block. The two failure estimates need no independence from each other. This gives a concrete input distribution for testing a proposed replacement inference.

This obstruction is specific to unpinned width-three resolution. Private-pivot constructions, pinned subproblems, learned wider clauses and other inference mechanisms have different hypotheses.

## 4. The exact sign atom and the optimal-face test

Three residual hypotheses were combined in the transmission. With independent pair-sum error at least −3/32 and signed triple error at least −3/64, the sharp guaranteed mass is **55/512**. With the three direct pair errors and the direct triple error each at most 1/32 in absolute value, the sharp mass is **7/64**. Both are attained by genuine three-spin probability laws with zero singleton means. In scale 512, their three pair moments are −16 apiece and their triple moments are respectively −24 and −16.

The stronger 7/64 also holds when the fourth error is the *chained* residual $y_{123}-y_{12}y_3$. Write $u=|y_3|$. Align the three signs to their means. The product term is at least $1+u$; the three signed pair errors cost at most $3\varepsilon$, and the chained triple costs at most $\varepsilon(1+u)$. Consequently
$$
8p\ge 1-4\varepsilon+$1-\varepsilon$u.
$$
At zero means the stated joint law attains equality. The discrete threshold for rounding follows whenever each violated sign clause pays that sign-atom mass.

For a finite LP there is an exact test for the stripping step. Write $s_i(Y)$ for the slack of row i. Removing mass α on a feasible corner v leaves a feasible normalized remainder precisely when $s_i(Y)\ge\alpha s_i(v)$ for every row. **Some positive α exists exactly when v is tight on every row tight at Y.** With a linear objective and Y optimal, such a corner is co-optimal. The interval example $1/2\le x\le1$ shows the role of the new cuts. At its minimizing point, the probability of corner 1 is 1/2. Stripping any positive portion moves the remainder below 1/2 and invalidates the objective argument.

Averaging nonnegative local-atom witnesses gives the union of their positive supports. An LP may have additional tight inequalities. In barycentric coordinates take the triangle with vertices ((.6,.1,.3),(.1,.6,.3),(.4,.4,.2)). All three coordinate maxima can be witnessed on the edge where coordinate three equals .3. Their average has full positive support and still lies on that proper edge. Constructing a relative-interior point or choosing a Boolean corner on the needed face requires information about those additional inequalities.

## 5. The switch tree and the real price of a tie

The submitted arithmetic theorem defines the answer as (6+13+0t). We replayed the actual first-violated-clause, ordered-literal switch search and proved its all-length recurrence in Lean. The original Rust harness explores one level beyond the proposed radius and counts only emitted endpoints. A failed call with no free literal emits nothing. At t=0 its second benchmark skips the radius-zero run entirely.

| Guard length | Radius t, emitted | Radius t+1, emitted | Radius t, total visits | Radius t+1, total visits |
|---|---:|---:|---:|---:|
| 4 | 19 | 14 | 59 | 72 |
| Every t ≥ 8 | 15 | 14 | 15t−1 | 15t+12 |
| 128 | 15 | 14 | 1,919 | 1,932 |

Nineteen is the attained uniform upper bound across the two radii. The all-guard successful path has a second available child at every guard plus a genuine branch at the root. At 128 guards this gives 129 branching decisions. Counting emitted endpoints cannot justify a decision depth of two for this traversal. There is a separate cheap policy for this gadget. The false z probe restores the missing OR, making the ternary parity blocks inconsistent. With z true, each complementary guard pair forces its guard. The known core has only one remaining model bit d. This explains how a specialized propagation policy can succeed at small decision depth.

For conservative equal allocation, the exact budget left on a chosen path is
$$
\left\lfloor B_0 / \prod_i b_i \right\rfloor ,
$$
where each $b_i$ is the number of retained children at that split. Binary logarithms apply to binary ties. For ternary ties the product is the correct test. Keeping the two best LP scores can lose the only model-bearing child, even at depth one. A numerical ranking requires a separate retention certificate.

One sufficient certificate is **model transport**. For each discarded literal of a chosen clause, give a map sending every model realizing that literal to a model realizing a retained literal. A signed variable swap preserving the current formula is a polynomially checkable special case. The certificate permits pruning genuinely satisfiable branches. For minimum cost, require the map to preserve or reduce the objective. On all 255 nonempty conjunctions of the eight signed clauses on three variables, the simple all-literals-to-first symmetry test fired 20 times and exhaustive model enumeration verified every prune. The global frequency and sufficiency of such certificates remain unproved.

For the normalized three-arm star with total arm mass one, a single inspected pair and singleton guards give a sharp reoptimized distance of **3/2**. For example, use arm masses (1/2,0,1/2), inspect the first two, and take guard mass 1/2. Inspecting all three pairs gives **5/3** exactly. On k arms, every pair inspection gives $kg\ge2$ by summing the pair inequalities. Uniform marginals attain equality in the normalized pair model. The supplied 5/3 arithmetic assumes the guard marginal is already 2/3.

## Questions for the ASI

1. **GQ-001.** On the arbitrary residual left after private-pivot contraction and port elimination, which constructive certificate do you try when no cheap symmetry transports a discarded model? Specify its verifier and bound the product of retained fanouts on at least one model path, counting failed attempts.
2. **GQ-002.** For derived demand rows that share original clauses, how do you choose the rows and their weights so that the deficit divided by maximum input charge stays inverse-polynomial? Give the rule on an instance with no isolated root capacity row and no private pivot.
3. **GQ-003.** When a new cut is tight at an LP optimum, how do you construct a Boolean sign corner tight on **every** such cut? If you instead move to another optimal face, identify a computable decreasing integer parameter and its initial bound.

A deterministic polynomial-cost construction meeting the retention and budget conditions on every satisfiable input, with sound pruning and polynomial depth and work on every input, would decide 3-SAT in polynomial time. The advances here supply exact certificates and explicit input families where they work. The outstanding claim concerns the arbitrary residual, including where neither signed symmetries nor cheap row certificates fire.
