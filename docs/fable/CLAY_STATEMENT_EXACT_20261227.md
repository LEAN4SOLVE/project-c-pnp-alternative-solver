# THE OFFICIAL P VERSUS NP STATEMENT -- read from the source, not from memory
Source: Stephen Cook, "The P versus NP Problem", Clay Mathematics Institute,
https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf , Section 1.
Fetched and read 2026-12-27. Quotations kept short; the rest is reported, not paraphrased
loosely.

## WHAT SECTION 1 SAYS
OPENING    the problem is whether "every language accepted by some nondeterministic algorithm
           in polynomial time" is also accepted by a deterministic polynomial-time algorithm.
RUNS IN
POLY TIME  "We say that M runs in polynomial time if there exists k" such that the worst-case
           runtime on inputs of length n is bounded by a polynomial in n.
CLASS P    P is the set of languages L with "L = L(M) for some Turing machine M that runs"
           in polynomial time.
CHECKING
RELATION   R is a binary relation on strings; it is polynomial-time iff the language of
           w # y with R(w,y) lies in P.
CLASS NP   L is in NP iff there is k and a polynomial-time checking relation R with
           w in L  iff  exists y with |y| <= |w|^k and R(w,y).
STATEMENT  "Problem Statement.  Does P = NP?"
ALPHABET   "It is easy to see that the answer is independent of the size of the alphabet"
           for |Sigma| >= 2; the SINGLE-LETTER case is separately still open.
SILENT ON  Section 1 says nothing about constructive versus non-constructive proofs, and
           nothing about whether a non-uniform proof would suffice.

## THREE CONSEQUENCES, AND THEY ARE NOT SMALL
1. The official statement is EXACTLY S385's sense two: ONE fixed machine, ONE fixed exponent,
   EVERY input, worst case, deterministic, Turing model. Not a family. Not an average. Not a
   horizon. Not a subclass.
2. Therefore a NON-UNIFORM result does not answer it. S386's blueprint cut is not a nicety --
   it is the difference between answering the official question and answering a different one.
   This settles, from the source, which of our two G1 subcases is the prize question.
3. The UNARY case is separately open. Nobody in this project had noticed that, and it is a
   genuine extra subcase: a resolution over a binary alphabet does not automatically resolve
   the single-letter one.

## WHAT THIS DOES TO OUR GOAL LIST
G8 is added: the official statement, formalized in S388 as `OfficialQuestion`.
G1's PAID subcase is PROVED IDENTICAL to G8 (`G1_paid_is_G8`). The project has eight goals of
which two coincide; naming that stops us reporting two numbers for one thing.
G1's FREE subcase is PROVED STRICTLY WEAKER (`subcase_one_is_weaker`) and is therefore a
different goal, not a different attempt at the same one.
