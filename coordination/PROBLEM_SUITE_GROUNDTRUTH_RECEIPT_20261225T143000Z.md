# Small problem-suite ground-truth receipt

Recorded: 2026-12-25T14:26:47.7445689Z (9:26:47 AM -05:00)
Source: rust/np_problem_suite_groundtruth.rs
Compiler: rustc 1.96.0 -O
Exit code: 0

Exact finite checks:
- NAE-3 sample: SAT=true;
- repeated NAE clause sample: SAT=true (a duplicate clause is not an odd
  contradiction; this is an intentional sanity check);
- complementary 3-SAT clause pair: SAT=true;
- Exact 2-in-4 plus 1-in-4 on the same 4 variables: SAT=false;
- 3-coloring K4: SAT=false.

This broadens the exact finite instrumentation to multiple problem encodings.
It is not a universal solver theorem.
