# faldec v6 — cooperative consequence exchange
Date: 2026-12-15 · Ancestor: faldec v5 · Lean frame: §298

## What it does
Three linear engines over GF(2), GF(3), GF(5), each doing real Gaussian elimination in its own field,
sharing a blackboard of forced Boolean switch values. Each round every engine reads the whole board
and publishes what it has forced; published facts are injected as new equations into every engine.

## Independent reproduction of Codex R67's V24 table

| arithmetic available | refuted |
|---|---|
| GF(2) | 0/5 |
| GF(3) | 0/5 |
| GF(5) | 0/5 |
| GF(2) + GF(3) | 0/5 |
| GF(2) + GF(5) | 0/5 |
| GF(3) + GF(5) | 0/5 |
| **all three, NO exchange** | **0/5** |
| **all three, WITH exchange** | **5/5** (2 rounds each) |

The seventh row is new — Codex's table did not separate "all three engines" from "all three
exchanging". It does: having the engines is worth nothing; **letting them talk is worth everything.**

Rounds used (2) sit inside §298's `coop_round_bound`: the message space here is
{switch 0, switch 1} × {0, 1}, so the proved bound is 4.

## Why the structure is exactly V24's
GF(3) forces switch 0 to 0 (`2·sw0 = 0 mod 3`). GF(5) forces switch 1 to 0 (`3·sw1 = 0 mod 5`).
GF(2) holds `sw0 + sw1 = 1`. Alone: each is consistent. Pairwise: GF(2)+GF(3) learns `sw0 = 0` and
concludes `sw1 = 1` — consistent. GF(2)+GF(5) concludes `sw0 = 1` — consistent. GF(3)+GF(5) has both
switches off but no parity row to contradict. All three, exchanging: `0 + 0 = 1` is false.

This is the concrete form of §298's `coop_strictly_beats_portfolio`.
