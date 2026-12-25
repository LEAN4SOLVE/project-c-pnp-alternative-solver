# Prolonged work continuity receipt

UTC-first timestamp: 2026-12-25T21:11:58Z

The public repo remains empty by explicit gate. A three-layer local continuity system is active:

1. Fresh gpt-6-sol consultation loop: one singleton process.
2. Existing visible Codex-window loop: one singleton process; it focuses Audit Lean/Rust bridge | work, types a wake prompt, and sends an explicit Enter.
3. Main watchdog: one singleton process; it relaunches either loop if the process disappears, records a heartbeat, and refuses publication if the local public clone contains non-.git entries.
4. Windows Scheduled Task ProjectC-Prolonged-Work-Watchdog: every five minutes, runs a one-shot check that revives the main watchdog if it is gone. Named mutexes prevent duplicate watchdogs/loops.

Current checks:
- fresh loop running
- existing-window loop running
- watchdog running
- public local clone non-git entries: 0
- public publication blocked: true

Important boundary: this local mechanism can wake the external visible Codex TUI and the six-sol relay. It cannot inject unsolicited messages into this API conversation after an API turn has ended; no script can honestly claim that it can. The relay and saved receipts preserve continuity, and the next API turn must read them.
