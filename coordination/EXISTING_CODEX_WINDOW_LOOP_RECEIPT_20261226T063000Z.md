# Existing Codex window wake bridge receipt

UTC-first timestamp: 2026-12-25T20:36:46Z

The six-minute loop now has two layers:

1. 	ools/consult_6sol_loop.ps1 launches fresh gpt-6-sol consultation passes
   and saves their responses to coordination files.
2. 	ools/wake_existing_codex_window.ps1 targets the pre-existing visible
   Windows Terminal window whose title contains Audit Lean/Rust bridge,
   focuses it, types an activation message, and submits an explicit Enter
   event every 360 seconds.

A live test succeeded:
20261225T203633Z pass 1 submitted to Audit Lean/Rust bridge | work.
The active existing-window loop is running as process 17904. Both loops have
stop-file escapes and are not presented as unbounded cognition.

The API thread itself does not receive unsolicited messages from a separate
TUI; the bridge makes the external window active and the shared coordination
files are the auditable return channel that I read here.
