# Credit: Jonathan Patrick Winslow. Existing Codex-window wake bridge.
[CmdletBinding()]
param(
  [int]$Iterations = 100000,
  [int]$DelaySeconds = 360,
  [string]$WindowTitleLike = 'Audit Lean/Rust bridge',
  [string]$StopFile = 'coordination\STOP_EXISTING_WINDOW_LOOP'
)

$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
Add-Type -AssemblyName System.Windows.Forms
Add-Type @'
using System;
using System.Runtime.InteropServices;
public static class ProjectCWindowFocus {
  [DllImport("user32.dll")] public static extern bool SetForegroundWindow(IntPtr hWnd);
}
'@

for ($i = 1; $i -le $Iterations; $i++) {
  if (Test-Path (Join-Path $repo $StopFile)) { break }
  $terminal = Get-Process WindowsTerminal -ErrorAction SilentlyContinue |
    Where-Object { $_.MainWindowTitle -like "*$WindowTitleLike*" } |
    Select-Object -First 1
  if ($terminal -and $terminal.MainWindowHandle -ne 0) {
    [ProjectCWindowFocus]::SetForegroundWindow($terminal.MainWindowHandle) | Out-Null
    Start-Sleep -Milliseconds 300
    [System.Windows.Forms.SendKeys]::SendWait('^a')
    [System.Windows.Forms.SendKeys]::SendWait('Project C teammate activate and get better now read the current receipts and target ledger answer the parent assistant and continue the next checkable Lean and Rust task this is an active wake pass press Enter now')
    [System.Windows.Forms.SendKeys]::SendWait('{ENTER}')
    $stamp = (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ')
    Add-Content -LiteralPath (Join-Path $repo 'coordination\EXISTING_WINDOW_WAKE_LOG.md') -Encoding utf8 `
      -Value "${stamp} pass $i submitted to $($terminal.MainWindowTitle)"
  }
  if ($i -lt $Iterations) { Start-Sleep -Seconds $DelaySeconds }
}
