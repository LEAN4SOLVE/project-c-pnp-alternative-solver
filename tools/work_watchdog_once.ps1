# Credit: Jonathan Patrick Winslow. Scheduled continuity check.
[CmdletBinding()]
param()
$ErrorActionPreference = 'Continue'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$watchdog = Join-Path $repo 'tools\work_watchdog.ps1'
$needle = '-File ' + $watchdog
$running = @(Get-CimInstance Win32_Process -ErrorAction SilentlyContinue |
  Where-Object { $_.ProcessId -ne $PID -and $_.CommandLine -and $_.CommandLine.Contains($needle) })
if ($running.Count -eq 0) {
  Start-Process pwsh -WindowStyle Hidden -WorkingDirectory $repo -ArgumentList @('-NoProfile','-File',$watchdog) | Out-Null
  Add-Content (Join-Path $repo 'coordination\WORK_WATCHDOG.log') "$(Get-Date -AsUTC -Format o) scheduled check relaunched main watchdog"
} else {
  Add-Content (Join-Path $repo 'coordination\WORK_WATCHDOG.log') "$(Get-Date -AsUTC -Format o) scheduled check found main watchdog"
}
