# Credit: Jonathan Patrick Winslow. Project C continuity/watchdog loop.
[CmdletBinding()]
param([int]$DelaySeconds = 300, [switch]$Once)
$ErrorActionPreference = 'Continue'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$singleton = New-Object System.Threading.Mutex($false, 'Global\ProjectC_WorkWatchdog')
if (-not $singleton.WaitOne(0)) { exit 0 }
$coord = Join-Path $repo 'coordination'
New-Item -ItemType Directory -Force $coord | Out-Null
$heartbeat = Join-Path $coord 'WORK_WATCHDOG_HEARTBEAT.json'
$wake = Join-Path $coord '6SOL_WAKE_STATE.json'
$log = Join-Path $coord 'WORK_WATCHDOG.log'
$publicClone = 'C:\work\exports\project-c-pnp-alternative-solver'

function Running([string]$needle) {
  @(Get-CimInstance Win32_Process -ErrorAction SilentlyContinue |
    Where-Object { $_.CommandLine -and $_.CommandLine -like "*$needle*" }).Count -gt 0
}

do {
  $now = (Get-Date).ToUniversalTime().ToString('o')
  $fresh = Running 'consult_6sol_loop.ps1'
  $window = Running 'wake_existing_codex_window.ps1'
  if (-not $fresh) {
    Start-Process pwsh -WindowStyle Hidden -WorkingDirectory $repo -ArgumentList @('-NoProfile','-File',(Join-Path $repo 'tools\consult_6sol_loop.ps1')) | Out-Null
    Add-Content $log "$now relaunched fresh consultation loop"
  }
  if (-not $window) {
    Start-Process pwsh -WindowStyle Hidden -WorkingDirectory $repo -ArgumentList @('-NoProfile','-File',(Join-Path $repo 'tools\wake_existing_codex_window.ps1')) | Out-Null
    Add-Content $log "$now relaunched existing-window loop"
  }
  $queue = Running 'projectc_work_queue.ps1'
  if (-not $queue) {
    Start-Process pwsh -WindowStyle Hidden -WorkingDirectory $repo -ArgumentList @('-NoProfile','-File',(Join-Path $repo 'tools\projectc_work_queue.ps1')) | Out-Null
    Add-Content $log "$now launched background work queue"
  }
  $publicCount = $null
  if (Test-Path $publicClone) {
    $publicCount = @(Get-ChildItem -Force $publicClone -ErrorAction SilentlyContinue |
      Where-Object { $_.Name -ne '.git' }).Count
    if ($publicCount -gt 0) { Add-Content $log "$now PUBLIC_REPO_GATE_ALERT non_git_entries=$publicCount" }
  }
  [ordered]@{
    checkedUtc = $now
    freshLoopRunning = $fresh
    existingWindowLoopRunning = $window
    workQueueRunning = $queue
    publicCloneNonGitEntries = $publicCount
    publicPublicationBlocked = $true
    note = 'Watchdog relaunches consultation loops only; it never publishes artifacts.'
  } | ConvertTo-Json | Set-Content -Encoding utf8 $heartbeat
  if (-not $Once) { Start-Sleep -Seconds $DelaySeconds }
} while (-not $Once)
