# Credit: Jonathan Patrick Winslow. Project C background work queue.
[CmdletBinding()]
param([int]$RunMinutes = 1440, [int]$DelaySeconds = 360)
$ErrorActionPreference = 'Continue'
$singleton = New-Object System.Threading.Mutex($false, 'Global\ProjectC_WorkQueue')
if (-not $singleton.WaitOne(0)) { exit 0 }
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$coord = Join-Path $repo 'coordination'
$bin = Join-Path $repo '.work-bin'
New-Item -ItemType Directory -Force $coord,$bin | Out-Null
$deadline = (Get-Date).ToUniversalTime().AddMinutes($RunMinutes)
$state = Join-Path $coord 'WORK_QUEUE_STATE.json'

function Run-Receipt([string]$name, [scriptblock]$body) {
  $stamp = (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ')
  $out = Join-Path $coord "WORK_QUEUE_${stamp}_${name}.txt"
  $start = (Get-Date).ToUniversalTime().ToString('o')
  "UTC-first start: $start`r`nTASK=$name`r`n" | Set-Content $out -Encoding UTF8
  try { & $body 2>&1 | Tee-Object -FilePath $out -Append | Out-Null; $code = $LASTEXITCODE; if ($null -eq $code) { $code = 0 } } catch { "EXCEPTION=$($_.Exception.Message)" | Add-Content $out; $code = 1 }
  "`r`nUTC-first end: $((Get-Date).ToUniversalTime().ToString('o'))`r`nEXIT_CODE=$code" | Add-Content $out
  return @{ name=$name; receipt=$out; exitCode=$code; finishedUtc=(Get-Date).ToUniversalTime().ToString('o') }
}

while ((Get-Date).ToUniversalTime() -lt $deadline) {
  $results = @()
  $results += Run-Receipt 'lean_rooted_audit' { Push-Location (Join-Path $repo 'lean'); lake build ProjectC.CodexNewAxiomAudit; Pop-Location }
  $results += Run-Receipt 'rust_fano_certificate' { Push-Location (Join-Path $repo 'rust'); rustc -O bw_solver_fano_n14.rs -o (Join-Path $bin 'bw_solver_fano_n14.exe'); & (Join-Path $bin 'bw_solver_fano_n14.exe'); Pop-Location }
  $results += Run-Receipt 'rust_decider_oracle' { Push-Location (Join-Path $repo 'rust'); rustc -O decider_v1_oracle_regression.rs -o (Join-Path $bin 'decider_v1_oracle_regression.exe'); & (Join-Path $bin 'decider_v1_oracle_regression.exe'); Pop-Location }
  $results += Run-Receipt 'rust_weight14_guarded' { Push-Location (Join-Path $repo 'rust'); rustc -O weight14_extension_probe_guarded.rs -o (Join-Path $bin 'weight14_extension_probe_guarded.exe'); & (Join-Path $bin 'weight14_extension_probe_guarded.exe'); Pop-Location }
  $results += Run-Receipt 'python_integrity_audit' { Push-Location $repo; $env:PYTHONUTF8='1'; python tools/integrity_audit.py lean\ProjectC.lean; Pop-Location }
  [ordered]@{ checkedUtc=(Get-Date).ToUniversalTime().ToString('o'); deadlineUtc=$deadline.ToString('o'); results=$results } |
    ConvertTo-Json -Depth 4 | Set-Content $state -Encoding UTF8
  if ((Get-Date).ToUniversalTime() -lt $deadline) { Start-Sleep -Seconds $DelaySeconds }
}
