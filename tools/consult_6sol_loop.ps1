# Credit: Jonathan Patrick Winslow. Project C consultation wake loop.
[CmdletBinding()]
param(
  [int]$Iterations = 100000,
  [int]$DelaySeconds = 360,
  [string]$StopFile = "coordination\STOP_6SOL_LOOP"
)

$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
New-Item -ItemType Directory -Force (Join-Path $repo 'coordination') | Out-Null
$statePath = Join-Path $repo 'coordination\6SOL_WAKE_STATE.json'

for ($i = 1; $i -le $Iterations; $i++) {
  if (Test-Path (Join-Path $repo $StopFile)) { break }
  $now = (Get-Date).ToUniversalTime()
  if (Test-Path $statePath) {
    try {
      $state = Get-Content -LiteralPath $statePath -Raw | ConvertFrom-Json
      if ($state.lastInjectedUtc) {
        $last = [DateTime]::Parse($state.lastInjectedUtc).ToUniversalTime()
        if (($now - $last).TotalSeconds -lt $DelaySeconds) {
          Start-Sleep -Seconds ([Math]::Min($DelaySeconds, 30))
          continue
        }
      }
    } catch { }
  }
  @{ lastInjectedUtc = $now.ToString('o'); mode = 'fresh-consultation'; pass = $i } |
    ConvertTo-Json | Set-Content -Encoding utf8 -LiteralPath $statePath
  $stamp = (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ')
  $out = Join-Path $repo "coordination\CONSULT_6SOL_LOOP_${stamp}_$i.md"
  $prompt = @"
You are a consulting teammate for Project C. Do not edit source files.
Activate and get better on every pass. Review the current receipts and target
ledger, then return a concise status-tagged consultation with the next
checkable Lean bridge and Rust experiment. This is a six-minute wake pass;
continue the research direction rather than treating a prior answer as an
end-of-work signal.
Review the current evidence and return a concise status-tagged consultation.
Focus on the next Lean-checkable bridge, the next Rust regression, and any
diagnostic seam in the current solver. Preserve [PROVED], [MEASURED],
[DERIVED], [CONDITIONAL], and [OPEN] distinctions. Do not claim P=NP or
P!=NP from finite experiments. Write the response to the requested output
file if possible and also return it as your final message.
"@
  & codex exec --ephemeral --ignore-user-config --skip-git-repo-check `
    -m gpt-6-sol -C $repo --output-last-message $out $prompt | Out-Null
  if (-not (Test-Path $out)) {
    "[UNVERIFIED] gpt-6-sol produced no output file at $((Get-Date).ToUniversalTime().ToString('o'))" |
      Set-Content -Encoding utf8 $out
  }
  $relay = Join-Path $repo 'coordination\6SOL_TO_CURRENT_RELAY.md'
  Add-Content -LiteralPath $relay -Encoding utf8 -Value "`r`n## $stamp pass $i`r`n$(Get-Content -LiteralPath $out -Raw)"
  if ($i -lt $Iterations) { Start-Sleep -Seconds $DelaySeconds }
}
