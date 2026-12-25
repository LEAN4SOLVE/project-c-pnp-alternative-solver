# Credit: Jonathan Patrick Winslow. Project C consultation wake loop.
[CmdletBinding()]
param(
  [int]$Iterations = 4,
  [int]$DelaySeconds = 30,
  [string]$StopFile = "coordination\STOP_6SOL_LOOP"
)

$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
New-Item -ItemType Directory -Force (Join-Path $repo 'coordination') | Out-Null

for ($i = 1; $i -le $Iterations; $i++) {
  if (Test-Path (Join-Path $repo $StopFile)) { break }
  $stamp = (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ')
  $out = Join-Path $repo "coordination\CONSULT_6SOL_LOOP_${stamp}_$i.md"
  $prompt = @"
You are a consulting teammate for Project C. Do not edit source files.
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
  if ($i -lt $Iterations) { Start-Sleep -Seconds $DelaySeconds }
}
