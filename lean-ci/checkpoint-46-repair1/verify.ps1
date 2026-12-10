param(
  [string]$MathlibRoot = 'E:\mathlib4-4.36.0',
  [string]$Lean = 'E:\lean-4.36.0-windows\bin\lean.exe',
  [switch]$UseLakeEnv
)
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
  if ($UseLakeEnv) { $Lean = 'lean' }
  else {
    $paths = @(Get-ChildItem "$MathlibRoot/.lake/packages" -Directory | ForEach-Object {
      Join-Path $_.FullName '.lake/build/lib/lean'
    }) + "$MathlibRoot/.lake/build/lib/lean"
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
  }
  $version = & $Lean --version
  if ($LASTEXITCODE -ne 0 -or $version -notmatch '4\.36\.0,.*611c117b') { throw "Unexpected Lean: $version" }
  $build = ".lake/kernel/" + [guid]::NewGuid().ToString("N").Substring(0,12)
  New-Item -ItemType Directory -Path "$build/PathUAM" -Force | Out-Null
  $env:LEAN_PATH = "$build$([IO.Path]::PathSeparator)$env:LEAN_PATH"
  $targets = Get-Content audit-targets.txt
  $imports = @(Get-Content PathUAM.lean | Where-Object {$_ -match '^import PathUAM\.'})
  $files = @(Get-ChildItem PathUAM/*.lean | Sort-Object Name)
  if (Compare-Object ($files | ForEach-Object {"import PathUAM.$($_.BaseName)"}) $imports) {throw 'Root import list differs from source inventory'}
  if (Compare-Object ($files.BaseName) @($targets | ForEach-Object {($_ -split ' ')[0]} | Sort-Object -Unique)) {throw 'Audit manifest differs from source inventory'}
  $failed = $false
  foreach ($file in $files) {
    $name = $file.BaseName
    $expected = @($targets | Where-Object { $_ -like "$name *" } | ForEach-Object { ($_ -split ' ')[1] })
    Write-Output "START $name"
    $rawLog = "audit/$name.raw.txt"
    if ($UseLakeEnv -and $IsLinux) {
      $seconds = if ($name -eq 'PathZZZZZZQ35Lattice') { 240 } else { 900 }
      $report = @(& timeout --signal=TERM --kill-after=10s "${seconds}s" $Lean -j1 -o "$build/PathUAM/$name.olean" "PathUAM/$name.lean" 2>&1 | ForEach-Object {
        $line = $_.ToString(); [Console]::WriteLine($line); $line
      } | Tee-Object -FilePath $rawLog)
    } else {
      $report = @(& $Lean -j1 -o "$build/PathUAM/$name.olean" "PathUAM/$name.lean" 2>&1 | ForEach-Object {
        $line = $_.ToString(); [Console]::WriteLine($line); $line
      } | Tee-Object -FilePath $rawLog)
    }
    $code = $LASTEXITCODE
    $got = @($report | ForEach-Object {
      if ($_ -match "^'([^']+)' (depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$") { $Matches[1] }
    })
    $passed = $code -eq 0 -and $got.Count -eq $expected.Count -and
      -not (Compare-Object $expected $got) -and -not ($report -match 'sorryAx|declaration uses')
    $summary = "exit=$code audited=$($got.Count) expected=$($expected.Count) passed=$passed"
    @($version,"sha256=$((Get-FileHash $file.FullName).Hash)") + $report + $summary | Set-Content "audit/$name.log" -Encoding utf8
    Write-Output "$name $summary"
    if (!$passed) { throw "Build stopped at $name. See audit/$name.log" }
  }
  if ($failed) { throw 'Module check failed. See audit logs.' }
  $rootOutput = @(& $Lean -j1 -o "$build/PathUAM.olean" PathUAM.lean 2>&1 | ForEach-Object {$_.ToString()})
  $code = $LASTEXITCODE
  @($version,"sha256=$((Get-FileHash PathUAM.lean).Hash)") + $rootOutput + "exit=$code" | Set-Content audit/aggregate.log -Encoding utf8
  if ($code -ne 0) { throw 'Root module failed to import the built modules.' }
  $wanted = @(Get-Content PathUAM.lean | ForEach-Object {if ($_ -match '^#print axioms (.+)$') {$Matches[1]}})
  $checked = @($rootOutput | ForEach-Object {if ($_ -match "^'([^']+)' (depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$") {$Matches[1]}})
  if (!$wanted.Count -or $wanted.Count -ne $checked.Count -or (Compare-Object $wanted $checked)) {throw 'Root axiom audit failed'}
  Write-Output "Aggregate import passed. Build directory $build"
} finally {
  $env:LEAN_PATH = $oldPath
  Pop-Location
}


