param([string[]]$Files, [int]$CapMB = 8192)
# Check Lean files one at a time; kill lean if its working set exceeds CapMB.
Set-Location (Join-Path $PSScriptRoot "..\formal\lean")
$lake = "$env:USERPROFILE\.elan\bin\lake.exe"
foreach ($f in $Files) {
  $out = [IO.Path]::GetTempFileName()
  $t0 = (Get-Date).AddSeconds(-1); $sw = [Diagnostics.Stopwatch]::StartNew()
  $p = Start-Process -FilePath $lake -ArgumentList @("env","lean","-j2",$f) -NoNewWindow -PassThru -RedirectStandardOutput $out -RedirectStandardError "$out.err"
  $peak = 0; $killed = $false
  while (-not $p.HasExited) {
    Start-Sleep -Milliseconds 1000
    $l = Get-CimInstance Win32_Process -Filter "Name='lean.exe'" | Where-Object { $_.CreationDate -ge $t0 }
    foreach ($x in $l) {
      $mb = [int]($x.WorkingSetSize / 1MB); if ($mb -gt $peak) { $peak = $mb }
      if ($mb -gt $CapMB) { Stop-Process -Id $x.ProcessId -Force; $killed = $true }
    }
    if ($killed) { Stop-Process -Id $p.Id -Force -ErrorAction SilentlyContinue; break }
  }
  $txt = (Get-Content $out, "$out.err" -ErrorAction SilentlyContinue)
  $err = ($txt | Select-String "error").Count
  "{0}: errors={1} peakMB={2} killed={3} ({4:N0}s)" -f $f, $err, $peak, $killed, $sw.Elapsed.TotalSeconds
  $txt | Select-String "error" | Select-Object -First 2
  Remove-Item $out, "$out.err" -ErrorAction SilentlyContinue
}
