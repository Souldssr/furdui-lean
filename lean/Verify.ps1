# Verify the proofs without writing build products into the source tree.
[CmdletBinding()]
param(
    [string] $LeanBin = $env:FURDUI_LEAN_BIN,
    [string] $Mathlib = $env:FURDUI_MATHLIB,
    [string] $Build = (Join-Path ([IO.Path]::GetTempPath()) ('furdui-lean\verify-' + [guid]::NewGuid())),
    [string] $Upstream = (Join-Path ([IO.Path]::GetTempPath()) 'furdui-lean\openai'),
    [string] $ProofExport = $env:FURDUI_PROOF_EXPORT,
    [string] $PythonTools = $env:PYTHONPATH,
    [switch] $EndToEnd,
    [switch] $RebuildUpstream,
    [switch] $CoreOnly,
    [switch] $Replay
)

$ErrorActionPreference = 'Stop'
if ($CoreOnly -and ($EndToEnd -or $RebuildUpstream)) { throw 'CoreOnly and EndToEnd are mutually exclusive' }
if ($RebuildUpstream) { $EndToEnd = $true }
if (-not $LeanBin) {
    $LeanBin = Split-Path -Parent (Get-Command lean.exe -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
}
if (-not $CoreOnly -and -not $Mathlib) { throw 'Set FURDUI_MATHLIB or pass -Mathlib.' }
if ($RebuildUpstream -and -not $ProofExport) { throw 'Set FURDUI_PROOF_EXPORT or pass -ProofExport.' }
$oldPythonUTF8 = $env:PYTHONUTF8
$oldPythonPath = $env:PYTHONPATH
$oldPath = $env:Path
$oldLeanPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:TEMP = [IO.Path]::GetTempPath()
    $env:TMP = $env:TEMP
    $env:LEAN_NUM_THREADS = '2'
    $env:Path = $LeanBin + ';' + $env:Path
    New-Item -ItemType Directory -Path $env:TEMP,$Build -Force | Out-Null
    $version = & (Join-Path $LeanBin 'lean.exe') --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.34\.1,') {
        throw "Expected Lean 4.34.1, got $version"
    }
    Write-Output $version
    $search = @($Build)
    $modules = @('Reduction')
    if (-not $CoreOnly) {
        $commit = git -C $Mathlib rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $commit -ne 'd13f23b723b8a846827a245b89c10fc7d3f11612') {
            throw "Unexpected mathlib revision $commit"
        }
        Write-Output "mathlib $commit"
        $search += Join-Path $Mathlib '.lake\build\lib\lean'
        foreach ($dep in Get-ChildItem -Directory -LiteralPath (Join-Path $Mathlib '.lake\packages')) {
            $search += Join-Path $dep.FullName '.lake\build\lib\lean'
        }
        $modules += @('Series','Obstruction','Weights','Classification','Small','Convergence','Euler','LowWeights','Hoffman','Extension','Family')
        if ($EndToEnd) {
            $modules += @('TupleSum','ZetaBridge','BasisBridge','EndToEnd')
            if ($RebuildUpstream) {
                if ($version -notmatch '5045d0056413266e57c625dcd7c365b10e377c52') {
                    throw 'Unexpected Lean build for this export'
                }
                if (-not (Test-Path -LiteralPath $ProofExport -PathType Leaf)) {
                    throw "Missing proof export $ProofExport"
                }
                New-Item -ItemType Directory -Path $Upstream -Force | Out-Null
                $env:LEAN_PATH = ($search | Select-Object -Skip 1) -join ';'
                $env:PYTHONUTF8 = '1'
                $env:PYTHONPATH = $PythonTools
                Write-Output 'Preparing the proof replay'
                & (Join-Path $LeanBin 'lean.exe') -DwarningAsError=true -j 4 -c "$Upstream\Replay.c" .\replay\Replay.lean
                if ($LASTEXITCODE -ne 0) { throw 'Cannot compile Replay.lean' }
                & (Join-Path $LeanBin 'leanc.exe') -O2 -o "$Upstream\Replay.exe" "$Upstream\Replay.c"
                if ($LASTEXITCODE -ne 0) { throw 'Cannot link the replay tool' }
                & (Join-Path $LeanBin 'lean.exe') -s 65536 --run .\replay\Names.lean "$Upstream\mathlib-names.txt"
                if ($LASTEXITCODE -ne 0) { throw 'Cannot enumerate mathlib' }
                python.exe -B -u .\replay\pack.py $ProofExport "$Upstream\mathlib-names.txt" "$Upstream\Hoffman.bin"
                if ($LASTEXITCODE -ne 0) { throw 'Export digest or decoding failed' }
                $replayed = & "$Upstream\Replay.exe" "$Upstream\Hoffman.bin" "$Upstream\CheckedHoffman.olean" 2>&1
                $replayStatus = $LASTEXITCODE
                $replayed | ForEach-Object { Write-Output "$_" }
                if ($replayStatus -ne 0 -or $replayed -match 'PANIC|uncaught exception' -or
                    @($replayed -match '^Checked OAI\.').Count -ne 3) {
                    throw 'Upstream kernel check failed'
                }
            }
            $search += $Upstream
        }
    }
    $env:LEAN_PATH = $search -join ';'
    foreach ($mod in $modules) {
        if ($mod -eq 'EndToEnd' -and -not (Test-Path -LiteralPath "$Upstream\CheckedHoffman.olean" -PathType Leaf)) {
            throw 'Missing CheckedHoffman.olean. Run with -EndToEnd -RebuildUpstream.'
        }
        $obj = Join-Path $Build "$mod.olean"
        $src = "$mod.lean"
        Write-Output "Checking $src"
        $log = & (Join-Path $LeanBin 'lean.exe') -DwarningAsError=true -j 4 -o $obj $src 2>&1
        $status = $LASTEXITCODE
        $log | ForEach-Object { Write-Output "$_" }
        if ($status -ne 0 -or $log -match 'sorryAx|uses .sorry.') {
            throw "Check failed for $src"
        }
        if ($mod -eq 'EndToEnd') {
            $proofs = [regex]::Matches(($log -join ' '), "'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
            if ($proofs.Count -ne 7) { throw 'Expected three upstream and four local axiom reports' }
            foreach ($proof in $proofs) {
                $deps = ($proof.Groups[2].Value -split ',\s*' | ForEach-Object { $_.Trim() } | Sort-Object) -join ','
                if ($deps -ne 'Classical.choice,propext,Quot.sound') {
                    throw "Unexpected axiom dependency for $($proof.Groups[1].Value): $deps"
                }
            }
            Write-Output 'All seven axiom reports passed.'
        }
    }
    if ($Replay) {
        if ($EndToEnd) { $modules = @('CheckedHoffman') + $modules }
        & (Join-Path $LeanBin 'leanchecker.exe') -v @modules
        if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
    }
    Write-Output "Checked $($modules.Count) module(s)."
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:Path = $oldPath
    $env:LEAN_PATH = $oldLeanPath
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    $env:PYTHONPATH = $oldPythonPath
    $env:PYTHONUTF8 = $oldPythonUTF8
}
