# Thirteen tradeoff modules

These research checks require Lean 4.28.0 and Std. An undominated choice
can still tie another choice on every measure. The proofs distinguish
those cases and ask when a screen preserves all the required answers.

Run this block from tradeoffs in a new PowerShell session with the
toolchain installed through elan. It copies the sources to a fresh
directory to avoid module name conflicts with other projects.

    $ErrorActionPreference = 'Stop'
    $env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.28.0'
    $version = lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.28\.0,') { throw 'Need Lean 4.28.0' }
    $dest = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
    $proofs = 'Tradeoffs','Resolution','Bounds','Screen','Selection','Universal','Equalize','Witness','Transfer'
    $examples = 'Table','Certificate'
    $affine = 'Measurements','Affine'
    foreach ($m in $proofs) { Copy-Item -LiteralPath "Proof/$m.lean" -Destination $dest.FullName }
    foreach ($m in $examples) { Copy-Item -LiteralPath "Example proof/$m.lean" -Destination $dest.FullName }
    foreach ($m in $affine) { Copy-Item -LiteralPath "Affine proof/$m.lean" -Destination $dest.FullName }
    $env:LEAN_PATH = $dest.FullName
    Push-Location $dest.FullName
    try {
        foreach ($m in ($proofs + $examples + $affine)) {
            lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
            if ($LASTEXITCODE -ne 0) { throw "Lean failed on $m" }
        }
        Write-Output 'TRADEOFF_MODULES_OK 13'
    } finally { Pop-Location }

The temporary directory remains available for inspection. Transfer
imports Witness, Bounds and Selection. Witness imports Equalize.
The [600-row example](Example%20proof/Certificate.lean) uses Table.
The [85-estimate comparison](Affine%20proof/Affine.lean) uses Measurements.
Both check supplied encodings. Neither reconstructs solver runs or
certifies the accuracy of the recorded inputs. The comparison gives
choice 30 against the stored reference and choices 30 and 70 against
the exact reference.
