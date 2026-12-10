# Official CI kernel certificate: run 47107768105 on commit ff6a4e25

`kernel-certificate-run47107768105.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15721222518) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/fefferman-clay-navier-stokes/actions/runs/47107768105 (conclusion: success)
- Commit: ff6a4e2549cdb4d67178e82077c094e7e223e5c5 (main, "Merge pull request #4 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 06:39 CT (12:39 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: ab846e1c38ed8058ff9717473f872084f9f7c852546a256189a745892c6a4150

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at ff6a4e25 are identical to those on `main` when this file was added.

Contents (16 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, lake-manifest.json, lake-manifest.json.sha256, lake-manifest.json.sha256sum, lean-toolchain, lean-toolchain.sha256, lean-toolchain.sha256sum, leanchecker.txt, mathlib-rev.txt, modules.txt, sorry-scan.txt, versions.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (2650 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 260 theorems in 7 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 8 of 8 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937897224) are unchanged and kept as history.
