# Lean proof overlay

This directory contains the Lean source for the proof and its extensions. The namespace `AxiomII` is part of the existing Lean declaration names. The overlay is designed to be added to a fresh checkout of the upstream [LogNarayana](https://github.com/AxiomMath/LogNarayana) repository at the public commit below; it does not replace the upstream Lean sources.

The pinned environment is Lean **4.36.0**, Lake **5.0.0-src+611c117** and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (**v4.36.0**). The included `lean-toolchain` and `lake-manifest.json` are copied from the pinned upstream checkout, and the installer checks them byte for byte. Obtaining the Mathlib cache requires network access.

From a shell with Git, Elan, and the usual build tools installed, set `overlay` to this directory and run:

```sh
overlay="$(cd /path/to/this/lean && pwd)"
git clone https://github.com/AxiomMath/LogNarayana.git LogNarayana
cd LogNarayana
git checkout --detach 1fe271f9c93ae4f14dff388e46bc66218cdd1ece
elan toolchain install leanprover/lean4:v4.36.0
bash "$overlay/install-overlay.sh" "$PWD"
lake exe cache get
lake build AxiomII
lake env lean AxiomIIAudit.lean
```

The installer refuses a different upstream commit, mismatched manifest or toolchain, a modified Lake configuration, or a pre-existing overlay. It appends the `AxiomII` library target and copies `Audit.lean` as `AxiomIIAudit.lean`. The final command prints theorem signatures and the transitive Lean axiom dependencies. See [the verification guide](../verification/README.md) and [the theorem registry](../verification/THEOREMS.md) for the scope of the audit and the hypotheses on the weighted transfer results.

[NOTICE](NOTICE), [UPSTREAM_MODIFICATIONS.md](UPSTREAM_MODIFICATIONS.md), and [LICENSE](LICENSE) record upstream attribution and license information. See the distribution's top-level attribution and license documents for the remaining material.
