# Log-Concavity of Peak Polynomials in Stack-Sorting Fibers: A Proof of Defant’s Conjecture

This repository contains a research preprint and Lean 4 formalization. The manuscript proves Defant's Conjecture 9.3, which states that the matching polynomial of every stack-sorting fiber is log-concave. Its main theorem also establishes a stronger inequality. If $a_k$ counts matchings of size $k$, with $a_m=0$ for negative $m$, then for $k\ge0$ and $j\ge1$,

$$
a_k^2-a_{k-j}a_{k+j}\ge a_k.
$$

The coefficients have interval support. The manuscript also gives a coefficientwise peak-weighted descent refinement and ordinary log-concavity consequences for nonnegative weights. The Narayana-sum consequences use the cited fertilitope realization and related identities. Their Lean statements retain these combinatorial results as explicit hypotheses.

The proof passes from Defant's marked postorder forests to bounded signed-incidence systems. A feasibility argument and a midpoint count yield the coefficient inequality. The Lean development formalizes this route and its correspondence with the upstream definitions. The final theorem is `AxiomII.conjecture_9_3`. The declaration `AxiomII.peak_coeff_strong` records the displayed strengthening. The Lean axiom audit reports the standard axioms `propext`, `Classical.choice`, and `Quot.sound` for the audited conclusions.

## Contents

- [Manuscript](paper/manuscript.pdf) and [LaTeX source](paper/manuscript.tex), with [bibliography](paper/references.bib).
- [Lean overlay and reproduction instructions](lean/README.md).
- [Theorem and verification records](verification/README.md).
- [Attribution and license scope](ATTRIBUTION.md), including upstream notices.

## Build the manuscript

Install `latexmk` and a TeX distribution with the packages used by the source. From the repository root, run these commands.

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode manuscript.tex
```

## Reproduce the Lean build

The overlay targets [AxiomMath/LogNarayana](https://github.com/AxiomMath/LogNarayana) at commit `1fe271f9c93ae4f14dff388e46bc66218cdd1ece`, Lean 4.36.0, and the Mathlib revision in its pinned `lake-manifest.json`. Start with a fresh checkout and install Lean and Lake. Then run these commands.

```sh
git clone https://github.com/AxiomMath/LogNarayana.git LogNarayana
git -C LogNarayana checkout --detach 1fe271f9c93ae4f14dff388e46bc66218cdd1ece
test -z "$(git -C LogNarayana status --porcelain)"
bash /path/to/this/repository/lean/install-overlay.sh "$PWD/LogNarayana"
cd LogNarayana
lake exe cache get
lake build AxiomII
lake env lean AxiomIIAudit.lean
```

The standard Mathlib cache and the official Lean toolchain are build inputs. The upstream and overlay modules are built locally. See [lean/README.md](lean/README.md) for the exact procedure and [verification/README.md](verification/README.md) for the scope of the checks. A Mathlib build from source and independent kernel replay are not claimed.

## Citation and reuse

Cite version 1.0.0 using the [Zenodo preprint DOI](https://doi.org/10.5281/zenodo.25142286). The [concept DOI](https://doi.org/10.5281/zenodo.25142285) identifies all versions. Machine-readable citation metadata is in [CITATION.cff](CITATION.cff). The manuscript and original documentation are available under [CC BY 4.0](LICENSE). Original independently licensable code is under the [MIT License](LICENSE-CODE). Upstream-derived material and dependencies retain their own terms, including Apache 2.0 as described in [ATTRIBUTION.md](ATTRIBUTION.md).

## Reporting a correction

Report possible errors through [GitHub Issues](https://github.com/TheBlankBeyond/stack-sorting-peak-log-concavity/issues). Include version 1.0.0, the page or theorem, and any steps needed to reproduce the issue.
