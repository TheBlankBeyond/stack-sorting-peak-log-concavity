# Verification

Follow [the Lean build instructions](../lean/README.md) using the specified upstream commit, Lean toolchain, and Mathlib cache. `lake build AxiomII` checks the overlay; `lake env lean AxiomIIAudit.lean` prints the principal signatures and the transitive axiom dependencies of the declarations listed in the audit file. The checked declarations and their mathematical scope are mapped in [THEOREMS.md](THEOREMS.md); a recorded run is in [lean-audit.txt](lean-audit.txt).

For the audited declarations, Lean reports the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The audit does not report `sorryAx` or an additional mathematical axiom for these declarations. This is a Lean kernel check relative to the installed Lean toolchain and dependency artifacts; it is not a substitute for independent mathematical review.

The cached dependency artifacts and official Lean binary are trusted inputs to the stated build. Some weighted transfer theorems have explicit combinatorial premises, as noted in the registry and in their Lean signatures.
