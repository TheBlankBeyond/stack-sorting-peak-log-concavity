# Upstream modifications and attribution

The Lean overlay uses and adapts material from [LogNarayana](https://github.com/AxiomMath/LogNarayana), copyright © 2026 Axiom Math, released under the Apache License, Version 2.0. The full Apache license text is included in [LICENSE](LICENSE). The upstream checkout is fetched separately; the overlay adds files and a Lake target rather than replacing upstream Lean sources.

The following files contain adapted upstream proof material together with modifications and new proofs by The Blank Beyond. Each carries a prominent copyright, license, and modification notice in its header:

| Overlay file | Upstream file(s) containing related material |
|---|---|
| `AxiomII/MatchingForward.lean` | `LogNarayana/StackSorting/Matchings/Basic.lean`; `LogNarayana/Forest/OpenPairPolynomial/Basic.lean`; `LogNarayana/StackSorting/AdoptableForest/Basic.lean` |
| `AxiomII/OrdinaryPeaks.lean` | `LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean` |
| `AxiomII/ForestForward.lean` | `LogNarayana/StackSorting/AdoptableForest/Basic.lean` |
| `AxiomII/ForestReverse.lean` | `LogNarayana/Forest/LaminarMatroid/Basic.lean` |
| `AxiomII/Polynomial.lean` | `LogNarayana/StackSorting/Peaks.lean`; `LogNarayana/StackSorting/FiberMatroid/Basic.lean` |
| `AxiomII/WeightedNarayana.lean` | `LogNarayana/Nestohedron/QuadraticReplacement/Basic.lean`; `LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean` |
| `AxiomII/WeightedNarayanaSupport.lean` | `LogNarayana/Nestohedron/QuadraticReplacement/Basic.lean`; `LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean` |

The table identifies known adapted passages; it is not a claim that every other file is independent of upstream material. See the distribution's top-level license and attribution documents for the scope of the licenses.
