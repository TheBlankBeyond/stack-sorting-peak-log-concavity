# Lean theorem registry

The declarations below are in the `AxiomII` namespace unless another namespace is shown. Full statements, including hypotheses and conventions, are in the Lean source; the registry is a guide rather than a replacement for them.

| Result | Declaration |
|---|---|
| Log-concavity of the fiber matching polynomial for every permutation | `AxiomII.conjecture_9_3` |
| Additive coefficient bound at every positive separation | `AxiomII.peak_coeff_strong` |
| Additive count bound for marked postorder forests | `AxiomII.admissibleCount_strong` |
| Coefficientwise role-and-height refinement | `AxiomII.ForestMatrix.matchingWeights_strong` |
| Log-concavity of the ordinary peak enumerator | `AxiomII.ordinary_peak_isLogConcave` |
| Interval support of the fiber matching (gamma) polynomial | `AxiomII.peak_coeff_interval` |
| Central feasibility for signed incidence matrices | `AxiomII.signedFeasibility_of_signed` |
| Coefficientwise midpoint inequality for signed incidence systems | `AxiomII.VectorPolynomial.coeff_generating_symmetric_of_signed` |
| Matching/forest and signed-box correspondences | `AxiomII.forestEncodingEquiv`; `AxiomII.ForestMatrix.solutionEquiv` |
| Weighted descent coefficient inequalities | `AxiomII.peakDescent_coeffwise` |
| Log-concavity of the weighted descent polynomial for nonnegative weight | `AxiomII.peakWeightedDescent_isLogConcave` |
| Deformed Narayana and restricted-refinement transfers | `AxiomII.deformedNarayanaSum_isLogConcave`; `AxiomII.restrictedDeformedNarayana_isLogConcave` |

The principal conjecture and additive bound are unconditional within the imported Lean development. The interval-support declaration directly concerns the fiber matching polynomial; the standard positive rescaling identity transfers its support to the ordinary peak enumerator. The two Narayana transfer theorems retain explicit hypotheses for the cited fertilitope realization and refined fertility formula; the restricted theorem also assumes the cited enumeration. The interval-support variants are `AxiomII.WeightedNarayana.noInternalZeros_deformed_sum` and `AxiomII.WeightedNarayana.noInternalZeros_restricted_deformed`, with their hypotheses stated in the source.
