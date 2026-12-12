import AxiomII.Conjecture
import AxiomII.OrdinaryPeaks
import AxiomII.ForestSupport

/-! Corollaries for the ordinary peak enumerator and support of its gamma polynomial. -/

open Polynomial
open scoped BigOperators

namespace AxiomII

/-- The ordinary peak enumerator of a stack-sorting fiber is log-concave. -/
theorem ordinary_peak_isLogConcave {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) :
    (∑ σ ∈ List.stackFiber π, (X : ℝ[X]) ^ σ.peakCount).IsLogConcave :=
  ordinary_peak_isLogConcave_of_gamma hn hπ (conjecture_9_3 hπ)

/-- The positive coefficient indices are contiguous whenever the polynomial is nonzero. -/
theorem peak_coeff_interval {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k)
    (hi : 0 < (π.fiberMatchingPolynomial ℝ).coeff i)
    (hk : 0 < (π.fiberMatchingPolynomial ℝ).coeff k) :
    0 < (π.fiberMatchingPolynomial ℝ).coeff j := by
  simp only [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ] at hi hk ⊢
  have hkb : 0 < admissibleCount (n-1) π.adoptableForest π.descentSet k := by exact_mod_cast hk
  have hib : 0 < admissibleCount (n-1) π.adoptableForest π.descentSet i := by exact_mod_cast hi
  have hmarks : π.descentSet.card ≤ i := by
    by_contra! h
    have hz := admissibleCount_zero_below_marks (N := n-1)
      (par := π.adoptableForest) (L := π.descentSet) h
    omega
  have hpos := admissibleCount_interval hkb (hmarks.trans hij) hjk
  exact_mod_cast hpos

end AxiomII
