import AxiomII.WeightedCorrespondence
import AxiomII.CoefficientMap

/-! Specializing the formal peak weight preserves descent log-concavity. -/

open Polynomial
open scoped BigOperators

namespace AxiomII

theorem peakDescentPolynomial_map {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (lam : ℝ) :
    (peakDescentPolynomial (ℕ[X]) Polynomial.X π).map
        (Polynomial.eval₂RingHom (Nat.castRingHom ℝ) lam) =
      peakDescentPolynomial ℝ lam π := by
  classical
  rw [peakDescentPolynomial_eq_choices _ hn hπ,
      peakDescentPolynomial_eq_choices _ hn hπ]
  change (Polynomial.mapRingHom (Polynomial.eval₂RingHom (Nat.castRingHom ℝ) lam))
    (∑ M ∈ π.fiberMatchings_finite.toFinset, ∑ D ∈ (M.unmatchedVertices (n-1)).powerset,
      Polynomial.C (X ^ M.card : ℕ[X]) * X ^ (M.card + D.card)) = _
  simp [map_sum, Polynomial.eval₂RingHom, Polynomial.eval₂_X]

theorem peakDescentPolynomial_isLogConcave_of_coeff {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ i d,
      ((peakDescentPolynomial (ℕ[X]) X π).coeff i *
        (peakDescentPolynomial (ℕ[X]) X π).coeff (i+2)).coeff d ≤
      ((peakDescentPolynomial (ℕ[X]) X π).coeff (i+1)^2).coeff d) :
    (peakDescentPolynomial ℝ lam π).IsLogConcave := by
  rw [← peakDescentPolynomial_map hn hπ]
  constructor
  · intro i
    rw [Polynomial.coeff_map]
    change 0 ≤ ((peakDescentPolynomial (ℕ[X]) X π).coeff i).eval₂ (Nat.castRingHom ℝ) lam
    rw [Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam _)
  · intro i
    have h₁ := eval₂_mono_nat_coeff _ _ (h i) hlam
    simp only [Polynomial.coeff_map]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow] at h₁
    exact h₁

theorem peakDescentPolynomial_eq_aeval (lam : ℝ) (π : List ℕ) :
    peakDescentPolynomial ℝ lam π =
      MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X]) (π.fiberPeakPolynomial ℝ lam) := by
  unfold peakDescentPolynomial
  rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

end AxiomII
