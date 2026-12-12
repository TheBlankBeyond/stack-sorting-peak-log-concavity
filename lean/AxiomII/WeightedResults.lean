import AxiomII.WeightedSpecialization
import AxiomII.WeightedNarayana
import AxiomII.WeightedDescent

/-! The peak-weighted descent and Narayana consequences in their upstream notation. -/

open Polynomial
open scoped BigOperators

namespace AxiomII

/-- Descent log-concavity coefficientwise in the formal peak weight. -/
theorem peakDescent_coeffwise {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (i d : ℕ) :
    ((peakDescentPolynomial (ℕ[X]) X π).coeff i *
      (peakDescentPolynomial (ℕ[X]) X π).coeff (i+2)).coeff d ≤
    ((peakDescentPolynomial (ℕ[X]) X π).coeff (i+1)^2).coeff d := by
  have hpar : IsPostorderForest (n - 1) π.adoptableForest := by
    simpa only [hπ.2.1] using List.isPostorderForest_adoptableForest π
  have hL : π.descentSet ⊆ Finset.Icc 1 (n - 1) := by
    intro v hv
    simp only [List.descentSet, Finset.mem_filter, Finset.mem_Ico] at hv
    simp only [Finset.mem_Icc]
    have hlen := hπ.2.1
    omega
  have heq (j : ℕ) := weightedAt_eq_peakDescentCoefficient hn hπ hpar hL j
  simp only [← heq]
  exact WeightedMatrix.weightedAt_coeff_logconcave hpar.1 π.descentSet i d

/-- Ordinary log-concavity of the peak-weighted descent polynomial for all nonnegative weights. -/
theorem peakWeightedDescent_isLogConcave {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 ≤ lam) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
      (π.fiberPeakPolynomial ℝ lam)).IsLogConcave := by
  rw [← peakDescentPolynomial_eq_aeval]
  exact peakDescentPolynomial_isLogConcave_of_coeff hn hπ hlam (peakDescent_coeffwise hn hπ)

/-- All-nonnegative-parameter extension of ordinary log-concavity in Corollary 4.7. -/
theorem deformedNarayanaSum_isLogConcave
    (hreal : IntegralBinaryNestohedronRealization) (hfert : RefinedFertilityFormula)
    {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 ≤ r)
    {P : Set (Fin r → ℝ)} (hP : IsIntegralBinaryNestohedron ℝ P) :
    (∑ᶠ q ∈ P.latticePoints, ∏ i,
      deformedNarayanaPolynomial ℝ lam ⌊q i⌋₊).IsLogConcave :=
  WeightedNarayana.logConcave_deformed_sum_of_fiber hreal hfert hlam
    (fun _ hn _ hπ => peakWeightedDescent_isLogConcave hn hπ hlam) hr hP

/-- All-nonnegative-parameter extension of ordinary log-concavity in Theorem 7.1. -/
theorem restrictedDeformedNarayana_isLogConcave
    (hKr : Finpartition.KrewerasBlockSizeCount)
    (hreal : IntegralBinaryNestohedronRealization) (hfert : RefinedFertilityFormula)
    {n k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hnak : a * k ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (restrictedNoncrossingDeformedNarayanaPoly ℝ lam (Finset.Icc 1 n) a k).IsLogConcave :=
  WeightedNarayana.logConcave_restricted_deformed_of_fiber hKr hreal hfert hk ha hnak hlam
    (fun _ hn _ hπ => peakWeightedDescent_isLogConcave hn hπ hlam)

end AxiomII
