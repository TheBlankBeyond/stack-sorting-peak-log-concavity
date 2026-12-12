import AxiomII.ForestApplication
import AxiomII.SignedTour

/-!
# Defant's Conjecture 9.3

The polynomial in the conclusion is Axiom Math's original definition
`List.fiberMatchingPolynomial`. The condition `π ∈ permWords n` ranges over
all permutations, including targets whose stack-sorting fibers are empty.
-/

namespace AxiomII

/-- The additive coefficient inequality for every postorder marked forest. -/
theorem admissibleCount_strong {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    (hpar : IsPostorderForest N par) (hL : L ⊆ Finset.Icc 1 N)
    (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    admissibleCount N par L (k - j) * admissibleCount N par L (k + j) +
      admissibleCount N par L k ≤ admissibleCount N par L k ^ 2 :=
  admissibleCount_strong_of_signed_feasibility
    (fun h => signedFeasibility_of_signed h) hpar hL k j hj hjk

/-- The stronger form of Conjecture 9.3, with zero extension at negative indices. -/
theorem peak_coeff_strong {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n)
    (k j : ℕ) (hj : 0 < j) :
    (if j ≤ k then (π.fiberMatchingPolynomial ℝ).coeff (k - j) else 0) *
      (π.fiberMatchingPolynomial ℝ).coeff (k + j) +
      (π.fiberMatchingPolynomial ℝ).coeff k ≤
      (π.fiberMatchingPolynomial ℝ).coeff k ^ 2 :=
  coeff_strong_zero_extend_of_admissibleCount hπ
    (fun i r hr hrpos => adoptable_count_strong_of_signed_feasibility
      (fun h => signedFeasibility_of_signed h) hπ i r hrpos hr) k j hj

/-- **Conjecture 9.3** in Colin Defant's arXiv:2611.13479v2. -/
theorem conjecture_9_3 {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) :
    (π.fiberMatchingPolynomial ℝ).IsLogConcave := by
  constructor
  · intro k
    rw [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
    exact Nat.cast_nonneg _
  · intro k
    have h := peak_coeff_strong hπ (k + 1) 1 (by omega)
    have hk : 1 ≤ k + 1 := by omega
    simp only [if_pos hk, Nat.add_sub_cancel] at h
    have hn : 0 ≤ (π.fiberMatchingPolynomial ℝ).coeff (k + 1) := by
      rw [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
      exact Nat.cast_nonneg _
    linarith

end AxiomII
