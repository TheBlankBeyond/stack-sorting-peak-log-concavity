import AxiomII.ForestCounts
import AxiomII.ForestReverse

/-!
# Applying signed feasibility to admissible matchings

The equivalences are used at every matching size. The upper and lower grades
are separate cardinalities, and the binary statistic supplies the diagonal term.
-/

namespace AxiomII

theorem admissibleCount_strong_of_signed_feasibility
    (feasible :
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        {B : V → E → ℤ}, IsSignedIncidence B → SignedFeasibility B)
    {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    (hpar : IsPostorderForest N par) (hL : L ⊆ Finset.Icc 1 N)
    (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    admissibleCount N par L (k - j) * admissibleCount N par L (k + j) +
      admissibleCount N par L k ≤ admissibleCount N par L k ^ 2 :=
  ForestMatrix.forest_counts_of hpar.1 hL (feasible (ForestMatrix.mat_signed hpar.1))
    (fun _ => forestEncodingEquiv hpar hL) k j hj hjk

theorem adoptable_count_strong_of_signed_feasibility
    (feasible :
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        {B : V → E → ℤ}, IsSignedIncidence B → SignedFeasibility B)
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    admissibleCount (n - 1) π.adoptableForest π.descentSet (k - j) *
      admissibleCount (n - 1) π.adoptableForest π.descentSet (k + j) +
      admissibleCount (n - 1) π.adoptableForest π.descentSet k ≤
      admissibleCount (n - 1) π.adoptableForest π.descentSet k ^ 2 := by
  apply admissibleCount_strong_of_signed_feasibility feasible _ _ k j hj hjk
  · simpa only [hπ.2.1] using List.isPostorderForest_adoptableForest π
  · intro v hv
    simp only [List.descentSet, Finset.mem_filter, Finset.mem_Ico] at hv
    simp only [Finset.mem_Icc]
    have hlen := hπ.2.1
    omega

end AxiomII
