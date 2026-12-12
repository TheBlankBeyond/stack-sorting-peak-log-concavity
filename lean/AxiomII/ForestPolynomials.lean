import AxiomII.Conjecture
import AxiomII.ForestWeights
import AxiomII.MonomialFibers

/-!
# Coefficientwise strengthening for marked forests

Each admissible matching is recorded by its endpoint roles and the heights of
its subtrees. Separate variables are indexed by columns of the signed system.
-/

open Finset
open scoped BigOperators

namespace AxiomII
namespace ForestMatrix

abbrev MatchGrade (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ) (k : ℕ) :=
  ↥((admissibleMatchings N par L).filter fun M => M.card = k)

noncomputable def gradedPoints {N par} (hp : IsParentMap N par) (L : Finset ℕ) (k : ℕ) :=
  Midpoint.points (cap L) (localMatrix hp) (stat hp) localTarget (level N k)

theorem matchGrade_spec {N par L k} (M : MatchGrade N par L k) :
    IsAdmissibleMatching N par L M.val ∧ M.val.card = k := by
  simpa only [Finset.mem_filter, mem_admissibleMatchings] using M.property

/-- The explicit role-and-height monomial of a matching. -/
noncomputable def matchExponent {N par L k} (hp : IsParentMap N par)
    (M : MatchGrade N par L k) : Edge N par →₀ ℕ :=
  Midpoint.weightExponent (assign (matchingEncoding hp (matchGrade_spec M).1
    (matchGrade_spec M).2))

noncomputable def matchingToPoints {N par L k} (hpar : IsPostorderForest N par)
    (hL : L ⊆ Icc 1 N) : MatchGrade N par L k ≃ ↥(gradedPoints hpar.1 L k) :=
  (Equiv.subtypeEquivRight (fun _ => by simp)).trans <|
    (forestEncodingEquiv hpar hL).symm.trans <|
      (solutionEquiv hpar.1 hL).trans <|
        Equiv.subtypeEquivRight (fun x => (point_spec hpar.1 x).symm)

noncomputable def matchingWeights {N par} (hp : IsParentMap N par)
    (L : Finset ℕ) (k : ℕ) : MvPolynomial (Edge N par) ℕ :=
  ∑ M : MatchGrade N par L k, MvPolynomial.monomial (matchExponent hp M) 1

noncomputable def matchingDiagonals {N par} (hp : IsParentMap N par)
    (L : Finset ℕ) (k : ℕ) : MvPolynomial (Edge N par) ℕ :=
  ∑ M : MatchGrade N par L k,
    MvPolynomial.monomial (matchExponent hp M + matchExponent hp M) 1

theorem matchingWeights_eq {N par L k} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    matchingWeights hpar.1 L k = Midpoint.weightPolynomial (gradedPoints hpar.1 L k) := by
  classical
  unfold matchingWeights Midpoint.weightPolynomial
  rw [← Finset.sum_coe_sort (gradedPoints hpar.1 L k)
    (fun x => MvPolynomial.monomial (Midpoint.weightExponent x) (1 : ℕ))]
  exact Fintype.sum_equiv (matchingToPoints hpar hL) _ _ fun _ => rfl

theorem matchingDiagonals_eq {N par L k} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    matchingDiagonals hpar.1 L k = Midpoint.diagonalPolynomial (gradedPoints hpar.1 L k) := by
  classical
  unfold matchingDiagonals Midpoint.diagonalPolynomial
  rw [← Finset.sum_coe_sort (gradedPoints hpar.1 L k)
    (fun x => MvPolynomial.monomial (Midpoint.weightExponent x + Midpoint.weightExponent x) (1 : ℕ))]
  exact Fintype.sum_equiv (matchingToPoints hpar hL) _ _ fun _ => rfl

/-- The natural-coefficient multivariate version of the additive inequality. -/
theorem matchingWeights_strong {N par L} (hpar : IsPostorderForest N par)
    (hL : L ⊆ Icc 1 N) (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (α : Edge N par →₀ ℕ) :
    (matchingWeights hpar.1 L (k-j) * matchingWeights hpar.1 L (k+j)).coeff α +
      (matchingDiagonals hpar.1 L k).coeff α ≤ (matchingWeights hpar.1 L k ^ 2).coeff α := by
  simp only [matchingWeights_eq hpar hL, matchingDiagonals_eq hpar hL, pow_two, gradedPoints]
  apply Midpoint.coeffwise_of_pairwise
  exact weighted_forest_stratum_of hpar.1
    (signedFeasibility_of_signed (mat_signed hpar.1)) k j hj hjk

end ForestMatrix
end AxiomII
