import AxiomII.WeightedMatrix
import AxiomII.VectorPolynomial
import AxiomII.CoefficientMap

/-! Coefficientwise log-concavity of the split-role descent statistic. -/

open scoped BigOperators Polynomial
open Finset

namespace AxiomII.WeightedMatrix

noncomputable def peakVar {N par} : Edge N par → ℕ[X]
  | .inl (.inl (_, i)) => if i = 0 then Polynomial.X else 1
  | _ => 1

noncomputable def peakWeight {N par} (x : Edge N par → ℤ) : ℕ :=
  ∑ v : Vertex N, (x (.inl (.inl (v,0)))).toNat

noncomputable def weightedAt {N par} (hp : IsParentMap N par) (L : Finset ℕ) (i : ℕ) : ℕ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C peakVar
    (VectorPolynomial.generating (cap L) (mat hp) (target i))

theorem mat_signed {N par} (hp : IsParentMap N par) : IsSignedIncidence (mat hp) :=
  ⟨left, right hp, ls, rs, left_ne_right hp, ls_sign, rs_sign, fun _ _ => rfl⟩

theorem specialize_monomial {N par} (x : Edge N par → ℤ) :
    MvPolynomial.eval₂Hom Polynomial.C peakVar
      (MvPolynomial.monomial (VectorPolynomial.exponent x) 1) =
        (Polynomial.X : ℕ[X]) ^ peakWeight x := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial]
  simp [Finsupp.prod_fintype, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fin.prod_univ_three, VectorPolynomial.exponent_apply, peakVar, peakWeight,
    Finset.prod_pow_eq_pow_sum]
  change (∏ _h : ForestMatrix.Height N par, (1 : ℕ[X])) = 1
  exact Finset.prod_eq_one fun _ _ => rfl

theorem weightedAt_eq_sum {N par} (hp : IsParentMap N par) (L : Finset ℕ) (i : ℕ) :
    weightedAt hp L i =
      ∑ x ∈ VectorMidpoint.vectorPoints (cap L) (mat hp) (target i),
        Polynomial.X ^ peakWeight x := by
  simp only [weightedAt, VectorPolynomial.generating, map_sum, specialize_monomial]

/-- Splitting the idle role proves log-concavity in the descent index,
coefficient by coefficient in the formal peak weight. -/
theorem weightedAt_coeff_logconcave {N par} (hp : IsParentMap N par)
    (L : Finset ℕ) (i d : ℕ) :
    (weightedAt hp L i * weightedAt hp L (i+2)).coeff d ≤
      (weightedAt hp L (i+1) ^ 2).coeff d := by
  let r : Row N → ℤ := fun v => if v = ForestMatrix.grade N then -1 else 0
  have hl : (fun v => target (i+1) v + 2*r v) = target (N := N) i := by
    funext v
    rcases v with v | (v | v) <;> simp [target, r, ForestMatrix.grade] <;> ring
  have hr : (fun v => target (i+1) v - 2*r v) = target (N := N) (i+2) := by
    funext v
    rcases v with v | (v | v) <;> simp [target, r, ForestMatrix.grade] <;> ring
  have h := VectorPolynomial.coeff_generating_symmetric_of_signed
    (cap L) (mat hp) (target (i+1)) r (mat_signed hp)
  simp only [hl, hr] at h
  have h' := coeff_le_after_eval₂ _ _ h peakVar d
  simpa only [map_mul, weightedAt, pow_two] using h'

/-- The finite generating-polynomial domain is exactly the weighted matrix box. -/
noncomputable def pointToSolution {N par} (hp : IsParentMap N par) (L : Finset ℕ) (i : ℕ) :
    ↥(VectorMidpoint.vectorPoints (cap L) (mat hp) (target i)) ≃ BoxSolution hp L i :=
  Equiv.subtypeEquivRight (fun x => by
    rw [VectorMidpoint.mem_vectorPoints]
    exact and_congr_right fun _ => funext_iff.symm)

/-- The weight in the split box is the number of open endpoints in its merged solution. -/
theorem peakWeight_eq_pairCount {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    peakWeight y.val = pairCount hp y := by
  have h : (peakWeight y.val : ℤ) = (pairCount hp y : ℤ) := by
    rw [peakWeight, Nat.cast_sum, pairCount_coe]
    apply Finset.sum_congr rfl
    intro v _
    exact Int.toNat_of_nonneg (y.property.1 (.inl (.inl (v,0)))).1
  exact_mod_cast h

end AxiomII.WeightedMatrix
