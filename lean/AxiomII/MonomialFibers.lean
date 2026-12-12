import AxiomII.Midpoint

/-! Coefficients of point generating polynomials as fixed-total finite fibers. -/

open Finset
open scoped BigOperators

namespace AxiomII.Midpoint

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

/-- The exponent vector of an integral assignment. Bounded assignments are nonnegative. -/
noncomputable def weightExponent (x : E → ℤ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => (x e).toNat)

@[simp] theorem weightExponent_apply (x : E → ℤ) (e : E) :
    weightExponent x e = (x e).toNat := by
  simp [weightExponent]

/-- The multivariate generating polynomial of a finite set of integer assignments. -/
noncomputable def weightPolynomial (s : Finset (E → ℤ)) : MvPolynomial E ℕ :=
  ∑ x ∈ s, MvPolynomial.monomial (weightExponent x) 1

/-- The generating polynomial in which every assignment has its exponents doubled. -/
noncomputable def diagonalPolynomial (s : Finset (E → ℤ)) : MvPolynomial E ℕ :=
  ∑ x ∈ s, MvPolynomial.monomial (weightExponent x + weightExponent x) 1

/-- For nonnegative points, equality of exponent sums is equality of integer totals. -/
theorem weightExponent_add_eq_iff (x y : E → ℤ) (α : E →₀ ℕ)
    (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e) :
    weightExponent x + weightExponent y = α ↔ ∀ e, x e + y e = (α e : ℤ) := by
  constructor
  · intro h e
    have he := congrArg (fun f : E →₀ ℕ => f e) h
    simp only [Finsupp.add_apply, weightExponent_apply] at he
    have hx' := Int.toNat_of_nonneg (hx e)
    have hy' := Int.toNat_of_nonneg (hy e)
    omega
  · intro h
    ext e
    simp only [Finsupp.add_apply, weightExponent_apply]
    have hx' := Int.toNat_of_nonneg (hx e)
    have hy' := Int.toNat_of_nonneg (hy e)
    have he := h e
    omega

/-- Product coefficients count ordered pairs with the indicated total exponent. -/
theorem coeff_weightPolynomial_mul (s t : Finset (E → ℤ)) (α : E →₀ ℕ) :
    (weightPolynomial s * weightPolynomial t).coeff α =
      ((s ×ˢ t).filter fun p => weightExponent p.1 + weightExponent p.2 = α).card := by
  classical
  simp only [weightPolynomial, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm, ← Finset.sum_product']
  simpa using (Finset.sum_boole (R := ℕ)
    (fun p : (E → ℤ) × (E → ℤ) => weightExponent p.1 + weightExponent p.2 = α)
    (s ×ˢ t))

/-- A diagonal polynomial coefficient counts its fixed-total fiber. -/
theorem coeff_diagonalPolynomial (s : Finset (E → ℤ)) (α : E →₀ ℕ) :
    (diagonalPolynomial s).coeff α =
      (s.filter fun x => weightExponent x + weightExponent x = α).card := by
  classical
  simp only [diagonalPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact Finset.sum_boole _ _

/-- The product coefficient is the cardinality of the corresponding pair fiber. -/
theorem coeff_weightPolynomial_points_mul (c : E → ℕ) (B : V → E → ℤ)
    (q : E → ℤ) (b : V → ℤ) (a₁ a₂ : ℤ) (α : E →₀ ℕ) :
    (weightPolynomial (points c B q b a₁) *
      weightPolynomial (points c B q b a₂)).coeff α =
      (pairsAt c B q b a₁ a₂ (fun e => (α e : ℤ))).card := by
  classical
  rw [coeff_weightPolynomial_mul]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, mem_pairsAt]
  constructor
  · rintro ⟨⟨hp₁, hp₂⟩, he⟩
    have h₁ := ((mem_points c B q b a₁ p.1).mp hp₁).1
    have h₂ := ((mem_points c B q b a₂ p.2).mp hp₂).1
    exact ⟨hp₁, hp₂, (weightExponent_add_eq_iff p.1 p.2 α
      (fun e => (h₁ e).1) (fun e => (h₂ e).1)).mp he⟩
  · rintro ⟨hp₁, hp₂, he⟩
    have h₁ := ((mem_points c B q b a₁ p.1).mp hp₁).1
    have h₂ := ((mem_points c B q b a₂ p.2).mp hp₂).1
    exact ⟨⟨hp₁, hp₂⟩, (weightExponent_add_eq_iff p.1 p.2 α
      (fun e => (h₁ e).1) (fun e => (h₂ e).1)).mpr he⟩

/-- The diagonal coefficient is the cardinality of the corresponding diagonal fiber. -/
theorem coeff_diagonalPolynomial_points (c : E → ℕ) (B : V → E → ℤ)
    (q : E → ℤ) (b : V → ℤ) (a : ℤ) (α : E →₀ ℕ) :
    (diagonalPolynomial (points c B q b a)).coeff α =
      (diagonalsAt c B q b a (fun e => (α e : ℤ))).card := by
  classical
  rw [coeff_diagonalPolynomial]
  congr 1
  ext x
  simp only [Finset.mem_filter, diagonalsAt]
  constructor
  · rintro ⟨hx, he⟩
    have hb := ((mem_points c B q b a x).mp hx).1
    exact ⟨hx, (weightExponent_add_eq_iff x x α
      (fun e => (hb e).1) (fun e => (hb e).1)).mp he⟩
  · rintro ⟨hx, he⟩
    have hb := ((mem_points c B q b a x).mp hx).1
    exact ⟨hx, (weightExponent_add_eq_iff x x α
      (fun e => (hb e).1) (fun e => (hb e).1)).mpr he⟩

/-- Any fixed-total pair-plus-diagonal comparison lifts coefficientwise. -/
theorem coeffwise_of_pairwise (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a₁ a₂ a : ℤ)
    (hlocal : ∀ t : E → ℤ,
      (pairsAt c B q b a₁ a₂ t).card + (diagonalsAt c B q b a t).card ≤
        (pairsAt c B q b a a t).card) (α : E →₀ ℕ) :
    (weightPolynomial (points c B q b a₁) *
        weightPolynomial (points c B q b a₂)).coeff α +
      (diagonalPolynomial (points c B q b a)).coeff α ≤
      (weightPolynomial (points c B q b a) *
        weightPolynomial (points c B q b a)).coeff α := by
  rw [coeff_weightPolynomial_points_mul, coeff_diagonalPolynomial_points,
    coeff_weightPolynomial_points_mul]
  exact hlocal _

end AxiomII.Midpoint
