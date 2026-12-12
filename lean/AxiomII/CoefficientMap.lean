import Mathlib

/-! Positive coefficient comparisons survive substitution into natural polynomials. -/

open scoped BigOperators

namespace AxiomII

theorem exists_add_of_mv_coeff_le {E : Type*} (f g : MvPolynomial E ℕ)
    (h : ∀ α, f.coeff α ≤ g.coeff α) : ∃ p, g = f + p := by
  classical
  refine ⟨∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α - f.coeff α), ?_⟩
  ext α
  simp only [AddMonoidAlgebra.coeff_add, Pi.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']
  by_cases hg : α ∈ g.support
  · simp [hg, Nat.add_sub_of_le (h α)]
  · have hzero := MvPolynomial.notMem_support_iff.mp hg
    have hf : f.coeff α = 0 := by have hh := h α; omega
    simp [hg, hf, hzero]

theorem coeff_le_after_eval₂ {E : Type*} (f g : MvPolynomial E ℕ)
    (h : ∀ α, f.coeff α ≤ g.coeff α) (x : E → Polynomial ℕ) (i : ℕ) :
    ((MvPolynomial.eval₂Hom Polynomial.C x) f).coeff i ≤
      ((MvPolynomial.eval₂Hom Polynomial.C x) g).coeff i := by
  obtain ⟨p, hp⟩ := exists_add_of_mv_coeff_le f g h
  rw [hp, map_add, Polynomial.coeff_add]
  omega

/-- For natural polynomials, a coefficientwise upper bound is a sum with a nonnegative polynomial. -/
theorem exists_add_of_coeff_le (f g : Polynomial ℕ)
    (h : ∀ n, f.coeff n ≤ g.coeff n) : ∃ p, g = f + p := by
  classical
  refine ⟨∑ n ∈ g.support, Polynomial.monomial n (g.coeff n - f.coeff n), ?_⟩
  ext i
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
  by_cases hg : i ∈ g.support
  · simp [hg, Nat.add_sub_of_le (h i)]
  · have hzero := Polynomial.notMem_support_iff.mp hg
    have hf : f.coeff i = 0 := by have hh := h i; omega
    simp [hg, hf, hzero]

/-- Evaluating a coefficientwise comparison at a nonnegative real parameter. -/
theorem eval₂_mono_nat_coeff (f g : Polynomial ℕ)
    (h : ∀ i, f.coeff i ≤ g.coeff i) {x : ℝ} (hx : 0 ≤ x) :
    f.eval₂ (Nat.castRingHom ℝ) x ≤ g.eval₂ (Nat.castRingHom ℝ) x := by
  obtain ⟨p, hp⟩ := exists_add_of_coeff_le f g h
  rw [hp, Polynomial.eval₂_add]
  have hn : 0 ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
    rw [Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  linarith

end AxiomII
