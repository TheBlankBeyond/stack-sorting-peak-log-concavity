import Mathlib
import AxiomII.VectorMidpoint
import AxiomII.SignedTour

/-! The fixed-total cardinality is the coefficient of the associated product. -/

namespace AxiomII.VectorPolynomial

open Finset
open AxiomII.Midpoint
open AxiomII.VectorMidpoint

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

/-- Bounded nonnegative integer vectors, viewed as monomial exponents. -/
noncomputable def exponent (x : E → ℤ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => (x e).toNat)

@[simp] lemma exponent_apply (x : E → ℤ) (e : E) : exponent x e = (x e).toNat := by
  rfl

/-- The multivariate generating polynomial of a bounded vector fiber. -/
noncomputable def generating (c : E → ℕ) (B : V → E → ℤ) (b : V → ℤ) :
    MvPolynomial E ℕ := by
  classical
  exact ∑ x ∈ vectorPoints c B b, MvPolynomial.monomial (exponent x) 1

lemma exponent_add_eq_iff (x y : E → ℤ) (u : E →₀ ℕ)
    (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e) :
    exponent x + exponent y = u ↔ ∀ e, x e + y e = (u e : ℤ) := by
  constructor
  · intro h e
    have hh := congrArg (fun z : E →₀ ℕ => z e) h
    simp only [Finsupp.add_apply, exponent_apply] at hh
    have hx' := Int.toNat_of_nonneg (hx e)
    have hy' := Int.toNat_of_nonneg (hy e)
    omega
  · intro h
    ext e
    simp only [Finsupp.add_apply, exponent_apply]
    have hh := h e
    have hx' := Int.toNat_of_nonneg (hx e)
    have hy' := Int.toNat_of_nonneg (hy e)
    omega

/-- The product coefficient is exactly the size of the corresponding total fiber. -/
theorem coeff_generating_mul (c : E → ℕ) (B : V → E → ℤ)
    (b₁ b₂ : V → ℤ) (u : E →₀ ℕ) :
    (generating c B b₁ * generating c B b₂).coeff u =
      (vectorPairsAt c B b₁ b₂ (fun e => (u e : ℤ))).card := by
  classical
  simp only [generating, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm]
  have hprod := Finset.sum_product (vectorPoints c B b₁) (vectorPoints c B b₂)
    (fun p => if exponent p.1 + exponent p.2 = u then (1 : ℕ) else 0)
  rw [← hprod]
  rw [vectorPairsAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  have hx := ((mem_vectorPoints _ _ _ _).mp hp₁).1
  have hy := ((mem_vectorPoints _ _ _ _).mp hp₂).1
  have hh := exponent_add_eq_iff p.1 p.2 u (fun e => (hx e).1) (fun e => (hy e).1)
  simp only [hh]

/-- Coefficientwise midpoint log-concavity of the generating polynomials. -/
theorem coeff_generating_symmetric (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (hbox : ∀ m : E → ℕ,
      (vectorBoxFlows B m (fun v => 4*r v)).card ≤
        (vectorBoxFlows B m (fun _ => 0)).card)
    (u : E →₀ ℕ) :
    (generating c B (fun v => b v + 2*r v) *
      generating c B (fun v => b v - 2*r v)).coeff u ≤
      (generating c B b * generating c B b).coeff u := by
  rw [coeff_generating_mul, coeff_generating_mul]
  exact vectorPairsAt_le_of_box_all c B b r hbox (fun e => (u e : ℤ))

/-- Coefficientwise result assuming only signed-flow central feasibility. -/
theorem coeff_generating_symmetric_of_feasible (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (feasible : ∀ m : E → ℕ,
      (AxiomII.Counting.vectorFlows B m (fun v => 4*r v)).Nonempty →
        (AxiomII.Counting.vectorFlows B m 0).Nonempty)
    (u : E →₀ ℕ) :
    (generating c B (fun v => b v + 2*r v) *
      generating c B (fun v => b v - 2*r v)).coeff u ≤
      (generating c B b * generating c B b).coeff u := by
  rw [coeff_generating_mul, coeff_generating_mul]
  exact vectorPairsAt_le_of_feasible c B b r feasible (fun e => (u e : ℤ))

/-- The coefficientwise polynomial theorem under matrix-level central feasibility. -/
theorem coeff_generating_symmetric_of_signedFeasibility [DecidableEq V]
    (c : E → ℕ) (B : V → E → ℤ) (b r : V → ℤ)
    (hcenter : AxiomII.SignedFeasibility B) (u : E →₀ ℕ) :
    (generating c B (fun v => b v + 2*r v) *
      generating c B (fun v => b v - 2*r v)).coeff u ≤
      (generating c B b * generating c B b).coeff u := by
  apply coeff_generating_symmetric c B b r ?_ u
  intro m
  rw [vectorBoxFlows_eq_counting, vectorBoxFlows_eq_counting]
  exact AxiomII.Counting.vectorFlows_card_le_of_signedFeasibility B hcenter r m

/-- Pointwise fixed-total comparison for every signed incidence matrix. -/
theorem vectorPairsAt_le_of_signed [DecidableEq V]
    (c : E → ℕ) (B : V → E → ℤ) (b r : V → ℤ)
    (hB : AxiomII.IsSignedIncidence B) (t : E → ℤ) :
    (vectorPairsAt c B (fun v => b v + 2*r v) (fun v => b v - 2*r v) t).card ≤
      (vectorPairsAt c B b b t).card := by
  apply vectorPairsAt_le_of_box_all c B b r ?_ t
  intro m
  rw [vectorBoxFlows_eq_counting, vectorBoxFlows_eq_counting]
  exact AxiomII.Counting.vectorFlows_card_le_of_signedFeasibility B
    (AxiomII.signedFeasibility_of_signed hB) r m

/-- Coefficientwise midpoint log-concavity for signed incidence systems. -/
theorem coeff_generating_symmetric_of_signed [DecidableEq V]
    (c : E → ℕ) (B : V → E → ℤ) (b r : V → ℤ)
    (hB : AxiomII.IsSignedIncidence B) (u : E →₀ ℕ) :
    (generating c B (fun v => b v + 2*r v) *
      generating c B (fun v => b v - 2*r v)).coeff u ≤
      (generating c B b * generating c B b).coeff u := by
  apply coeff_generating_symmetric_of_signedFeasibility c B b r ?_ u
  exact AxiomII.signedFeasibility_of_signed hB

end AxiomII.VectorPolynomial
