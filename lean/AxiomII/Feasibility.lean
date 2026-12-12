import Mathlib

/-!
# Signed incidence feasibility

This file defines the finite signed incidence feasibility problem and proves a
reduction to capacities at most two. The full graph-theoretic existence theorem
is not assumed or asserted as proved here.
-/

namespace AxiomII

open scoped BigOperators

/-- An integer point in the parity-restricted box with coordinate capacities `m`. -/
def ParityBox {E : Type*} (m x : E → ℤ) : Prop :=
  ∀ e, |x e| ≤ m e ∧ (2 : ℤ) ∣ x e - m e

/-- The linear map associated to an integral matrix. -/
def incidence {V E : Type*} [Fintype E] (B : V → E → ℤ)
    (x : E → ℤ) (v : V) : ℤ :=
  ∑ e, B v e * x e

/-- Signed incidence matrices of loopless multigraphs, with parallel edges allowed. -/
def IsSignedIncidence {V E : Type*} [DecidableEq V] (B : V → E → ℤ) : Prop :=
  ∃ (u v : E → V) (s t : E → ℤ),
    (∀ e, u e ≠ v e) ∧
    (∀ e, s e = 1 ∨ s e = -1) ∧
    (∀ e, t e = 1 ∨ t e = -1) ∧
    (∀ w e, B w e = (if u e = w then s e else 0) +
                       (if v e = w then t e else 0))

/-- The statement to be shown for signed incidence systems. -/
def SignedFeasibility {V E : Type*} [Fintype E] [DecidableEq V]
    (B : V → E → ℤ) : Prop :=
  ∀ (m x : E → ℤ), ParityBox m x →
    (∀ v, (4 : ℤ) ∣ incidence B x v) →
    ∃ y, ParityBox m y ∧ ∀ v, incidence B y v = 0

/-- Choose a small representative of an integer modulo four. -/
def modFourRepresentative (z : ℤ) : ℤ :=
  if z % 4 = 3 then -1 else z % 4

lemma modFourRepresentative_spec (z : ℤ) :
    |modFourRepresentative z| ≤ |z| ∧
    |modFourRepresentative z| ≤ 2 ∧
    (4 : ℤ) ∣ z - modFourRepresentative z := by
  have hnonneg : 0 ≤ z % 4 := Int.emod_nonneg z (by norm_num)
  have hlt : z % 4 < 4 := Int.emod_lt_of_pos z (by norm_num)
  have hlower : -|z| ≤ z := neg_abs_le z
  have hupper : z ≤ |z| := le_abs_self z
  have hdiv : (4 : ℤ) ∣ z - z % 4 := by
    exact ⟨z / 4, by omega⟩
  rcases hdiv with ⟨k, hk⟩
  unfold modFourRepresentative
  split_ifs with h
  · have hm : |(-1 : ℤ)| = 1 := by norm_num
    rw [hm]
    refine ⟨?_, by norm_num, ?_⟩
    · omega
    · exact ⟨k + 1, by omega⟩
  · have hrem : |z % 4| = z % 4 := abs_of_nonneg hnonneg
    rw [hrem]
    refine ⟨?_, ?_, ⟨k, hk⟩⟩ <;> omega

/-- The clipping operation preserves all linear equations modulo four. -/
lemma incidence_modFourRepresentative {V E : Type*} [Fintype E]
    (B : V → E → ℤ) (x : E → ℤ) (v : V) :
    (4 : ℤ) ∣ incidence B x v -
      incidence B (fun e => modFourRepresentative (x e)) v := by
  classical
  unfold incidence
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro e he
  have h := (modFourRepresentative_spec (x e)).2.2
  convert dvd_mul_of_dvd_right h (B v e) using 1 <;> ring

/-- If feasibility is known when all capacities are at most two, it follows for
arbitrary capacities. This reduction works for any integral matrix, not only
signed incidence matrices. -/
theorem signedFeasibility_of_small {V E : Type*} [Fintype E] [DecidableEq V]
    (B : V → E → ℤ)
    (small : ∀ (m x : E → ℤ),
      (∀ e, m e ≤ 2) → ParityBox m x →
      (∀ v, (4 : ℤ) ∣ incidence B x v) →
      ∃ y, ParityBox m y ∧ ∀ v, incidence B y v = 0) :
    SignedFeasibility B := by
  intro m x hx hdiv
  let x' : E → ℤ := fun e => modFourRepresentative (x e)
  let m' : E → ℤ := fun e => |x' e|
  have hsmall : ∀ e, m' e ≤ 2 := by
    intro e
    exact (modFourRepresentative_spec (x e)).2.1
  have hbox : ParityBox m' x' := by
    intro e
    constructor
    · exact le_refl _
    · dsimp [m']
      by_cases h : 0 ≤ x' e
      · rw [abs_of_nonneg h, sub_self]; exact dvd_zero _
      · rw [abs_of_neg (lt_of_not_ge h)]
        exact ⟨x' e, by ring⟩
  have hdiv' : ∀ v, (4 : ℤ) ∣ incidence B x' v := by
    intro v
    have hdiff := incidence_modFourRepresentative B x v
    dsimp [x']
    have := dvd_sub (hdiv v) hdiff
    simpa only [sub_sub_cancel] using this
  obtain ⟨y, hy, hz⟩ := small m' x' hsmall hbox hdiv'
  refine ⟨y, ?_, hz⟩
  intro e
  have hrep := modFourRepresentative_spec (x e)
  have hmod4 := hrep.2.2
  have hm := (hx e).2
  have hypar := (hy e).2
  constructor
  · exact le_trans (hy e).1 (le_trans hrep.1 (hx e).1)
  · dsimp [m', x'] at *
    rcases hmod4 with ⟨k, hk⟩
    rcases hm with ⟨j, hj⟩
    rcases hypar with ⟨l, hl⟩
    by_cases h : 0 ≤ modFourRepresentative (x e)
    · rw [abs_of_nonneg h] at hl
      exact ⟨l + j - 2 * k, by omega⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hl
      exact ⟨l + j - 2 * k - modFourRepresentative (x e), by omega⟩

/-- A run through directed edges. Each pair is its entrance and exit incidence
sign; each list entry is the selected edge sign. The first and last integers
are the required entrance contribution before the first and after the last
edge, respectively. -/
inductive SignedRun : List (ℤ × ℤ) → ℤ → ℤ → List ℤ → Prop
  | nil (a : ℤ) : SignedRun [] a a []
  | cons {a b q x y : ℤ} {steps : List (ℤ × ℤ)} {qs : List ℤ}
      (hq : q = 1 ∨ q = -1) (ha : a * q = x)
      (rest : SignedRun steps (-b * q) y qs) :
      SignedRun ((a,b) :: steps) x y (q :: qs)

/-- The factor taking one required entrance contribution to the next. -/
def transport (p : ℤ × ℤ) : ℤ := -p.1 * p.2

/-- Propagation around a signed walk. If the product of the transport factors
is one, the starting contribution is recovered, so the run closes. -/
theorem signedRun_exists (steps : List (ℤ × ℤ))
    (hsteps : ∀ p ∈ steps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1))
    (x : ℤ) (hx : x = 1 ∨ x = -1) :
    ∃ qs, SignedRun steps x ((steps.map transport).prod * x) qs := by
  induction steps generalizing x with
  | nil =>
      refine ⟨[], ?_⟩
      simpa using SignedRun.nil x
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      have hp := hsteps (a,b) (by simp)
      have hs : ∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1) := by
        intro p hp
        exact hsteps p (by simp [hp])
      have hq : a * x = 1 ∨ a * x = -1 := by
        rcases hp.1 with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num
      have ha : a * (a * x) = x := by
        rcases hp.1 with rfl | rfl <;> ring
      have hy : -b * (a * x) = 1 ∨ -b * (a * x) = -1 := by
        rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl <;>
          rcases hx with rfl | rfl <;> norm_num
      obtain ⟨qs, hrun⟩ := ih hs (-b * (a * x)) hy
      refine ⟨a * x :: qs, ?_⟩
      have hr := SignedRun.cons hq ha hrun
      convert hr using 1 <;> simp [transport] <;> ring

theorem signedRun_cycle (steps : List (ℤ × ℤ))
    (hsteps : ∀ p ∈ steps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1))
    (hcycle : (steps.map transport).prod = 1) :
    ∃ qs, SignedRun steps 1 1 qs := by
  obtain ⟨qs, hrun⟩ := signedRun_exists steps hsteps 1 (Or.inl rfl)
  exact ⟨qs, by simpa [hcycle] using hrun⟩

/-- A directed traversal of one signed edge. -/
structure SignedStep (V : Type*) where
  start : V
  finish : V
  entrance : ℤ
  exit : ℤ

def SignedStep.signs {V : Type*} (s : SignedStep V) : ℤ × ℤ :=
  (s.entrance, s.exit)

/-- A list of signed steps whose successive endpoints meet. -/
inductive DirectedWalk {V : Type*} : V → V → List (SignedStep V) → Prop
  | nil (v : V) : DirectedWalk v v []
  | cons (s : SignedStep V) {v : V} {steps : List (SignedStep V)}
      (rest : DirectedWalk s.finish v steps) :
      DirectedWalk s.start v (s :: steps)

/-- The divergence of selected edge signs along a list of directed steps. -/
def walkDivergence {V : Type*} [DecidableEq V] :
    List (SignedStep V) → List ℤ → V → ℤ
  | s :: steps, q :: qs, v =>
      (if s.start = v then s.entrance * q else 0) +
      (if s.finish = v then s.exit * q else 0) + walkDivergence steps qs v
  | _, _, _ => 0

/-- Local cancellation telescopes along a directed walk, leaving only its
initial and terminal contributions. -/
theorem signedRun_divergence {V : Type*} [DecidableEq V]
    {u v : V} {steps : List (SignedStep V)}
    (walk : DirectedWalk u v steps) {x y : ℤ} {qs : List ℤ}
    (run : SignedRun (steps.map SignedStep.signs) x y qs) (w : V) :
    walkDivergence steps qs w = (if u = w then x else 0) - (if v = w then y else 0) := by
  induction walk generalizing x y qs with
  | nil v =>
      cases run
      simp [walkDivergence]
  | cons s rest ih =>
      simp only [List.map_cons, SignedStep.signs] at run
      cases run with
      | cons hq ha hr =>
          have ht := ih hr
          simp only [walkDivergence, ht]
          split_ifs <;> simp_all <;> ring

/-- A closed transport-consistent run has zero divergence at every vertex. -/
theorem signedRun_cycle_divergence {V : Type*} [DecidableEq V]
    {v : V} {steps : List (SignedStep V)}
    (walk : DirectedWalk v v steps) {x : ℤ} {qs : List ℤ}
    (run : SignedRun (steps.map SignedStep.signs) x x qs) :
    ∀ w, walkDivergence steps qs w = 0 := by
  intro w
  rw [signedRun_divergence walk run w]
  ring

/-- For signed steps, the transport product and the sum of `1 + a*b`
are complementary modulo four. -/
theorem transport_product_mod_four (steps : List (ℤ × ℤ))
    (hsteps : ∀ p ∈ steps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1)) :
    ((steps.map transport).prod = 1 ∨ (steps.map transport).prod = -1) ∧
    (4 : ℤ) ∣ (steps.map (fun p => 1 + p.1 * p.2)).sum +
      (steps.map transport).prod - 1 := by
  induction steps with
  | nil => simp
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      have hp := hsteps (a,b) (by simp)
      have hs : ∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1) := by
        intro p hp
        exact hsteps p (by simp [hp])
      have h := ih hs
      rcases h with ⟨hprod, ⟨k, hk⟩⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, transport]
      rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl <;>
        rcases hprod with hp | hp <;> simp only [hp] at * <;> norm_num at * <;>
        omega

/-- Divisibility of the signed-edge parity sum forces consistent transport
around the cycle. -/
theorem transport_product_one (steps : List (ℤ × ℤ))
    (hsteps : ∀ p ∈ steps, (p.1 = 1 ∨ p.1 = -1) ∧
                              (p.2 = 1 ∨ p.2 = -1))
    (hdiv : (4 : ℤ) ∣ (steps.map (fun p => 1 + p.1 * p.2)).sum) :
    (steps.map transport).prod = 1 := by
  obtain ⟨hprod, hcong⟩ := transport_product_mod_four steps hsteps
  rcases hprod with h | h
  · exact h
  · rcases hdiv with ⟨j, hj⟩
    rcases hcong with ⟨k, hk⟩
    rw [h] at hk
    omega

/-- A signed unit assignment gives the same edge parity contribution modulo
four as `1 + a*b`. -/
theorem signed_unit_parity (a b q : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hq : q = 1 ∨ q = -1) :
    (4 : ℤ) ∣ (a + b) * q - (1 + a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hq with rfl | rfl <;> norm_num

end AxiomII
