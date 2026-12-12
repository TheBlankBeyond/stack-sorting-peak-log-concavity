import Mathlib

/-!
Finite counting of centered integral flows.  The Eulerian central-feasibility
statement is kept as an explicit hypothesis; the proof here is purely the
midpoint induction.
-/

namespace AxiomII.Counting

open Finset

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

/-- The finite integer box, before imposing the parity condition. -/
def integerBox (m : E → ℕ) : Finset (E → ℤ) :=
  Fintype.piFinset fun e => Finset.Icc (-(m e : ℤ)) (m e : ℤ)

/-- A centered box has step two, with parity determined by its radius. -/
def centered (m : E → ℕ) (x : E → ℤ) : Prop :=
  ∀ e, -(m e : ℤ) ≤ x e ∧ x e ≤ (m e : ℤ) ∧ (x e - (m e : ℤ)) % 2 = 0

/-- The homogeneous row equations associated with an integral matrix. -/
def balanced (B : V → E → ℤ) (x : E → ℤ) : Prop :=
  ∀ v, ∑ e, B v e * x e = 0

/-- Integer linear statistic at the distinguished row. -/
def defect (q : E → ℤ) (x : E → ℤ) : ℤ :=
  ∑ e, q e * x e

/-- The feasible flows in a centered box with prescribed defect. -/
noncomputable def flows (B : V → E → ℤ) (q : E → ℤ) (m : E → ℕ) (d : ℤ) : Finset (E → ℤ) := by
  classical
  exact (integerBox m).filter fun x => centered m x ∧ balanced B x ∧ defect q x = d


/-- The componentwise midpoint and half-difference. -/
def midpoint (x y : E → ℤ) : E → ℤ := fun e => (x e + y e) / 2
def halfDiff (x y : E → ℤ) : E → ℤ := fun e => (x e - y e) / 2

def residual (m : E → ℕ) (u : E → ℤ) : E → ℕ :=
  fun e => m e - (u e).natAbs

noncomputable def midpointSet (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) : Finset (E → ℤ) := by
  classical
  exact (integerBox m).filter fun u => balanced B u ∧ defect q u = 0

@[simp] theorem mem_integerBox {m : E → ℕ} {x : E → ℤ} :
    x ∈ integerBox m ↔ ∀ e, -(m e : ℤ) ≤ x e ∧ x e ≤ (m e : ℤ) := by
  simp [integerBox, Fintype.mem_piFinset]

@[simp] theorem mem_flows {B : V → E → ℤ} {q : E → ℤ}
    {m : E → ℕ} {d : ℤ} {x : E → ℤ} :
    x ∈ flows B q m d ↔ centered m x ∧ balanced B x ∧ defect q x = d := by
  classical
  simp only [flows, Finset.mem_filter, mem_integerBox]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun e => ⟨(h.1 e).1, (h.1 e).2.1⟩, h⟩

@[simp] theorem mem_midpointSet {B : V → E → ℤ} {q : E → ℤ}
    {m : E → ℕ} {u : E → ℤ} :
    u ∈ midpointSet B q m ↔
      (∀ e, -(m e : ℤ) ≤ u e ∧ u e ≤ (m e : ℤ)) ∧ balanced B u ∧ defect q u = 0 := by
  classical
  simp [midpointSet]

@[simp] theorem zero_mem_midpointSet (B : V → E → ℤ) (q : E → ℤ) (m : E → ℕ) :
    (0 : E → ℤ) ∈ midpointSet B q m := by
  simp [balanced, defect]

@[simp] theorem residual_zero (m : E → ℕ) : residual m 0 = m := by
  funext e
  simp [residual]

theorem midpoint_coordinate (m x y : ℤ)
    (hx : -m ≤ x ∧ x ≤ m ∧ (x-m)%2=0)
    (hy : -m ≤ y ∧ y ≤ m ∧ (y-m)%2=0) :
    let u := (x+y)/2
    let v := (x-y)/2
    x = u+v ∧ y=u-v ∧ -m ≤ u ∧ u ≤ m ∧
      -(m-|u|) ≤ v ∧ v ≤ m-|u| ∧ (v-(m-|u|))%2=0 := by
  dsimp
  have h1 : 2*((x+y)/2)=x+y := by omega
  have h2 : 2*((x-y)/2)=x-y := by omega
  by_cases hp : 0 ≤ (x+y)/2
  · rw [abs_of_nonneg hp]
    omega
  · rw [abs_of_neg (by omega : (x+y)/2 < 0)]
    omega

theorem inverse_midpoint_coordinate (m u v : ℤ)
    (hv : -(m-|u|) ≤ v ∧ v ≤ m-|u| ∧ (v-(m-|u|))%2=0) :
    -m ≤ u+v ∧ u+v ≤ m ∧ ((u+v)-m)%2=0 ∧
    -m ≤ u-v ∧ u-v ≤ m ∧ ((u-v)-m)%2=0 := by
  by_cases hp : 0 ≤ u
  · rw [abs_of_nonneg hp] at hv
    omega
  · rw [abs_of_neg (by omega : u < 0)] at hv
    omega

/-- Casting the residual radius back to the integer interval. -/
theorem residual_cast (m : E → ℕ) (u : E → ℤ)
    (hu : ∀ e, -(m e : ℤ) ≤ u e ∧ u e ≤ (m e : ℤ)) (e : E) :
    (residual m u e : ℤ) = (m e : ℤ) - |u e| := by
  have ha : |u e| ≤ (m e : ℤ) := abs_le.mpr (hu e)
  have hn : (u e).natAbs ≤ m e := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact ha
  simp only [residual, Nat.cast_sub hn, Int.natCast_natAbs]


@[simp] theorem defect_add (q : E → ℤ) (x y : E → ℤ) :
    defect q (x+y) = defect q x + defect q y := by
  simp [defect, mul_add, Finset.sum_add_distrib]

@[simp] theorem defect_sub (q : E → ℤ) (x y : E → ℤ) :
    defect q (x-y) = defect q x - defect q y := by
  simp [defect, mul_sub, Finset.sum_sub_distrib]

/-- The forward midpoint map sends opposite-defect flows to the smaller box. -/
theorem midpoint_forward (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) (x y : E → ℤ)
    (hx : x ∈ flows B q m d) (hy : y ∈ flows B q m (-d)) :
    midpoint x y ∈ midpointSet B q m ∧
      halfDiff x y ∈ flows B q (residual m (midpoint x y)) d := by
  obtain ⟨hxc, hxb, hxq⟩ := mem_flows.mp hx
  obtain ⟨hyc, hyb, hyq⟩ := mem_flows.mp hy
  have hc (e : E) := midpoint_coordinate (m e : ℤ) (x e) (y e) (hxc e) (hyc e)
  have hxy1 : x = midpoint x y + halfDiff x y := by
    funext e
    exact (hc e).1
  have hxy2 : y = midpoint x y - halfDiff x y := by
    funext e
    exact (hc e).2.1
  have hu : ∀ e, -(m e : ℤ) ≤ midpoint x y e ∧ midpoint x y e ≤ (m e : ℤ) := by
    intro e
    exact ⟨(hc e).2.2.1, (hc e).2.2.2.1⟩
  have hv : centered (residual m (midpoint x y)) (halfDiff x y) := by
    intro e
    rw [residual_cast m (midpoint x y) hu e]
    exact (hc e).2.2.2.2
  have hub : balanced B (midpoint x y) := by
    intro v
    have h1 := hxb v
    have h2 := hyb v
    change defect (B v) x = 0 at h1
    change defect (B v) y = 0 at h2
    rw [hxy1, defect_add] at h1
    rw [hxy2, defect_sub] at h2
    change defect (B v) (midpoint x y) = 0
    omega
  have hvb : balanced B (halfDiff x y) := by
    intro v
    have h1 := hxb v
    have h2 := hyb v
    change defect (B v) x = 0 at h1
    change defect (B v) y = 0 at h2
    rw [hxy1, defect_add] at h1
    rw [hxy2, defect_sub] at h2
    change defect (B v) (halfDiff x y) = 0
    omega
  rw [hxy1, defect_add] at hxq
  rw [hxy2, defect_sub] at hyq
  constructor
  · apply mem_midpointSet.mpr
    exact ⟨hu, hub, by omega⟩
  · apply mem_flows.mpr
    exact ⟨hv, hvb, by omega⟩

/-- Reconstruction from a midpoint and residual flow. -/
theorem midpoint_backward (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) (u v : E → ℤ)
    (hu : u ∈ midpointSet B q m) (hv : v ∈ flows B q (residual m u) d) :
    u+v ∈ flows B q m d ∧ u-v ∈ flows B q m (-d) := by
  obtain ⟨hubox, hub, huq⟩ := mem_midpointSet.mp hu
  obtain ⟨hvc, hvb, hvq⟩ := mem_flows.mp hv
  have hc (e : E) := hvc e
  have hcoord (e : E) := inverse_midpoint_coordinate (m e : ℤ) (u e) (v e) (by
    simpa only [residual_cast m u hubox e] using hc e)
  have hleft : centered m (u+v) := by
    intro e
    exact ⟨(hcoord e).1, (hcoord e).2.1, (hcoord e).2.2.1⟩
  have hright : centered m (u-v) := by
    intro e
    exact (hcoord e).2.2.2
  have hbadd : balanced B (u+v) := by
    intro w
    change defect (B w) (u+v) = 0
    rw [defect_add]
    have h1 : defect (B w) u = 0 := hub w
    have h2 : defect (B w) v = 0 := hvb w
    omega
  have hbsub : balanced B (u-v) := by
    intro w
    change defect (B w) (u-v) = 0
    rw [defect_sub]
    have h1 : defect (B w) u = 0 := hub w
    have h2 : defect (B w) v = 0 := hvb w
    omega
  constructor
  · apply mem_flows.mpr
    exact ⟨hleft, hbadd, by simp [huq, hvq]⟩
  · apply mem_flows.mpr
    exact ⟨hright, hbsub, by simp [huq, hvq]⟩


/-- The midpoint bijection and its finite-fiber counting identity. -/
theorem midpoint_count (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) :
    (flows B q m d).card * (flows B q m (-d)).card =
      ∑ u ∈ midpointSet B q m, (flows B q (residual m u) d).card := by
  classical
  let S := (flows B q m d).product (flows B q m (-d))
  let T := (midpointSet B q m).sigma (fun u => flows B q (residual m u) d)
  have hcard : S.card = T.card := by
    apply Finset.card_nbij'
      (fun p => ⟨midpoint p.1 p.2, halfDiff p.1 p.2⟩)
      (fun uv => (uv.1 + uv.2, uv.1 - uv.2))
    · intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_sigma.mpr (midpoint_forward B q m d p.1 p.2 hx hy)
    · intro uv huv
      obtain ⟨hu, hv⟩ := Finset.mem_sigma.mp huv
      exact Finset.mem_product.mpr (midpoint_backward B q m d uv.1 uv.2 hu hv)
    · intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨hxc, _, _⟩ := mem_flows.mp hx
      obtain ⟨hyc, _, _⟩ := mem_flows.mp hy
      apply Prod.ext <;> funext e
      · exact ((midpoint_coordinate (m e : ℤ) (p.1 e) (p.2 e) (hxc e) (hyc e)).1).symm
      · exact ((midpoint_coordinate (m e : ℤ) (p.1 e) (p.2 e) (hxc e) (hyc e)).2.1).symm
    · intro uv huv
      cases uv with
      | mk u v =>
        have h1 : midpoint (u+v) (u-v) = u := by
          funext e
          simp only [midpoint, Pi.add_apply, Pi.sub_apply]
          omega
        have h2 : halfDiff (u+v) (u-v) = v := by
          funext e
          simp only [halfDiff, Pi.add_apply, Pi.sub_apply]
          omega
        simp [h1, h2]
  simpa [S, T] using hcard


/-- Negating a flow negates its defect and preserves its centered box. -/
theorem neg_mem_flows (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) (x : E → ℤ) (hx : x ∈ flows B q m d) :
    -x ∈ flows B q m (-d) := by
  obtain ⟨hxc, hxb, hxq⟩ := mem_flows.mp hx
  apply mem_flows.mpr
  constructor
  · intro e
    have h := hxc e
    simp only [Pi.neg_apply]
    omega
  constructor
  · intro v
    have h := hxb v
    simp only [balanced, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at *
    omega
  · change (∑ e, q e * x e) = d at hxq
    simp [defect, mul_neg, Finset.sum_neg_distrib, hxq]

theorem flows_card_neg (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) :
    (flows B q m d).card = (flows B q m (-d)).card := by
  classical
  apply Finset.card_nbij' (fun x => -x) (fun x => -x)
  · intro x hx
    exact neg_mem_flows B q m d x hx
  · intro x hx
    simpa using neg_mem_flows B q m (-d) x hx
  · intro x hx
    simp
  · intro x hx
    simp

/-- Any nonzero midpoint reduces the total radius. -/
theorem residual_smaller (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (u : E → ℤ) (hu : u ∈ midpointSet B q m) (huz : u ≠ 0) :
    (∑ e, residual m u e) < ∑ e, m e := by
  classical
  apply Finset.sum_lt_sum
  · intro e he
    exact Nat.sub_le _ _
  · have hex : ∃ e, u e ≠ 0 := by
      by_contra h
      push_neg at h
      apply huz
      funext e
      exact h e
    obtain ⟨e, he⟩ := hex
    refine ⟨e, Finset.mem_univ e, ?_⟩
    have hpositive : 0 < (u e).natAbs := Int.natAbs_pos.mpr he
    have hubox := (mem_midpointSet.mp hu).1
    have hbound : (u e).natAbs ≤ m e := by
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
      exact abs_le.mpr (hubox e)
    exact Nat.sub_lt (lt_of_lt_of_le hpositive hbound) hpositive

/-- The difference of squares, grouped by the common midpoint. -/
theorem midpoint_identity (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (d : ℤ) :
    ((flows B q m 0).card : ℤ)^2 - ((flows B q m d).card : ℤ)^2 =
      ∑ u ∈ midpointSet B q m,
        (((flows B q (residual m u) 0).card : ℤ) -
         ((flows B q (residual m u) d).card : ℤ)) := by
  have h0 := congrArg (fun n : ℕ => (n : ℤ)) (midpoint_count B q m 0)
  have hd := congrArg (fun n : ℕ => (n : ℤ)) (midpoint_count B q m d)
  rw [← flows_card_neg B q m d] at hd
  simp only [neg_zero, Nat.cast_mul, Nat.cast_sum] at h0 hd
  rw [Finset.sum_sub_distrib]
  nlinarith

/-- Abstract strong induction behind the midpoint argument.  The identity is a
counting identity, while `feasible` is the Eulerian existence input. -/
theorem midpoint_induction
    (c b : (E → ℕ) → ℤ)
    (midpoints : (E → ℕ) → Finset (E → ℤ))
    (shrink : (E → ℕ) → (E → ℤ) → (E → ℕ))
    (nonneg_c : ∀ m, 0 ≤ c m)
    (nonneg_b : ∀ m, 0 ≤ b m)
    (zero_mem : ∀ m, (0 : E → ℤ) ∈ midpoints m)
    (shrink_zero : ∀ m, shrink m 0 = m)
    (smaller : ∀ m u, u ∈ midpoints m → u ≠ 0 →
      (∑ e, shrink m u e) < ∑ e, m e)
    (identity : ∀ m, c m ^ 2 - b m ^ 2 =
      ∑ u ∈ midpoints m, (c (shrink m u) - b (shrink m u)))
    (feasible : ∀ m, 0 < b m → 0 < c m)
    (m : E → ℕ) : b m ≤ c m := by
  classical
  suffices h : ∀ n m, (∑ e, m e) = n → b m ≤ c m by
    exact h _ m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    have hs : ∀ u ∈ midpoints m, u ≠ 0 → b (shrink m u) ≤ c (shrink m u) := by
      intro u hu huz
      apply ih _ ?_ _ rfl
      rw [← hm]
      exact smaller m u hu huz
    have hsum : 0 ≤ ∑ u ∈ (midpoints m).erase 0,
        (c (shrink m u) - b (shrink m u)) := by
      apply Finset.sum_nonneg
      intro u hu
      have hmemb := (Finset.mem_erase.mp hu).2
      have hne := (Finset.mem_erase.mp hu).1
      exact sub_nonneg.mpr (hs u hmemb hne)
    have hsplit := Finset.add_sum_erase (midpoints m)
      (fun u => c (shrink m u) - b (shrink m u)) (zero_mem m)
    rw [shrink_zero] at hsplit
    have hdiff : c m ^ 2 - b m ^ 2 ≥ c m - b m := by
      rw [identity m]
      linarith
    by_contra hnot
    have hlt : c m < b m := lt_of_not_ge hnot
    have hbpos : 0 < b m := lt_of_le_of_lt (nonneg_c m) hlt
    have hcpos : 0 < c m := feasible m hbpos
    have hprod : 0 < (b m - c m) * (c m + b m - 1) := by
      apply mul_pos
      · omega
      · omega
    nlinarith

/-- Signed box counting, conditional only on central feasibility at the
specified defect for every residual box.  The defect is arbitrary. -/
theorem flows_card_le_of_feasible (B : V → E → ℤ) (q : E → ℤ) (d : ℤ)
    (feasible : ∀ m : E → ℕ,
      (flows B q m d).Nonempty → (flows B q m 0).Nonempty)
    (m : E → ℕ) : (flows B q m d).card ≤ (flows B q m 0).card := by
  classical
  have hf : ∀ r : E → ℕ, 0 < ((flows B q r d).card : ℤ) →
      0 < ((flows B q r 0).card : ℤ) := by
    intro r hpos
    have hn : (flows B q r d).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    have hc : 0 < (flows B q r 0).card := Finset.card_pos.mpr (feasible r hn)
    exact_mod_cast hc
  have h : ((flows B q m d).card : ℤ) ≤ ((flows B q m 0).card : ℤ) := by
    apply midpoint_induction
      (fun r => ((flows B q r 0).card : ℤ))
      (fun r => ((flows B q r d).card : ℤ))
      (midpointSet B q) residual
    · intro r
      exact Int.natCast_nonneg _
    · intro r
      exact Int.natCast_nonneg _
    · exact zero_mem_midpointSet B q
    · exact residual_zero
    · exact residual_smaller B q
    · intro r
      exact midpoint_identity B q r d
    · exact hf
  exact_mod_cast h

end AxiomII.Counting
