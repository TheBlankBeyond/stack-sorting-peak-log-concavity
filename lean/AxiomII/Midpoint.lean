import Mathlib
import AxiomII.Counting

/-!
The fixed-total midpoint bijection for bounded integral boxes, followed by
finite aggregation over all totals.  No graph hypotheses are used here.
-/

namespace AxiomII.Midpoint

open Finset

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

/-- Radius of the step-two difference box for a prescribed total. -/
def radius (c : E → ℕ) (t : E → ℤ) (e : E) : ℕ :=
  Int.toNat (min (t e) (2 * (c e : ℤ) - t e))

/-- The possible totals of two points of a bounded box. -/
def totals (c : E → ℕ) : Finset (E → ℤ) :=
  Fintype.piFinset fun e => Finset.Icc 0 (2 * (c e : ℤ))

lemma radius_coe {c : E → ℕ} {t : E → ℤ} (ht : t ∈ totals c) (e : E) :
    (radius c t e : ℤ) = min (t e) (2 * (c e : ℤ) - t e) := by
  have he : 0 ≤ t e ∧ t e ≤ 2 * (c e : ℤ) := by
    simpa [totals] using (Fintype.mem_piFinset.mp ht e)
  unfold radius
  apply Int.toNat_of_nonneg
  apply le_min he.1
  omega

/-- A single coordinate of the difference-to-pair map. -/
lemma coordinate_backward (c t d : ℤ) (hc : 0 ≤ c)
    (ht : 0 ≤ t ∧ t ≤ 2*c)
    (hd : -min t (2*c-t) ≤ d ∧ d ≤ min t (2*c-t) ∧
      (d - min t (2*c-t)) % 2 = 0) :
    0 ≤ (t+d)/2 ∧ (t+d)/2 ≤ c ∧
    0 ≤ (t-d)/2 ∧ (t-d)/2 ≤ c ∧
    (t+d)/2 + (t-d)/2 = t ∧ (t+d)/2 - (t-d)/2 = d := by
  rcases le_total t (2*c-t) with h | h
  · rw [min_eq_left h] at hd
    omega
  · rw [min_eq_right h] at hd
    omega

/-- A single coordinate of the pair-to-difference map. -/
lemma coordinate_forward (c x y : ℤ) (hx : 0 ≤ x ∧ x ≤ c)
    (hy : 0 ≤ y ∧ y ≤ c) :
    -(min (x+y) (2*c-(x+y))) ≤ x-y ∧
    x-y ≤ min (x+y) (2*c-(x+y)) ∧
    ((x-y) - min (x+y) (2*c-(x+y))) % 2 = 0 := by
  rcases le_total (x+y) (2*c-(x+y)) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- Integer points in the positive box. -/
def bounded (c : E → ℕ) : Finset (E → ℤ) :=
  Fintype.piFinset fun e => Finset.Icc 0 (c e : ℤ)

@[simp] lemma mem_bounded (c : E → ℕ) (x : E → ℤ) :
    x ∈ bounded c ↔ ∀ e, 0 ≤ x e ∧ x e ≤ (c e : ℤ) := by
  simp [bounded, Fintype.mem_piFinset]

/-- A row of an integral matrix evaluated on a vector. -/
def row (B : V → E → ℤ) (v : V) (x : E → ℤ) : ℤ :=
  ∑ e, B v e * x e

/-- The distinguished statistic row. -/
def score (q : E → ℤ) (x : E → ℤ) : ℤ :=
  ∑ e, q e * x e

lemma row_add (B : V → E → ℤ) (v : V) (x y : E → ℤ) :
    row B v (fun e => x e + y e) = row B v x + row B v y := by
  simp [row, mul_add, Finset.sum_add_distrib]

lemma row_sub (B : V → E → ℤ) (v : V) (x y : E → ℤ) :
    row B v (fun e => x e - y e) = row B v x - row B v y := by
  simp [row, mul_sub, Finset.sum_sub_distrib]

lemma score_add (q : E → ℤ) (x y : E → ℤ) :
    score q (fun e => x e + y e) = score q x + score q y := by
  simp [score, mul_add, Finset.sum_add_distrib]

lemma score_sub (q : E → ℤ) (x y : E → ℤ) :
    score q (fun e => x e - y e) = score q x - score q y := by
  simp [score, mul_sub, Finset.sum_sub_distrib]

/-- Bounded assignments satisfying all equations and the specified statistic. -/
noncomputable def points (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) : Finset (E → ℤ) :=
  (bounded c).filter fun x => (∀ v, row B v x = b v) ∧ score q x = a

@[simp] lemma mem_points (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) (x : E → ℤ) :
    x ∈ points c B q b a ↔ (∀ e, 0 ≤ x e ∧ x e ≤ (c e : ℤ)) ∧
      (∀ v, row B v x = b v) ∧ score q x = a := by
  simp [points]

/-- Ordered pairs of feasible points with a prescribed coordinatewise total. -/
noncomputable def pairsAt (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a₁ a₂ : ℤ) (t : E → ℤ) : Finset ((E → ℤ) × (E → ℤ)) :=
  ((points c B q b a₁).product (points c B q b a₂)).filter
    fun p => ∀ e, p.1 e + p.2 e = t e

@[simp] lemma mem_pairsAt (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a₁ a₂ : ℤ) (t : E → ℤ) (p : (E → ℤ) × (E → ℤ)) :
    p ∈ pairsAt c B q b a₁ a₂ t ↔
      p.1 ∈ points c B q b a₁ ∧ p.2 ∈ points c B q b a₂ ∧
      (∀ e, p.1 e + p.2 e = t e) := by
  simp [pairsAt, and_assoc]

/-- The step-two parity box for possible differences. -/
def centeredBox (m : E → ℕ) (d : E → ℤ) : Prop :=
  ∀ e, -(m e : ℤ) ≤ d e ∧ d e ≤ (m e : ℤ) ∧ (d e - (m e : ℤ)) % 2 = 0

/-- Bounded signed flows of a given defect. This agrees with `Counting.flows`. -/
noncomputable def boxFlows (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (z : ℤ) : Finset (E → ℤ) := by
  classical
  exact (Fintype.piFinset fun e => Finset.Icc (-(m e : ℤ)) (m e : ℤ)).filter
    fun d => centeredBox m d ∧ (∀ v, row B v d = 0) ∧ score q d = z

@[simp] lemma mem_boxFlows (B : V → E → ℤ) (q : E → ℤ)
    (m : E → ℕ) (z : ℤ) (d : E → ℤ) :
    d ∈ boxFlows B q m z ↔ centeredBox m d ∧ (∀ v, row B v d = 0) ∧ score q d = z := by
  classical
  unfold boxFlows
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    apply Fintype.mem_piFinset.mpr
    intro e
    exact Finset.mem_Icc.mpr ⟨(h.1 e).1, (h.1 e).2.1⟩

/-- The first half of the pair recovered from total and difference. -/
def leftHalf (t d : E → ℤ) : E → ℤ := fun e => (t e + d e) / 2

/-- The second half of the pair recovered from total and difference. -/
def rightHalf (t d : E → ℤ) : E → ℤ := fun e => (t e - d e) / 2

lemma difference_centered (c : E → ℕ) (t x y : E → ℤ)
    (ht : t ∈ totals c)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ (c e : ℤ))
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ (c e : ℤ))
    (hs : ∀ e, x e + y e = t e) :
    centeredBox (radius c t) (fun e => x e - y e) := by
  intro e
  have hh := coordinate_forward (c e : ℤ) (x e) (y e) (hx e) (hy e)
  rw [radius_coe ht e, ← hs e]
  exact hh

lemma half_spec (c : E → ℕ) (t d : E → ℤ)
    (ht : t ∈ totals c) (hd : centeredBox (radius c t) d) :
    (∀ e, 0 ≤ leftHalf t d e ∧ leftHalf t d e ≤ (c e : ℤ)) ∧
    (∀ e, 0 ≤ rightHalf t d e ∧ rightHalf t d e ≤ (c e : ℤ)) ∧
    (∀ e, leftHalf t d e + rightHalf t d e = t e) ∧
    (∀ e, leftHalf t d e - rightHalf t d e = d e) := by
  have hh : ∀ e, 0 ≤ leftHalf t d e ∧ leftHalf t d e ≤ (c e : ℤ) ∧
    0 ≤ rightHalf t d e ∧ rightHalf t d e ≤ (c e : ℤ) ∧
    leftHalf t d e + rightHalf t d e = t e ∧
    leftHalf t d e - rightHalf t d e = d e := by
    intro e
    have he : 0 ≤ t e ∧ t e ≤ 2 * (c e : ℤ) := by
      simpa [totals] using (Fintype.mem_piFinset.mp ht e)
    have hd' := hd e
    rw [radius_coe ht e] at hd'
    simpa [leftHalf, rightHalf] using
      coordinate_backward (c e : ℤ) (t e) (d e) (by exact_mod_cast (Nat.zero_le (c e))) he hd'
  exact ⟨fun e => ⟨(hh e).1, (hh e).2.1⟩,
    fun e => ⟨(hh e).2.2.1, (hh e).2.2.2.1⟩,
    fun e => (hh e).2.2.2.2.1, fun e => (hh e).2.2.2.2.2⟩

/-- Fixed totals and differences give a bijection of the corresponding finite sets. -/
theorem card_pairsAt_eq_boxFlows (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a₁ a₂ : ℤ) (t : E → ℤ) (ht : t ∈ totals c)
    (htB : ∀ v, row B v t = 2 * b v) (htq : score q t = a₁ + a₂) :
    (pairsAt c B q b a₁ a₂ t).card =
      (boxFlows B q (radius c t) (a₁ - a₂)).card := by
  classical
  refine Finset.card_bij'
    (fun p _ e => p.1 e - p.2 e)
    (fun d _ => (leftHalf t d, rightHalf t d)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases (mem_pairsAt _ _ _ _ _ _ _ _).mp hp with ⟨hp₁, hp₂, hs⟩
    rcases (mem_points _ _ _ _ _ _).mp hp₁ with ⟨hx, hxB, hxq⟩
    rcases (mem_points _ _ _ _ _ _).mp hp₂ with ⟨hy, hyB, hyq⟩
    apply (mem_boxFlows _ _ _ _ _).mpr
    refine ⟨difference_centered c t p.1 p.2 ht hx hy hs, ?_, ?_⟩
    · intro v
      rw [row_sub, hxB v, hyB v, sub_self]
    · rw [score_sub, hxq, hyq]
  · intro d hd
    rcases (mem_boxFlows _ _ _ _ _).mp hd with ⟨hc, hdB, hdq⟩
    rcases half_spec c t d ht hc with ⟨hx, hy, hs, hdiff⟩
    have hs' : (fun e => leftHalf t d e + rightHalf t d e) = t := funext hs
    have hd' : (fun e => leftHalf t d e - rightHalf t d e) = d := funext hdiff
    have hxB : ∀ v, row B v (leftHalf t d) = b v := by
      intro v
      have hp := row_add B v (leftHalf t d) (rightHalf t d)
      have hm := row_sub B v (leftHalf t d) (rightHalf t d)
      rw [hs', htB v] at hp
      rw [hd', hdB v] at hm
      omega
    have hyB : ∀ v, row B v (rightHalf t d) = b v := by
      intro v
      have hp := row_add B v (leftHalf t d) (rightHalf t d)
      have hm := row_sub B v (leftHalf t d) (rightHalf t d)
      rw [hs', htB v] at hp
      rw [hd', hdB v] at hm
      omega
    have hxq : score q (leftHalf t d) = a₁ := by
      have hp := score_add q (leftHalf t d) (rightHalf t d)
      have hm := score_sub q (leftHalf t d) (rightHalf t d)
      rw [hs', htq] at hp
      rw [hd', hdq] at hm
      omega
    have hyq : score q (rightHalf t d) = a₂ := by
      have hp := score_add q (leftHalf t d) (rightHalf t d)
      have hm := score_sub q (leftHalf t d) (rightHalf t d)
      rw [hs', htq] at hp
      rw [hd', hdq] at hm
      omega
    apply (mem_pairsAt _ _ _ _ _ _ _ _).mpr
    exact ⟨(mem_points _ _ _ _ _ _).mpr ⟨hx, hxB, hxq⟩, (mem_points _ _ _ _ _ _).mpr ⟨hy, hyB, hyq⟩, hs⟩
  · intro p hp
    have hs := ((mem_pairsAt _ _ _ _ _ _ _ _).mp hp).2.2
    apply Prod.ext
    · funext e
      simp only [leftHalf]
      rw [← hs e]
      omega
    · funext e
      simp only [rightHalf]
      rw [← hs e]
      omega
  · intro d hd
    exact funext ((half_spec c t d ht ((mem_boxFlows _ _ _ _ _).mp hd).1).2.2.2)

/-- Compatibility with the signed-flow finset used by the midpoint induction. -/
theorem boxFlows_eq_counting (B : V → E → ℤ) (q : E → ℤ) (m : E → ℕ) (z : ℤ) :
    boxFlows B q m z = AxiomII.Counting.flows B q m z := by
  classical
  ext d
  rw [mem_boxFlows]
  unfold AxiomII.Counting.flows AxiomII.Counting.integerBox
  rw [Finset.mem_filter]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro e
      exact Finset.mem_Icc.mpr ⟨(h.1 e).1, (h.1 e).2.1⟩
    · exact h
  · intro h
    exact h.2

/-- The coordinatewise total of an ordered pair. -/
def pairTotal (p : (E → ℤ) × (E → ℤ)) : E → ℤ := fun e => p.1 e + p.2 e

/-- Totals compatible with the bounded box and with the fixed midpoint equations. -/
noncomputable def goodTotals (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) : Finset (E → ℤ) := by
  classical
  exact (totals c).filter fun t => (∀ v, row B v t = 2 * b v) ∧ score q t = 2 * a

lemma pairTotal_mem_goodTotals (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a a₁ a₂ : ℤ) (ha : a₁ + a₂ = 2*a)
    (p : (E → ℤ) × (E → ℤ))
    (hp : p ∈ (points c B q b a₁).product (points c B q b a₂)) :
    pairTotal p ∈ goodTotals c B q b a := by
  classical
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  rcases (mem_points _ _ _ _ _ _).mp hp₁ with ⟨hx, hxB, hxq⟩
  rcases (mem_points _ _ _ _ _ _).mp hp₂ with ⟨hy, hyB, hyq⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro e
    apply Finset.mem_Icc.mpr
    dsimp [pairTotal]
    have hxe := hx e
    have hye := hy e
    omega
  · intro v
    change row B v (fun e => p.1 e + p.2 e) = 2 * b v
    rw [row_add, hxB v, hyB v]
    ring
  · change score q (fun e => p.1 e + p.2 e) = 2 * a
    rw [score_add, hxq, hyq, ha]

/-- The product of two counts is the sum of the counts of fixed-total fibers. -/
theorem card_points_product_eq_sum (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a a₁ a₂ : ℤ) (ha : a₁ + a₂ = 2*a) :
    (points c B q b a₁).card * (points c B q b a₂).card =
      ∑ t ∈ goodTotals c B q b a, (pairsAt c B q b a₁ a₂ t).card := by
  classical
  have hh := Finset.card_eq_sum_card_fiberwise
    (f := pairTotal) (s := (points c B q b a₁).product (points c B q b a₂))
    (t := goodTotals c B q b a)
    (pairTotal_mem_goodTotals c B q b a a₁ a₂ ha)
  simpa [Finset.card_product, pairsAt, pairTotal, funext_iff] using hh

/-- Summing the fixed-total signed-box inequalities gives ordinary log-concavity. -/
theorem card_points_logconcave (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ)
    (hbox : ∀ m : E → ℕ,
      (AxiomII.Counting.flows B q m 4).card ≤ (AxiomII.Counting.flows B q m 0).card) :
    (points c B q b (a+2)).card * (points c B q b (a-2)).card ≤
      (points c B q b a).card * (points c B q b a).card := by
  classical
  rw [card_points_product_eq_sum c B q b a (a+2) (a-2) (by ring),
      card_points_product_eq_sum c B q b a a a (by ring)]
  apply Finset.sum_le_sum
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htbox, htB, htq⟩
  have hout := card_pairsAt_eq_boxFlows c B q b (a+2) (a-2) t htbox htB (by omega)
  have hmid := card_pairsAt_eq_boxFlows c B q b a a t htbox htB (by omega)
  rw [hout, hmid]
  simpa only [show a + 2 - (a - 2) = 4 by ring, sub_self, boxFlows_eq_counting] using
    hbox (radius c t)

/-- Fixed-total comparison at an arbitrary integral separation. -/
lemma pairsAt_le_of_flow (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a r : ℤ)
    (hbox : ∀ m : E → ℕ,
      (AxiomII.Counting.flows B q m (4*r)).card ≤
        (AxiomII.Counting.flows B q m 0).card)
    (t : E → ℤ) (ht : t ∈ goodTotals c B q b a) :
    (pairsAt c B q b (a+2*r) (a-2*r) t).card ≤
      (pairsAt c B q b a a t).card := by
  classical
  rcases Finset.mem_filter.mp ht with ⟨htbox, htB, htq⟩
  have hout := card_pairsAt_eq_boxFlows c B q b (a+2*r) (a-2*r) t htbox htB (by omega)
  have hmid := card_pairsAt_eq_boxFlows c B q b a a t htbox htB (by omega)
  rw [hout, hmid]
  simpa only [show a + 2*r - (a - 2*r) = 4*r by ring, sub_self,
    boxFlows_eq_counting] using hbox (radius c t)

/-- Log-concavity at any integral separation, before the diagonal improvement. -/
theorem card_points_symmetric (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a r : ℤ)
    (hbox : ∀ m : E → ℕ,
      (AxiomII.Counting.flows B q m (4*r)).card ≤
        (AxiomII.Counting.flows B q m 0).card) :
    (points c B q b (a+2*r)).card * (points c B q b (a-2*r)).card ≤
      (points c B q b a).card * (points c B q b a).card := by
  classical
  rw [card_points_product_eq_sum c B q b a (a+2*r) (a-2*r) (by ring),
      card_points_product_eq_sum c B q b a a a (by ring)]
  exact Finset.sum_le_sum (pairsAt_le_of_flow c B q b a r hbox)

/-- Central assignments whose doubled vector equals a given total. -/
noncomputable def diagonalsAt (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) (t : E → ℤ) : Finset (E → ℤ) := by
  classical
  exact (points c B q b a).filter fun x => ∀ e, x e + x e = t e

lemma card_diagonalsAt_le_one (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) (t : E → ℤ) :
    (diagonalsAt c B q b a t).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  funext e
  have hxe := hx' e
  have hye := hy' e
  omega

/-- Diagonal fibers partition the set of central assignments. -/
theorem card_points_eq_sum_diagonals (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a : ℤ) :
    (points c B q b a).card =
      ∑ t ∈ goodTotals c B q b a, (diagonalsAt c B q b a t).card := by
  classical
  let diagTotal : (E → ℤ) → (E → ℤ) := fun x e => x e + x e
  have hmap : ∀ x ∈ points c B q b a, diagTotal x ∈ goodTotals c B q b a := by
    intro x hx
    have hh := pairTotal_mem_goodTotals c B q b a a a (by ring) (x,x)
      (Finset.mem_product.mpr ⟨hx,hx⟩)
    exact hh
  have hh := Finset.card_eq_sum_card_fiberwise
    (f := diagTotal) (s := points c B q b a) (t := goodTotals c B q b a) hmap
  simpa [diagonalsAt, diagTotal, funext_iff] using hh

/--
If every doubled central assignment is absent from the outer fiber, the
coefficient comparison gains one distinct diagonal pair per central point.
-/
theorem card_points_symmetric_strong (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ)
    (b : V → ℤ) (a r : ℤ)
    (hbox : ∀ m : E → ℕ,
      (AxiomII.Counting.flows B q m (4*r)).card ≤
        (AxiomII.Counting.flows B q m 0).card)
    (hdiagonal : ∀ x ∈ points c B q b a,
      (pairsAt c B q b (a+2*r) (a-2*r) (fun e => x e + x e)).card = 0) :
    (points c B q b (a+2*r)).card * (points c B q b (a-2*r)).card +
        (points c B q b a).card ≤
      (points c B q b a).card * (points c B q b a).card := by
  classical
  have hlocal : ∀ t ∈ goodTotals c B q b a,
      (pairsAt c B q b (a+2*r) (a-2*r) t).card +
        (diagonalsAt c B q b a t).card ≤ (pairsAt c B q b a a t).card := by
    intro t ht
    have hweak := pairsAt_le_of_flow c B q b a r hbox t ht
    have hdiag := card_diagonalsAt_le_one c B q b a t
    by_cases hnonempty : (diagonalsAt c B q b a t).Nonempty
    · obtain ⟨x, hx⟩ := hnonempty
      obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
      have htt : (fun e => x e + x e) = t := funext hxt
      have hzero : (pairsAt c B q b (a+2*r) (a-2*r) t).card = 0 := by
        rw [← htt]
        exact hdiagonal x hxp
      have hpositive : 0 < (pairsAt c B q b a a t).card := by
        apply Finset.card_pos.mpr
        refine ⟨(x,x), ?_⟩
        exact (mem_pairsAt _ _ _ _ _ _ _ _).mpr ⟨hxp, hxp, hxt⟩
      omega
    · have hzero : (diagonalsAt c B q b a t).card = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.not_nonempty_iff_eq_empty.mp hnonempty
      omega
  calc
    (points c B q b (a+2*r)).card * (points c B q b (a-2*r)).card +
        (points c B q b a).card =
      (∑ t ∈ goodTotals c B q b a, (pairsAt c B q b (a+2*r) (a-2*r) t).card) +
        (∑ t ∈ goodTotals c B q b a, (diagonalsAt c B q b a t).card) := by
      rw [card_points_product_eq_sum c B q b a (a+2*r) (a-2*r) (by ring),
        card_points_eq_sum_diagonals]
    _ = ∑ t ∈ goodTotals c B q b a,
      ((pairsAt c B q b (a+2*r) (a-2*r) t).card +
        (diagonalsAt c B q b a t).card) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ t ∈ goodTotals c B q b a, (pairsAt c B q b a a t).card :=
      Finset.sum_le_sum hlocal
    _ = (points c B q b a).card * (points c B q b a).card :=
      (card_points_product_eq_sum c B q b a a a (by ring)).symm

/-- If the statistic only sees binary coordinates, a doubled central assignment
cannot be split into assignments with different statistic values. -/
lemma pairsAt_double_eq_zero_of_binary_stat
    (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ) (b : V → ℤ) (a r : ℤ)
    (hbinary : ∀ e, q e ≠ 0 → c e ≤ 1) (hr : r ≠ 0)
    (x : E → ℤ) (hx : x ∈ points c B q b a) :
    (pairsAt c B q b (a+2*r) (a-2*r) (fun e => x e + x e)).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases (mem_pairsAt _ _ _ _ _ _ _ _).mp hp with ⟨hp₁, hp₂, htotal⟩
  rcases (mem_points _ _ _ _ _ _).mp hx with ⟨hxb, hxB, hxq⟩
  rcases (mem_points _ _ _ _ _ _).mp hp₁ with ⟨hyb, hyB, hyq⟩
  rcases (mem_points _ _ _ _ _ _).mp hp₂ with ⟨hzb, hzB, hzq⟩
  have hscore : score q p.1 = score q x := by
    unfold score
    apply Finset.sum_congr rfl
    intro e he
    by_cases hq : q e = 0
    · simp [hq]
    · have hce : (c e : ℤ) ≤ 1 := by exact_mod_cast hbinary e hq
      have hxe := hxb e
      have hye := hyb e
      have hze := hzb e
      have hte := htotal e
      have heq : p.1 e = x e := by omega
      rw [heq]
  rw [hyq, hxq] at hscore
  have : r = 0 := by omega
  exact hr this

/-- Strong log-concavity follows from signed-flow comparison when the
statistic is supported on binary coordinates. -/
theorem card_points_symmetric_strong_binary_stat
    (c : E → ℕ) (B : V → E → ℤ) (q : E → ℤ) (b : V → ℤ) (a r : ℤ)
    (hbox : ∀ m : E → ℕ,
      (AxiomII.Counting.flows B q m (4*r)).card ≤
        (AxiomII.Counting.flows B q m 0).card)
    (hbinary : ∀ e, q e ≠ 0 → c e ≤ 1) (hr : r ≠ 0) :
    (points c B q b (a+2*r)).card * (points c B q b (a-2*r)).card +
        (points c B q b a).card ≤
      (points c B q b a).card * (points c B q b a).card := by
  apply card_points_symmetric_strong c B q b a r hbox
  intro x hx
  exact pairsAt_double_eq_zero_of_binary_stat c B q b a r hbinary hr x hx

end AxiomII.Midpoint
