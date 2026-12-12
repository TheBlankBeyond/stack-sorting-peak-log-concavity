import Mathlib
import AxiomII.Midpoint
import AxiomII.VectorCounting

/-!
Fixed-total midpoint transport for bounded integral assignments with several
simultaneously varying right-hand sides.
-/

namespace AxiomII.VectorMidpoint

open Finset
open AxiomII.Midpoint

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

/-- Bounded vectors satisfying all rows of an integral linear system. -/
noncomputable def vectorPoints (c : E → ℕ) (B : V → E → ℤ)
    (b : V → ℤ) : Finset (E → ℤ) := by
  classical
  exact (bounded c).filter fun x => ∀ v, row B v x = b v

@[simp] lemma mem_vectorPoints (c : E → ℕ) (B : V → E → ℤ)
    (b : V → ℤ) (x : E → ℤ) :
    x ∈ vectorPoints c B b ↔ (∀ e, 0 ≤ x e ∧ x e ≤ (c e : ℤ)) ∧
      (∀ v, row B v x = b v) := by
  classical
  simp [vectorPoints]

/-- Ordered feasible pairs at a prescribed coordinatewise total. -/
noncomputable def vectorPairsAt (c : E → ℕ) (B : V → E → ℤ)
    (b₁ b₂ : V → ℤ) (t : E → ℤ) : Finset ((E → ℤ) × (E → ℤ)) := by
  classical
  exact ((vectorPoints c B b₁).product (vectorPoints c B b₂)).filter
    fun p => ∀ e, p.1 e + p.2 e = t e

@[simp] lemma mem_vectorPairsAt (c : E → ℕ) (B : V → E → ℤ)
    (b₁ b₂ : V → ℤ) (t : E → ℤ) (p : (E → ℤ) × (E → ℤ)) :
    p ∈ vectorPairsAt c B b₁ b₂ t ↔
      p.1 ∈ vectorPoints c B b₁ ∧ p.2 ∈ vectorPoints c B b₂ ∧
      (∀ e, p.1 e + p.2 e = t e) := by
  classical
  simp [vectorPairsAt, and_assoc]

/-- Centered parity-box flows with a vector prescribed at all rows. -/
noncomputable def vectorBoxFlows (B : V → E → ℤ) (m : E → ℕ)
    (d : V → ℤ) : Finset (E → ℤ) := by
  classical
  exact (Fintype.piFinset fun e => Finset.Icc (-(m e : ℤ)) (m e : ℤ)).filter
    fun x => centeredBox m x ∧ ∀ v, row B v x = d v

@[simp] lemma mem_vectorBoxFlows (B : V → E → ℤ) (m : E → ℕ)
    (d : V → ℤ) (x : E → ℤ) :
    x ∈ vectorBoxFlows B m d ↔ centeredBox m x ∧ (∀ v, row B v x = d v) := by
  classical
  unfold vectorBoxFlows
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    apply Fintype.mem_piFinset.mpr
    intro e
    exact Finset.mem_Icc.mpr ⟨(h.1 e).1, (h.1 e).2.1⟩

/-- The fixed-total bijection for simultaneous row shifts. -/
theorem card_vectorPairsAt_eq_vectorBoxFlows (c : E → ℕ) (B : V → E → ℤ)
    (b₁ b₂ : V → ℤ) (t : E → ℤ) (ht : t ∈ totals c)
    (htB : ∀ v, row B v t = b₁ v + b₂ v) :
    (vectorPairsAt c B b₁ b₂ t).card =
      (vectorBoxFlows B (radius c t) (fun v => b₁ v - b₂ v)).card := by
  classical
  refine Finset.card_bij'
    (fun p _ e => p.1 e - p.2 e)
    (fun d _ => (leftHalf t d, rightHalf t d)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases (mem_vectorPairsAt _ _ _ _ _ _).mp hp with ⟨hp₁, hp₂, hs⟩
    rcases (mem_vectorPoints _ _ _ _).mp hp₁ with ⟨hx, hxB⟩
    rcases (mem_vectorPoints _ _ _ _).mp hp₂ with ⟨hy, hyB⟩
    apply (mem_vectorBoxFlows _ _ _ _).mpr
    refine ⟨difference_centered c t p.1 p.2 ht hx hy hs, ?_⟩
    intro v
    rw [row_sub, hxB v, hyB v]
  · intro d hd
    rcases (mem_vectorBoxFlows _ _ _ _).mp hd with ⟨hc, hdB⟩
    rcases half_spec c t d ht hc with ⟨hx, hy, hs, hdiff⟩
    have hs' : (fun e => leftHalf t d e + rightHalf t d e) = t := funext hs
    have hd' : (fun e => leftHalf t d e - rightHalf t d e) = d := funext hdiff
    have hxB : ∀ v, row B v (leftHalf t d) = b₁ v := by
      intro v
      have hp := row_add B v (leftHalf t d) (rightHalf t d)
      have hm := row_sub B v (leftHalf t d) (rightHalf t d)
      rw [hs', htB v] at hp
      rw [hd', hdB v] at hm
      omega
    have hyB : ∀ v, row B v (rightHalf t d) = b₂ v := by
      intro v
      have hp := row_add B v (leftHalf t d) (rightHalf t d)
      have hm := row_sub B v (leftHalf t d) (rightHalf t d)
      rw [hs', htB v] at hp
      rw [hd', hdB v] at hm
      omega
    apply (mem_vectorPairsAt _ _ _ _ _ _).mpr
    exact ⟨(mem_vectorPoints _ _ _ _).mpr ⟨hx, hxB⟩,
      (mem_vectorPoints _ _ _ _).mpr ⟨hy, hyB⟩, hs⟩
  · intro p hp
    have hs := ((mem_vectorPairsAt _ _ _ _ _ _).mp hp).2.2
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
    exact funext ((half_spec c t d ht ((mem_vectorBoxFlows _ _ _ _).mp hd).1).2.2.2)

/-- Totals compatible with the midpoint right-hand side. -/
noncomputable def vectorGoodTotals (c : E → ℕ) (B : V → E → ℤ)
    (b : V → ℤ) : Finset (E → ℤ) := by
  classical
  exact (totals c).filter fun t => ∀ v, row B v t = 2 * b v

lemma pairTotal_mem_vectorGoodTotals (c : E → ℕ) (B : V → E → ℤ)
    (b b₁ b₂ : V → ℤ) (hb : ∀ v, b₁ v + b₂ v = 2 * b v)
    (p : (E → ℤ) × (E → ℤ))
    (hp : p ∈ (vectorPoints c B b₁).product (vectorPoints c B b₂)) :
    pairTotal p ∈ vectorGoodTotals c B b := by
  classical
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  rcases (mem_vectorPoints _ _ _ _).mp hp₁ with ⟨hx, hxB⟩
  rcases (mem_vectorPoints _ _ _ _).mp hp₂ with ⟨hy, hyB⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro e
    apply Finset.mem_Icc.mpr
    dsimp [pairTotal]
    have hxe := hx e
    have hye := hy e
    omega
  · intro v
    change row B v (fun e => p.1 e + p.2 e) = 2 * b v
    rw [row_add, hxB v, hyB v, hb v]

/-- The ordered-pair product decomposes into fixed-total fibers. -/
theorem card_vectorPoints_product_eq_sum (c : E → ℕ) (B : V → E → ℤ)
    (b b₁ b₂ : V → ℤ) (hb : ∀ v, b₁ v + b₂ v = 2 * b v) :
    (vectorPoints c B b₁).card * (vectorPoints c B b₂).card =
      ∑ t ∈ vectorGoodTotals c B b, (vectorPairsAt c B b₁ b₂ t).card := by
  classical
  have hh := Finset.card_eq_sum_card_fiberwise
    (f := pairTotal) (s := (vectorPoints c B b₁).product (vectorPoints c B b₂))
    (t := vectorGoodTotals c B b)
    (pairTotal_mem_vectorGoodTotals c B b b₁ b₂ hb)
  simpa [Finset.card_product, vectorPairsAt, pairTotal, funext_iff] using hh

/-- The signed-flow inequality compares each coefficient separately. -/
theorem vectorPairsAt_le_of_box (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (hbox : ∀ m : E → ℕ,
      (vectorBoxFlows B m (fun v => 4*r v)).card ≤
        (vectorBoxFlows B m (fun _ => 0)).card)
    (t : E → ℤ) (ht : t ∈ vectorGoodTotals c B b) :
    (vectorPairsAt c B (fun v => b v + 2*r v) (fun v => b v - 2*r v) t).card ≤
      (vectorPairsAt c B b b t).card := by
  classical
  rcases Finset.mem_filter.mp ht with ⟨htbox, htB⟩
  have hout := card_vectorPairsAt_eq_vectorBoxFlows c B
    (fun v => b v + 2*r v) (fun v => b v - 2*r v) t htbox (by
      intro v
      have hh := htB v
      omega)
  have hmid := card_vectorPairsAt_eq_vectorBoxFlows c B b b t htbox (by
    intro v
    have hh := htB v
    omega)
  have hfout : (fun v => (b v + 2*r v) - (b v - 2*r v)) =
      (fun v => 4*r v) := by funext v; ring
  have hfmid : (fun v => b v - b v) = (fun _ => (0 : ℤ)) := by funext v; ring
  rw [hout, hmid, hfout, hfmid]
  exact hbox (radius c t)

/-- Summing over totals proves the vector-RHS point-count inequality. -/
theorem card_vectorPoints_symmetric (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (hbox : ∀ m : E → ℕ,
      (vectorBoxFlows B m (fun v => 4*r v)).card ≤
        (vectorBoxFlows B m (fun _ => 0)).card) :
    (vectorPoints c B (fun v => b v + 2*r v)).card *
        (vectorPoints c B (fun v => b v - 2*r v)).card ≤
      (vectorPoints c B b).card * (vectorPoints c B b).card := by
  classical
  rw [card_vectorPoints_product_eq_sum c B b (fun v => b v + 2*r v)
      (fun v => b v - 2*r v) (by intro v; ring),
    card_vectorPoints_product_eq_sum c B b b b (by intro v; ring)]
  exact Finset.sum_le_sum (vectorPairsAt_le_of_box c B b r hbox)

/-- Coefficientwise comparison at every total, including infeasible totals. -/
theorem vectorPairsAt_le_of_box_all (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (hbox : ∀ m : E → ℕ,
      (vectorBoxFlows B m (fun v => 4*r v)).card ≤
        (vectorBoxFlows B m (fun _ => 0)).card)
    (t : E → ℤ) :
    (vectorPairsAt c B (fun v => b v + 2*r v) (fun v => b v - 2*r v) t).card ≤
      (vectorPairsAt c B b b t).card := by
  classical
  by_cases ht : t ∈ vectorGoodTotals c B b
  · exact vectorPairsAt_le_of_box c B b r hbox t ht
  · have hempty : vectorPairsAt c B (fun v => b v + 2*r v)
        (fun v => b v - 2*r v) t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases (mem_vectorPairsAt _ _ _ _ _ _).mp hp with ⟨hp₁, hp₂, hs⟩
      have hh := pairTotal_mem_vectorGoodTotals c B b
        (fun v => b v + 2*r v) (fun v => b v - 2*r v)
        (by intro v; ring) p (Finset.mem_product.mpr ⟨hp₁,hp₂⟩)
      have heq : pairTotal p = t := funext hs
      rw [heq] at hh
      exact ht hh
    simp [hempty]

/-- Compatibility with the vector counting lemma. -/
theorem vectorBoxFlows_eq_counting (B : V → E → ℤ) (m : E → ℕ) (d : V → ℤ) :
    vectorBoxFlows B m d = AxiomII.Counting.vectorFlows B m d := by
  classical
  ext x
  rw [mem_vectorBoxFlows, AxiomII.Counting.mem_vectorFlows]
  rfl

/-- The full coefficientwise comparison, conditional only on vector central feasibility. -/
theorem vectorPairsAt_le_of_feasible (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (feasible : ∀ m : E → ℕ,
      (AxiomII.Counting.vectorFlows B m (fun v => 4*r v)).Nonempty →
        (AxiomII.Counting.vectorFlows B m 0).Nonempty)
    (t : E → ℤ) :
    (vectorPairsAt c B (fun v => b v + 2*r v) (fun v => b v - 2*r v) t).card ≤
      (vectorPairsAt c B b b t).card := by
  apply vectorPairsAt_le_of_box_all c B b r ?_ t
  intro m
  rw [vectorBoxFlows_eq_counting, vectorBoxFlows_eq_counting]
  exact AxiomII.Counting.vectorFlows_card_le_of_feasible B r feasible m

/-- The unweighted vector-RHS inequality, conditional only on central feasibility. -/
theorem card_vectorPoints_symmetric_of_feasible (c : E → ℕ) (B : V → E → ℤ)
    (b r : V → ℤ)
    (feasible : ∀ m : E → ℕ,
      (AxiomII.Counting.vectorFlows B m (fun v => 4*r v)).Nonempty →
        (AxiomII.Counting.vectorFlows B m 0).Nonempty) :
    (vectorPoints c B (fun v => b v + 2*r v)).card *
        (vectorPoints c B (fun v => b v - 2*r v)).card ≤
      (vectorPoints c B b).card * (vectorPoints c B b).card := by
  apply card_vectorPoints_symmetric c B b r
  intro m
  rw [vectorBoxFlows_eq_counting, vectorBoxFlows_eq_counting]
  exact AxiomII.Counting.vectorFlows_card_le_of_feasible B r feasible m

end AxiomII.VectorMidpoint
