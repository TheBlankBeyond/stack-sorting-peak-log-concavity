import AxiomII.Euler
import AxiomII.Feasibility

/-! Bridge between finite Euler trails and the signed transport construction. -/
namespace AxiomII.SignedTour

open scoped BigOperators
open Finset AxiomII.Euler

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- The vertex-labelled signed step corresponding to an oriented edge. -/
def step (a b : E → V) (s t : E → ℤ) (d : E × Bool) : SignedStep V where
  start := Euler.start a b d
  finish := Euler.stop a b d
  entrance := if d.2 then s d.1 else t d.1
  exit := if d.2 then t d.1 else s d.1

theorem trail_walk {a b : E → V} (s t : E → ℤ) {u v : V}
    {edges : Finset E} {l : List (E × Bool)}
    (h : Trail a b u v edges l) :
    DirectedWalk u v (l.map (step a b s t)) := by
  induction h with
  | nil v => exact .nil v
  | cons d fresh tail ih => exact .cons (step a b s t d) ih

/-- Edge sign selected by a list of traversals and parallel list of signs.
Trails have no repeated edges; the sum form makes the support explicit. -/
def assignment : List (E × Bool) → List ℤ → E → ℤ
  | (e, _) :: l, q :: qs, f => (if e = f then q else 0) + assignment l qs f
  | _, _, _ => 0

lemma assignment_not_mem {l : List (E × Bool)} {qs : List ℤ} {e : E}
    (h : e ∉ l.map Prod.fst) : assignment l qs e = 0 := by
  induction l generalizing qs with
  | nil => simp [assignment]
  | cons d l ih =>
      rcases d with ⟨f, b⟩
      cases qs with
      | nil => rfl
      | cons q qs =>
          simp only [List.map_cons, List.mem_cons, Prod.fst, not_or] at h
          simp [assignment, Ne.symm h.1, ih h.2]

/-- In a valid run, the signs list and the traversal list have equal length. -/
lemma run_length {steps : List (ℤ × ℤ)} {x y : ℤ} {qs : List ℤ}
    (h : SignedRun steps x y qs) : qs.length = steps.length := by
  induction h with
  | nil => rfl
  | cons hq ha hr ih => simp [ih]

/-- Every selected sign is a unit. -/
lemma run_signs {steps : List (ℤ × ℤ)} {x y : ℤ} {qs : List ℤ}
    (h : SignedRun steps x y qs) : ∀ q ∈ qs, q = 1 ∨ q = -1 := by
  induction h with
  | nil => simp
  | cons hq ha hr ih =>
      intro q hqmem
      simp only [List.mem_cons] at hqmem
      rcases hqmem with rfl | hqmem
      · exact hq
      · exact ih q hqmem

/-- A trail's selected signs have unit magnitude on its edges and vanish away
from them. -/
theorem assignment_unit {a b : E → V} {u v : V} {edges : Finset E}
    {l : List (E × Bool)} (trail : Trail a b u v edges l)
    (s t : E → ℤ) {x y : ℤ} {qs : List ℤ}
    (run : SignedRun ((l.map (step a b s t)).map SignedStep.signs) x y qs) :
    (∀ e ∈ edges, assignment l qs e = 1 ∨ assignment l qs e = -1) ∧
    (∀ e ∉ edges, assignment l qs e = 0) := by
  induction trail generalizing x y qs with
  | nil v => simp [assignment]
  | cons d fresh tail ih =>
      simp only [List.map_cons, SignedStep.signs] at run
      cases run with
      | cons hq ha hr =>
          obtain ⟨ihunit, ihzero⟩ := ih hr
          constructor
          · intro e he
            rcases Finset.mem_insert.mp he with heq | heTail
            · subst e
              have hz : assignment _ _ d.1 = 0 := ihzero _ fresh
              rcases d with ⟨ed, dir⟩
              simpa [assignment, hz] using hq
            · have hne : d.1 ≠ e := by
                intro heq
                exact fresh (heq ▸ heTail)
              rcases d with ⟨ed, dir⟩
              simpa [assignment, hne] using ihunit e heTail
          · intro e he
            have hd : d.1 ≠ e := by
              intro heq
              exact he (heq ▸ Finset.mem_insert_self _ _)
            have hz : assignment _ _ e = 0 := ihzero e (by
              intro hm
              exact he (Finset.mem_insert_of_mem hm))
            rcases d with ⟨ed, dir⟩
            simp [assignment, hd, hz]

/-- Signed incidence at a vertex. -/
def edgeCoefficient (a b : E → V) (s t : E → ℤ) (w : V) (e : E) : ℤ :=
  (if a e = w then s e else 0) + (if b e = w then t e else 0)

/-- The list transport parity sum equals the corresponding sum over the trail's
edge set; orientation does not affect the summand. -/
theorem trail_parity_sum {a b : E → V} {u v : V} {edges : Finset E}
    {l : List (E × Bool)} (trail : Trail a b u v edges l) (s t : E → ℤ) :
    (((l.map (step a b s t)).map SignedStep.signs).map
      (fun p => 1 + p.1 * p.2)).sum =
      ∑ e ∈ edges, (1 + s e * t e) := by
  induction trail with
  | nil v => simp
  | cons d fresh tail ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_insert fresh, ih]
      rcases d with ⟨e, dir⟩
      cases dir <;> simp [step, SignedStep.signs] <;> ring

/-- Summing the edge assignment obtained from a run agrees with the local
walk divergence. -/
theorem assignment_divergence {a b : E → V} {u v : V} {edges : Finset E}
    {l : List (E × Bool)} (trail : Trail a b u v edges l)
    (s t : E → ℤ) {x y : ℤ} {qs : List ℤ}
    (run : SignedRun ((l.map (step a b s t)).map SignedStep.signs) x y qs)
    (w : V) :
    (∑ e ∈ edges, edgeCoefficient a b s t w e * assignment l qs e) =
      walkDivergence (l.map (step a b s t)) qs w := by
  induction trail generalizing x y qs with
  | nil v => simp [walkDivergence]
  | @cons d v edges l fresh tail ih =>
      simp only [List.map_cons, SignedStep.signs] at run
      cases run with
      | @cons aa bb q xx yy steps qs hq ha hr =>
          have hzero : assignment l qs d.1 = 0 :=
            assignment_not_mem (by simpa [← tail.edge_mem] using fresh)
          have hhead : assignment (d :: l) (q :: qs) d.1 = q := by
            rcases d with ⟨e, dir⟩
            simp [assignment, hzero]
          have hrest : ∀ e ∈ edges, assignment (d :: l) (q :: qs) e = assignment l qs e := by
            intro e he
            have hne : d.1 ≠ e := by
              intro hh
              exact fresh (hh ▸ he)
            rcases d with ⟨ed, dir⟩
            simp [assignment, hne]
          rw [Finset.sum_insert fresh, hhead]
          have hsum : (∑ e ∈ edges, edgeCoefficient a b s t w e * assignment (d :: l) (q :: qs) e) =
              ∑ e ∈ edges, edgeCoefficient a b s t w e * assignment l qs e := by
            apply Finset.sum_congr rfl
            intro e he
            rw [hrest e he]
          rw [hsum, ih hr]
          rcases d with ⟨ed, dir⟩
          cases dir <;> simp [walkDivergence, step, edgeCoefficient, Euler.start, Euler.stop] <;> split_ifs <;> ring

/-- A mod-four unit witness on an edge set forces the number of equal-sign
edges to be even. The conclusion is the corresponding even parity sum. -/
theorem unit_witness_parity [Fintype V] {a b : E → V} (s t x : E → ℤ)
    (edges : Finset E)
    (hs : ∀ e ∈ edges, s e = 1 ∨ s e = -1)
    (ht : ∀ e ∈ edges, t e = 1 ∨ t e = -1)
    (hx : ∀ e ∈ edges, x e = 1 ∨ x e = -1)
    (hdiv : ∀ w, (4 : ℤ) ∣ ∑ e ∈ edges, edgeCoefficient a b s t w e * x e) :
    (4 : ℤ) ∣ ∑ e ∈ edges, (1 + s e * t e) := by
  classical
  have hsum : (4 : ℤ) ∣ ∑ w : V, ∑ e ∈ edges, edgeCoefficient a b s t w e * x e := by
    apply Finset.dvd_sum
    intro w hw
    exact hdiv w
  rw [Finset.sum_comm] at hsum
  have heq (e : E) : (∑ w : V, edgeCoefficient a b s t w e * x e) =
      (s e + t e) * x e := by
    simp [edgeCoefficient, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, eq_comm]
  simp_rw [heq] at hsum
  have hdiff : (4 : ℤ) ∣ ∑ e ∈ edges,
      ((s e + t e) * x e - (1 + s e * t e)) := by
    apply Finset.dvd_sum
    intro e he
    exact signed_unit_parity (s e) (t e) (x e) (hs e he) (ht e he) (hx e he)
  rw [Finset.sum_sub_distrib] at hdiff
  have h := dvd_sub hsum hdiff
  simpa only [sub_sub_cancel] using h

/-- A closed Euler trail with a mod-four signed unit witness has an exactly
balanced signed unit assignment. -/
theorem trail_central [Fintype V] {a b : E → V} {u : V} {edges : Finset E}
    {l : List (E × Bool)} (trail : Trail a b u u edges l)
    (s t x : E → ℤ)
    (hs : ∀ e ∈ edges, s e = 1 ∨ s e = -1)
    (ht : ∀ e ∈ edges, t e = 1 ∨ t e = -1)
    (hx : ∀ e ∈ edges, x e = 1 ∨ x e = -1)
    (hdiv : ∀ w, (4 : ℤ) ∣ ∑ e ∈ edges, edgeCoefficient a b s t w e * x e) :
    ∃ y : E → ℤ,
      (∀ e ∈ edges, y e = 1 ∨ y e = -1) ∧
      (∀ e ∉ edges, y e = 0) ∧
      (∀ w, ∑ e ∈ edges, edgeCoefficient a b s t w e * y e = 0) := by
  let steps := (l.map (step a b s t)).map SignedStep.signs
  have hsign : ∀ p ∈ steps, (p.1 = 1 ∨ p.1 = -1) ∧
                               (p.2 = 1 ∨ p.2 = -1) := by
    intro p hp
    simp only [steps, List.mem_map] at hp
    obtain ⟨z, ⟨d, hd, rfl⟩, rfl⟩ := hp
    have he : d.1 ∈ edges := (trail.edge_mem d.1).mpr (by
      simp only [List.mem_map]
      exact ⟨d, hd, rfl⟩)
    rcases d with ⟨e, dir⟩
    cases dir with
    | false => simpa [SignedStep.signs, step] using And.intro (ht e he) (hs e he)
    | true => simpa [SignedStep.signs, step] using And.intro (hs e he) (ht e he)
  have hdivsum : (4 : ℤ) ∣ (steps.map (fun p => 1 + p.1 * p.2)).sum := by
    dsimp [steps]
    rw [trail_parity_sum trail s t]
    exact unit_witness_parity s t x edges hs ht hx hdiv
  have hprod := transport_product_one steps hsign hdivsum
  obtain ⟨qs, hrun⟩ := signedRun_cycle steps hsign hprod
  refine ⟨assignment l qs, (assignment_unit trail s t hrun).1,
    (assignment_unit trail s t hrun).2, ?_⟩
  intro w
  have hz := signedRun_cycle_divergence (trail_walk s t trail) hrun w
  rwa [← assignment_divergence trail s t hrun w] at hz

/-- The two sides of an isolated edge partition separately inherit the
mod-four vertex equations. -/
theorem isolated_divisibility {a b : E → V} (s t x : E → ℤ)
    {edges part : Finset E} (hsub : part ⊆ edges)
    (hiso : ∀ e ∈ part, ∀ f ∈ edges \ part, ∀ w,
      Euler.hit a b w e → ¬ Euler.hit a b w f)
    (hdiv : ∀ w, (4 : ℤ) ∣ ∑ e ∈ edges, edgeCoefficient a b s t w e * x e) :
    (∀ w, (4 : ℤ) ∣ ∑ e ∈ part, edgeCoefficient a b s t w e * x e) ∧
    (∀ w, (4 : ℤ) ∣ ∑ e ∈ edges \ part, edgeCoefficient a b s t w e * x e) := by
  have hdecomp (w : V) :
      (∑ e ∈ edges, edgeCoefficient a b s t w e * x e) =
      (∑ e ∈ part, edgeCoefficient a b s t w e * x e) +
      (∑ e ∈ edges \ part, edgeCoefficient a b s t w e * x e) := by
    have hu : part ∪ (edges \ part) = edges := Finset.union_sdiff_of_subset hsub
    conv_lhs => rw [← hu, Finset.sum_union disjoint_sdiff_self_right]
  have hcases (w : V) :
      (4 : ℤ) ∣ (∑ e ∈ part, edgeCoefficient a b s t w e * x e) ∧
      (4 : ℤ) ∣ (∑ e ∈ edges \ part, edgeCoefficient a b s t w e * x e) := by
    by_cases hp : ∃ e ∈ part, Euler.hit a b w e
    · obtain ⟨e, he, ehit⟩ := hp
      have hzero : (∑ f ∈ edges \ part, edgeCoefficient a b s t w f * x f) = 0 := by
        apply Finset.sum_eq_zero
        intro f hf
        have hn := hiso e he f hf w ehit
        have ha : a f ≠ w := fun hh => hn (Or.inl hh)
        have hb : b f ≠ w := fun hh => hn (Or.inr hh)
        simp [edgeCoefficient, ha, hb]
      constructor
      · have hh := hdiv w
        rw [hdecomp, hzero, add_zero] at hh
        exact hh
      · rw [hzero]; exact dvd_zero _
    · have hzero : (∑ e ∈ part, edgeCoefficient a b s t w e * x e) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        have hn : ¬ Euler.hit a b w e := fun hh => hp ⟨e, he, hh⟩
        have ha : a e ≠ w := fun hh => hn (Or.inl hh)
        have hb : b e ≠ w := fun hh => hn (Or.inr hh)
        simp [edgeCoefficient, ha, hb]
      constructor
      · rw [hzero]; exact dvd_zero _
      · have hh := hdiv w
        rw [hdecomp, hzero, zero_add] at hh
        exact hh
  exact ⟨fun w => (hcases w).1, fun w => (hcases w).2⟩

/-- Unit signed feasibility on a finite even-degree edge set. -/
theorem units_central [Fintype V] {a b : E → V} (s t x : E → ℤ)
    (edges : Finset E) :
    (∀ e ∈ edges, s e = 1 ∨ s e = -1) →
    (∀ e ∈ edges, t e = 1 ∨ t e = -1) →
    (∀ e ∈ edges, x e = 1 ∨ x e = -1) →
    (∀ w, Euler.bdry a b edges w = 0) →
    (∀ w, (4 : ℤ) ∣ ∑ e ∈ edges, edgeCoefficient a b s t w e * x e) →
    ∃ y : E → ℤ,
      (∀ e ∈ edges, y e = 1 ∨ y e = -1) ∧
      (∀ e ∉ edges, y e = 0) ∧
      (∀ w, ∑ e ∈ edges, edgeCoefficient a b s t w e * y e = 0) := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    intro hs ht hx heven hdiv
    by_cases hn : edges.Nonempty
    · obtain ⟨part, hsub, u, l, trail, hpne, hiso⟩ := Euler.isolated_tour hn heven
      obtain ⟨hdivpart, hdivrem⟩ := isolated_divisibility s t x hsub hiso hdiv
      have hseven : ∀ w, Euler.bdry a b (edges \ part) w = 0 := by
        intro w
        have hd : Disjoint (edges \ part) part := disjoint_sdiff_self_left
        have hu : edges \ part ∪ part = edges := Finset.sdiff_union_of_subset hsub
        have hh := heven w
        rw [← hu, Euler.bdry, Finset.sum_union hd, ← Euler.bdry, ← Euler.bdry,
          trail.boundary, Euler.cancel, add_zero] at hh
        exact hh
      have hss : ∀ e ∈ part, s e = 1 ∨ s e = -1 := fun e he => hs e (hsub he)
      have htt : ∀ e ∈ part, t e = 1 ∨ t e = -1 := fun e he => ht e (hsub he)
      have hxx : ∀ e ∈ part, x e = 1 ∨ x e = -1 := fun e he => hx e (hsub he)
      obtain ⟨yp, hpunit, hpzero, hpc⟩ := trail_central trail s t x hss htt hxx hdivpart
      have hrsub : edges \ part ⊂ edges := Finset.sdiff_ssubset hsub hpne
      obtain ⟨yr, hrunit, hrzero, hrc⟩ := ih (edges \ part) hrsub
        (fun e he => hs e (Finset.sdiff_subset he))
        (fun e he => ht e (Finset.sdiff_subset he))
        (fun e he => hx e (Finset.sdiff_subset he)) hseven hdivrem
      refine ⟨fun e => yp e + yr e, ?_, ?_, ?_⟩
      · intro e he
        by_cases hem : e ∈ part
        · have hz : yr e = 0 := hrzero e (by simp [hem])
          simpa [hz] using hpunit e hem
        · have hm : e ∈ edges \ part := Finset.mem_sdiff.mpr ⟨he, hem⟩
          have hz : yp e = 0 := hpzero e hem
          simpa [hz] using hrunit e hm
      · intro e he
        have hp : e ∉ part := fun h => he (hsub h)
        have hr : e ∉ edges \ part := fun h => he (Finset.sdiff_subset h)
        simp [hpzero e hp, hrzero e hr]
      · intro w
        have hu : part ∪ (edges \ part) = edges := Finset.union_sdiff_of_subset hsub
        conv_lhs => rw [← hu, Finset.sum_union disjoint_sdiff_self_right]
        have h1 : (∑ e ∈ part, edgeCoefficient a b s t w e * (yp e + yr e)) =
            ∑ e ∈ part, edgeCoefficient a b s t w e * yp e := by
          apply Finset.sum_congr rfl
          intro e he
          have hz : yr e = 0 := hrzero e (by simp [he])
          rw [hz, add_zero]
        have h2 : (∑ e ∈ edges \ part, edgeCoefficient a b s t w e * (yp e + yr e)) =
            ∑ e ∈ edges \ part, edgeCoefficient a b s t w e * yr e := by
          apply Finset.sum_congr rfl
          intro e he
          have hz : yp e = 0 := hpzero e (Finset.mem_sdiff.mp he).2
          rw [hz, zero_add]
        rw [h1, h2, hpc, hrc, add_zero]
    · have he : edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst edges
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp

/-- It is enough to solve tight boxes, where the witness has magnitude equal
to the capacity in every coordinate. -/
theorem feasibility_of_tight {V E : Type*} [Fintype E] [DecidableEq V]
    (B : V → E → ℤ)
    (tight : ∀ x : E → ℤ, (∀ e, |x e| ≤ 2) →
      (∀ w, (4 : ℤ) ∣ incidence B x w) →
      ∃ y, ParityBox (fun e => |x e|) y ∧ ∀ w, incidence B y w = 0) :
    SignedFeasibility B := by
  apply signedFeasibility_of_small B
  intro m x hm hbox hdiv
  have hsmall : ∀ e, |x e| ≤ 2 := fun e => le_trans (hbox e).1 (hm e)
  obtain ⟨y, hy, hz⟩ := tight x hsmall hdiv
  refine ⟨y, ?_, hz⟩
  intro e
  constructor
  · exact le_trans (hy e).1 (hbox e).1
  · rcases (hy e).2 with ⟨j, hj⟩
    rcases (hbox e).2 with ⟨k, hk⟩
    change y e - |x e| = 2 * j at hj
    by_cases h : 0 ≤ x e
    · rw [abs_of_nonneg h] at hj
      exact ⟨j + k, by omega⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hj
      exact ⟨j + k - x e, by omega⟩

/-- A tight box of width at most two is represented by at most two unit
copies of each original edge. -/
def activeCopies [Fintype E] (x : E → ℤ) : Finset (E × Bool) :=
  Finset.univ.filter fun d => if d.2 then 1 ≤ |x d.1| else 2 ≤ |x d.1|

def copyWitness (x : E → ℤ) (d : E × Bool) : ℤ :=
  if x d.1 < 0 then -1 else 1

lemma copyWitness_unit (x : E → ℤ) (d : E × Bool) :
    copyWitness x d = 1 ∨ copyWitness x d = -1 := by
  unfold copyWitness
  split_ifs <;> simp

lemma mem_active_true [Fintype E] (x : E → ℤ) (e : E) :
    (e, true) ∈ activeCopies x ↔ 1 ≤ |x e| := by simp [activeCopies]

lemma mem_active_false [Fintype E] (x : E → ℤ) (e : E) :
    (e, false) ∈ activeCopies x ↔ 2 ≤ |x e| := by simp [activeCopies]

/-- Expanding a sum over the active copies into its two possible terms. -/
lemma sum_activeCopies [Fintype E] (x : E → ℤ) (f : E × Bool → ℤ) :
    (∑ d ∈ activeCopies x, f d) =
      ∑ e : E, ((if 1 ≤ |x e| then f (e, true) else 0) +
                 (if 2 ≤ |x e| then f (e, false) else 0)) := by
  simp [activeCopies, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

lemma copy_witness_reconstruct (z c : ℤ) (hz : |z| ≤ 2) :
    (if 1 ≤ |z| then c * (if z < 0 then -1 else 1) else 0) +
    (if 2 ≤ |z| then c * (if z < 0 then -1 else 1) else 0) = c * z := by
  have hl : -|z| ≤ z := neg_abs_le z
  have hu : z ≤ |z| := le_abs_self z
  have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> ring

/-- Unit signs can be added back into the tight parity box. -/
lemma aggregate_tight (z p q : ℤ) (hz : |z| ≤ 2)
    (hp : if 1 ≤ |z| then p = 1 ∨ p = -1 else p = 0)
    (hq : if 2 ≤ |z| then q = 1 ∨ q = -1 else q = 0) :
    |p + q| ≤ |z| ∧ (2 : ℤ) ∣ p + q - |z| := by
  have hnon : 0 ≤ |z| := abs_nonneg _
  by_cases h1 : 1 ≤ |z| <;> by_cases h2 : 2 ≤ |z| <;>
    simp only [h1, h2, if_true, if_false] at hp hq <;>
    rw [abs_le] <;> omega

lemma signed_cast_two (z : ℤ) (h : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
  rcases h with rfl | rfl
  · rfl
  · change (-1 : ZMod 2) = 1
    decide

/-- Mod-four signed unit divergence entails even degree at every vertex. -/
theorem unit_even_boundary {a b : E → V} (s t x : E → ℤ) (edges : Finset E)
    (hs : ∀ e ∈ edges, s e = 1 ∨ s e = -1)
    (ht : ∀ e ∈ edges, t e = 1 ∨ t e = -1)
    (hx : ∀ e ∈ edges, x e = 1 ∨ x e = -1)
    (hdiv : ∀ w, (4 : ℤ) ∣ ∑ e ∈ edges, edgeCoefficient a b s t w e * x e) :
    ∀ w, Euler.bdry a b edges w = 0 := by
  intro w
  have hcast : ((∑ e ∈ edges, edgeCoefficient a b s t w e * x e : ℤ) : ZMod 2) =
      Euler.bdry a b edges w := by
    simp only [Euler.bdry, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hss := signed_cast_two (s e) (hs e he)
    have htt := signed_cast_two (t e) (ht e he)
    have hxx := signed_cast_two (x e) (hx e he)
    simp only [edgeCoefficient, Int.cast_mul, Int.cast_add, Euler.mark]
    split_ifs <;> simp [hss, htt, hxx]
  rcases hdiv w with ⟨k, hk⟩
  have hz : ((∑ e ∈ edges, edgeCoefficient a b s t w e * x e : ℤ) : ZMod 2) = 0 := by
    rw [hk, Int.cast_mul]
    have hfour : (4 : ZMod 2) = 0 := by decide
    simp [hfour]
  rw [← hcast, hz]

lemma copy_sum_witness [Fintype E] (a b : E → V) (s t x : E → ℤ)
    (hsmall : ∀ e, |x e| ≤ 2) (w : V) :
    (∑ d ∈ activeCopies x,
      edgeCoefficient (fun d => a d.1) (fun d => b d.1)
        (fun d => s d.1) (fun d => t d.1) w d * copyWitness x d) =
      ∑ e : E, edgeCoefficient a b s t w e * x e := by
  rw [sum_activeCopies]
  apply Finset.sum_congr rfl
  intro e he
  have h := copy_witness_reconstruct (x e) (edgeCoefficient a b s t w e) (hsmall e)
  simpa [copyWitness, edgeCoefficient] using h

/-- Summing a supported copy assignment agrees with summing its two-copy
aggregation in the original coordinates. -/
lemma copy_sum_solution [Fintype E] (a b : E → V) (s t x : E → ℤ)
    (y : E × Bool → ℤ) (hyzero : ∀ d ∉ activeCopies x, y d = 0) (w : V) :
    (∑ d ∈ activeCopies x,
      edgeCoefficient (fun d => a d.1) (fun d => b d.1)
        (fun d => s d.1) (fun d => t d.1) w d * y d) =
      ∑ e : E, edgeCoefficient a b s t w e * (y (e, true) + y (e, false)) := by
  rw [sum_activeCopies]
  apply Finset.sum_congr rfl
  intro e he
  have htrue : (if 1 ≤ |x e| then y (e, true) else 0) = y (e, true) := by
    by_cases h : 1 ≤ |x e|
    · simp [h]
    · have hz := hyzero (e, true) (by simpa [mem_active_true] using h)
      simp [h, hz]
  have hfalse : (if 2 ≤ |x e| then y (e, false) else 0) = y (e, false) := by
    by_cases h : 2 ≤ |x e|
    · simp [h]
    · have hz := hyzero (e, false) (by simpa [mem_active_false] using h)
      simp [h, hz]
  change (if 1 ≤ |x e| then edgeCoefficient a b s t w e * y (e, true) else 0) +
    (if 2 ≤ |x e| then edgeCoefficient a b s t w e * y (e, false) else 0) =
      edgeCoefficient a b s t w e * (y (e, true) + y (e, false))
  calc
    _ = edgeCoefficient a b s t w e *
        ((if 1 ≤ |x e| then y (e, true) else 0) +
         (if 2 ≤ |x e| then y (e, false) else 0)) := by split_ifs <;> ring
    _ = _ := by rw [htrue, hfalse]

end AxiomII.SignedTour

namespace AxiomII

/-- Signed incidence feasibility: if a parity-box point has divergence divisible
by four, the same box contains a zero-divergence point. -/
theorem signedFeasibility_of_signed {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {B : V → E → ℤ} (hB : IsSignedIncidence B) : SignedFeasibility B := by
  classical
  rcases hB with ⟨a, b, s, t, hab, hs, ht, hB⟩
  apply SignedTour.feasibility_of_tight B
  intro x hsmall hdiv
  let ac := SignedTour.activeCopies x
  let aa : E × Bool → V := fun d => a d.1
  let bb : E × Bool → V := fun d => b d.1
  let ss : E × Bool → ℤ := fun d => s d.1
  let tt : E × Bool → ℤ := fun d => t d.1
  let xx : E × Bool → ℤ := SignedTour.copyWitness x
  have hss : ∀ d ∈ ac, ss d = 1 ∨ ss d = -1 := by
    intro d hd; exact hs d.1
  have htt : ∀ d ∈ ac, tt d = 1 ∨ tt d = -1 := by
    intro d hd; exact ht d.1
  have hxx : ∀ d ∈ ac, xx d = 1 ∨ xx d = -1 := by
    intro d hd; exact SignedTour.copyWitness_unit x d
  have hcopymod : ∀ w, (4 : ℤ) ∣ ∑ d ∈ ac,
      SignedTour.edgeCoefficient aa bb ss tt w d * xx d := by
    intro w
    dsimp [ac, aa, bb, ss, tt, xx]
    rw [SignedTour.copy_sum_witness a b s t x hsmall w]
    have hh := hdiv w
    simpa [incidence, hB, SignedTour.edgeCoefficient] using hh
  have heven : ∀ w, Euler.bdry aa bb ac w = 0 :=
    SignedTour.unit_even_boundary ss tt xx ac hss htt hxx hcopymod
  obtain ⟨yy, hyunit, hyzero, hydiv⟩ :=
    SignedTour.units_central ss tt xx ac hss htt hxx heven hcopymod
  let y : E → ℤ := fun e => yy (e, true) + yy (e, false)
  refine ⟨y, ?_, ?_⟩
  · intro e
    have hp : if 1 ≤ |x e| then yy (e, true) = 1 ∨ yy (e, true) = -1
        else yy (e, true) = 0 := by
      by_cases h : 1 ≤ |x e|
      · simp only [h, if_true]
        apply hyunit
        simpa [ac, SignedTour.mem_active_true] using h
      · simp only [h, if_false]
        apply hyzero
        simpa [ac, SignedTour.mem_active_true] using h
    have hq : if 2 ≤ |x e| then yy (e, false) = 1 ∨ yy (e, false) = -1
        else yy (e, false) = 0 := by
      by_cases h : 2 ≤ |x e|
      · simp only [h, if_true]
        apply hyunit
        simpa [ac, SignedTour.mem_active_false] using h
      · simp only [h, if_false]
        apply hyzero
        simpa [ac, SignedTour.mem_active_false] using h
    exact SignedTour.aggregate_tight (x e) (yy (e, true)) (yy (e, false))
      (hsmall e) hp hq
  · intro w
    have hh := hydiv w
    dsimp [ac, aa, bb, ss, tt] at hh
    rw [SignedTour.copy_sum_solution a b s t x yy hyzero w] at hh
    simpa [incidence, y, hB, SignedTour.edgeCoefficient] using hh

end AxiomII
