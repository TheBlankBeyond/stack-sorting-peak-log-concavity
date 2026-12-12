/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/Forest/LaminarMatroid/Basic.lean
-/

import AxiomII.MatchingForward
import LogNarayana.Forest.LaminarMatroid.Basic

open Finset
open scoped BigOperators

namespace AxiomII

/-- A full-size forest-independent choice set encodes exactly one admissible matching
and a choice of one copy for each unmatched vertex. This is the closed-forest case
of the upstream stack-reconstruction bijection. -/
theorem existsUnique_admissibleChoice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {I : Finset (Bool × ℕ)} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N)
    (hI : I ∈ forestIndepFamily N par L) (hcard : I.card = N) :
    ∃! p : Finset (ℕ × ℕ) × Finset ℕ,
      IsAdmissibleMatching N par L p.1 ∧ p.2 ⊆ unmatchedVertices N p.1 ∧
      openChoiceSet N p.1 ∅ p.2 = I := by
  classical
  let B := Finset.bijOn_openChoiceSet_forestIndepFamily hpar hL
  obtain ⟨⟨M, O, S⟩, ⟨hMO, hS⟩, hEq⟩ := B.surjOn hI
  change IsOpenPair N par L M O at hMO
  change S ⊆ unmatchedVertices N M \ O at hS
  change openChoiceSet N M O S = I at hEq
  have hc := Finset.card_openChoiceSet_add_card hMO.isNoncrossingPartialMatching
    hMO.subset_unmatchedVertices hS
  rw [hEq, hcard] at hc
  have hO : O = ∅ := Finset.card_eq_zero.mp (by omega)
  subst O
  refine ⟨(M, S), ⟨isOpenPair_empty_iff_isAdmissibleMatching.mp hMO, by simpa using hS, hEq⟩,
    ?_⟩
  rintro ⟨M', S'⟩ ⟨hM', hS', hEq'⟩
  have hMO' : IsOpenPair N par L M' ∅ := isOpenPair_empty_iff_isAdmissibleMatching.mpr hM'
  have heq : (M', (∅ : Finset ℕ), S') = (M, (∅ : Finset ℕ), S) := by
    apply B.injOn
    · exact ⟨hMO', by simpa using hS'⟩
    · exact ⟨hMO, hS⟩
    · exact hEq'.trans hEq.symm
  exact congrArg (fun t : Finset (ℕ × ℕ) × Finset ℕ × Finset ℕ => (t.1, t.2.2)) heq

/-- Encode a closing vertex by both copies, an idle vertex by its `true` copy,
    and an opening vertex by neither copy. -/
noncomputable def roleChoice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) : Finset (Bool × ℕ) :=
  ((Finset.univ : Finset Bool) ×ˢ Icc 1 N).filter fun p =>
    if p.1 then c.closeAt p.2 = 1 ∨ c.idleAt p.2 = 1 else c.closeAt p.2 = 1

@[simp] theorem mem_roleChoice_true {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) (v : ℕ) :
    (true, v) ∈ roleChoice c ↔ v ∈ Icc 1 N ∧ (c.closeAt v = 1 ∨ c.idleAt v = 1) := by
  simp [roleChoice]

@[simp] theorem mem_roleChoice_false {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) (v : ℕ) :
    (false, v) ∈ roleChoice c ↔ v ∈ Icc 1 N ∧ c.closeAt v = 1 := by
  simp [roleChoice]

/-- The encoded set avoids the two copies of every marked vertex. -/
theorem roleChoice_subset_ground {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) (hL : L ⊆ Icc 1 N) :
    roleChoice c ⊆ forestGroundSet N L := by
  classical
  intro p hp
  obtain ⟨b, v⟩ := p
  have hv : v ∈ Icc 1 N := by
    cases b
    · exact ((mem_roleChoice_false c v).mp hp).1
    · exact ((mem_roleChoice_true c v).mp hp).1
  have hnot : v ∉ L := by
    intro hvL
    have hop := c.markedOpen v hvL
    have hot := c.oneHot v hv
    have hc0 : c.closeAt v = 0 := by omega
    have hi0 : c.idleAt v = 0 := by omega
    cases b
    · have := ((mem_roleChoice_false c v).mp hp).2
      omega
    · have := ((mem_roleChoice_true c v).mp hp).2
      omega
  simp [forestGroundSet, hv, hnot]

/-- Local copy count of a role vector. -/
theorem roleChoice_slice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {v : ℕ} (hv : v ∈ Icc 1 N) :
    (roleChoice c ∩ {(true, v), (false, v)}).card =
      c.closeAt v + c.closeAt v + c.idleAt v := by
  classical
  have h := c.oneHot v hv
  have hcases : (c.openAt v = 1 ∧ c.closeAt v = 0 ∧ c.idleAt v = 0) ∨
      (c.openAt v = 0 ∧ c.closeAt v = 1 ∧ c.idleAt v = 0) ∨
      (c.openAt v = 0 ∧ c.closeAt v = 0 ∧ c.idleAt v = 1) := by omega
  rcases hcases with ⟨ho, hc, hi⟩ | ⟨ho, hc, hi⟩ | ⟨ho, hc, hi⟩ <;>
    simp [roleChoice, hv, hc, hi]

/-- Counting copies by their second coordinate. -/
theorem sum_slice_card (I : Finset (Bool × ℕ)) (V : Finset ℕ) :
    (∑ v ∈ V, (I ∩ {(true, v), (false, v)}).card) =
      (I ∩ ((Finset.univ : Finset Bool) ×ˢ V)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := V) (by intro p; simp_all)]
  refine sum_congr rfl fun u hu => congrArg Finset.card ?_
  ext ⟨b, x⟩
  cases b <;> aesop

/-- The one-hot identities sum to the number of vertices. -/
theorem sum_oneHot {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {V : Finset ℕ} (hV : V ⊆ Icc 1 N) :
    (∑ v ∈ V, c.openAt v) + (∑ v ∈ V, c.closeAt v) +
      (∑ v ∈ V, c.idleAt v) = V.card := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    (∑ v ∈ V, (c.openAt v + c.closeAt v + c.idleAt v)) = (∑ v ∈ V, (1 : ℕ)) := by
      apply sum_congr rfl
      intro v hv
      exact c.oneHot v (hV hv)
    _ = V.card := by simp

/-- A copy count for an arbitrary vertex subset. -/
theorem roleChoice_count {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {V : Finset ℕ} (hV : V ⊆ Icc 1 N) :
    (roleChoice c ∩ ((Finset.univ : Finset Bool) ×ˢ V)).card =
      (∑ v ∈ V, c.closeAt v) + (∑ v ∈ V, c.closeAt v) +
        (∑ v ∈ V, c.idleAt v) := by
  calc
    _ = ∑ v ∈ V, (roleChoice c ∩ {(true, v), (false, v)}).card :=
      (sum_slice_card _ _).symm
    _ = (∑ v ∈ V, (c.closeAt v + c.closeAt v + c.idleAt v)) := by
      apply sum_congr rfl
      intro v hv
      exact roleChoice_slice c (hV hv)
    _ = _ := by rw [sum_add_distrib, sum_add_distrib]

/-- Subtree conservation makes the role choice set satisfy each laminar capacity. -/
theorem roleChoice_mem_indep_of_subtree_balance
    {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) (hL : L ⊆ Icc 1 N)
    (hsub : ∀ v ∈ Icc 1 N,
      (∑ w ∈ subtreeVertices N par v, c.openAt w) = c.height v +
        ∑ w ∈ subtreeVertices N par v, c.closeAt w) :
    roleChoice c ∈ forestIndepFamily N par L := by
  classical
  simp only [forestIndepFamily, mem_filter, mem_powerset]
  refine ⟨roleChoice_subset_ground c hL, ?_⟩
  intro v hv
  let V := subtreeVertices N par v
  have hV : V ⊆ Icc 1 N := filter_subset _ _
  have hc := roleChoice_count c hV
  have hs := sum_oneHot c hV
  have ht := hsub v hv
  have hbound : (roleChoice c ∩ ((Finset.univ : Finset Bool) ×ˢ V)).card ≤ V.card := by
    dsimp [V] at hc hs ⊢
    omega
  refine (card_le_card ?_).trans hbound
  intro p hp
  simp only [mem_inter, forestBlock, mem_product, mem_univ, true_and, mem_sdiff] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- Zero total balance gives full cardinality for the choice set. -/
theorem roleChoice_card_of_total_balance
    {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k)
    (htotal : (∑ v ∈ Icc 1 N, c.openAt v) = ∑ v ∈ Icc 1 N, c.closeAt v) :
    (roleChoice c).card = N := by
  classical
  have hcount := roleChoice_count c (V := Icc 1 N) (Subset.rfl)
  have hs := sum_oneHot c (V := Icc 1 N) (Subset.rfl)
  have heq : roleChoice c ∩ ((Finset.univ : Finset Bool) ×ˢ Icc 1 N) = roleChoice c := by
    ext ⟨b, v⟩
    cases b <;> simp [roleChoice]
  rw [heq] at hcount
  have hcardV : (Icc 1 N).card = N := by simp
  rw [hcardV] at hs
  omega

/-- No vertex of a partial matching is both a left and a right endpoint. -/
theorem disjoint_left_right {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) :
    Disjoint M.leftEndpoints (M.image Prod.snd) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvL hvR
  obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hvL
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hvR
  have hpq := hM.eq_of_mem_of_mem p hp q hq v (Or.inl hpv.symm) (Or.inr hqv.symm)
  subst q
  have hlt := hM.fst_lt_snd p hp
  omega

/-- The choice set determines all three roles of its matching. -/
theorem roles_of_choice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hM : IsNoncrossingPartialMatching N M) (hS : S ⊆ unmatchedVertices N M)
    (hEq : openChoiceSet N M ∅ S = roleChoice c) {v : ℕ} (hv : v ∈ Icc 1 N) :
    (v ∈ M.leftEndpoints ↔ c.openAt v = 1) ∧
      (v ∈ M.image Prod.snd ↔ c.closeAt v = 1) ∧
      (v ∈ unmatchedVertices N M ↔ c.idleAt v = 1) := by
  classical
  have ht : (v ∈ M.image Prod.snd ∨ v ∈ S) ↔
      (c.closeAt v = 1 ∨ c.idleAt v = 1) := by
    have ht := congrArg (fun T : Finset (Bool × ℕ) => (true, v) ∈ T) hEq
    simpa [Finset.openChoiceSet, hv] using ht
  have hf : (v ∈ M.image Prod.snd ∨ (v ∈ unmatchedVertices N M ∧ v ∉ S)) ↔
      c.closeAt v = 1 := by
    have hf := congrArg (fun T : Finset (Bool × ℕ) => (false, v) ∈ T) hEq
    simpa [Finset.openChoiceSet, hv] using hf
  have hs : v ∈ S → v ∈ unmatchedVertices N M := fun h => hS h
  have hu : v ∈ unmatchedVertices N M ↔
      v ∉ M.leftEndpoints ∧ v ∉ M.image Prod.snd := by
    simp [Finset.unmatchedVertices, hv]
  have hdisj : v ∈ M.leftEndpoints → v ∉ M.image Prod.snd := by
    intro hleft hright
    exact (Finset.disjoint_left.mp (disjoint_left_right hM)) hleft hright
  have hone := c.oneHot v hv
  have hcases : c.openAt v = 1 ∨ c.closeAt v = 1 ∨ c.idleAt v = 1 := by omega
  have hoc : ¬ (c.openAt v = 1 ∧ c.closeAt v = 1) := by omega
  have hoi : ¬ (c.openAt v = 1 ∧ c.idleAt v = 1) := by omega
  have hci : ¬ (c.closeAt v = 1 ∧ c.idleAt v = 1) := by omega
  have hr : v ∈ M.image Prod.snd ↔ c.closeAt v = 1 := by
    constructor
    · intro h
      exact hf.mp (Or.inl h)
    · intro hc
      rcases ht.mpr (Or.inl hc) with h | h
      · exact h
      rcases hf.mpr hc with h' | ⟨_, h'⟩
      · exact h'
      · exact False.elim (h' h)
  have hi : v ∈ unmatchedVertices N M ↔ c.idleAt v = 1 := by
    constructor
    · intro hU
      have hnr : v ∉ M.image Prod.snd := (hu.mp hU).2
      by_cases hSv : v ∈ S
      · rcases ht.mp (Or.inr hSv) with hc | hi
        · exact False.elim (hnr (hr.mpr hc))
        · exact hi
      · have hc := hf.mp (Or.inr ⟨hU, hSv⟩)
        exact False.elim (hnr (hr.mpr hc))
    · intro hi
      have hnr : v ∉ M.image Prod.snd := fun h => hci ⟨hr.mp h, hi⟩
      rcases ht.mpr (Or.inr hi) with h | h
      · exact False.elim (hnr h)
      · exact hs h
  refine ⟨?_, hr, hi⟩
  constructor
  · intro hl
    have hnr := hdisj hl
    have hnu : v ∉ unmatchedVertices N M := fun h => (hu.mp h).1 hl
    rcases hcases with ho | hc | hi'
    · exact ho
    · exact False.elim (hnr (hr.mpr hc))
    · exact False.elim (hnu (hi.mpr hi'))
  · intro ho
    have hnr : v ∉ M.image Prod.snd := fun h => hoc ⟨ho, hr.mp h⟩
    have hnu : v ∉ unmatchedVertices N M := fun h => hoi ⟨ho, hi.mp h⟩
    by_contra hnleft
    exact hnu (hu.mpr ⟨hnleft, hnr⟩)

/-- The second endpoints of an admissible partial matching lie in its vertex interval. -/
theorem right_mem_interval {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) {v : ℕ} (hv : v ∈ M.image Prod.snd) :
    v ∈ Icc 1 N := by
  obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hv
  have h1 := hM.one_le_fst p hp
  have h2 := hM.fst_lt_snd p hp
  have h3 := hM.snd_le p hp
  simp only [mem_Icc]
  omega

/-- Matching the closing and idle roles recovers the canonical choice set. -/
theorem choiceSet_eq_roleChoice_of_roles {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {k : ℕ} (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M)
    (hr : ∀ v ∈ Icc 1 N, v ∈ M.image Prod.snd ↔ c.closeAt v = 1)
    (hi : ∀ v ∈ Icc 1 N, v ∈ unmatchedVertices N M ↔ c.idleAt v = 1) :
    openChoiceSet N M ∅ (unmatchedVertices N M) = roleChoice c := by
  classical
  ext ⟨b, v⟩
  by_cases hv : v ∈ Icc 1 N
  · cases b <;> simp [Finset.openChoiceSet, hv, hr v hv, hi v hv]
  · have hnR : v ∉ M.image Prod.snd := fun h => hv (right_mem_interval hM h)
    have hnU : v ∉ unmatchedVertices N M := by simp [Finset.unmatchedVertices, hv]
    cases b <;> simp [Finset.openChoiceSet, hv, hnR, hnU]

/-- The `S` in a choice set produced from one-hot roles is exactly the unmatched set. -/
theorem choice_S_eq_unmatched {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hM : IsNoncrossingPartialMatching N M) (hS : S ⊆ unmatchedVertices N M)
    (hEq : openChoiceSet N M ∅ S = roleChoice c) : S = unmatchedVertices N M := by
  classical
  apply Finset.Subset.antisymm hS
  intro v hvU
  have hv : v ∈ Icc 1 N := (Finset.mem_sdiff.mp hvU).1
  have hroles := roles_of_choice c hM hS hEq hv
  have hi : c.idleAt v = 1 := hroles.2.2.mp hvU
  have hc : c.closeAt v ≠ 1 := by have h := c.oneHot v hv; omega
  have hnR : v ∉ M.image Prod.snd := fun h => hc (hroles.2.1.mp h)
  have ht := congrArg (fun T : Finset (Bool × ℕ) => (true, v) ∈ T) hEq
  have ht' : v ∈ M.image Prod.snd ∨ v ∈ S := by
    have hrhs : (true, v) ∈ roleChoice c := (mem_roleChoice_true c v).mpr ⟨hv, Or.inr hi⟩
    have hleft : (true, v) ∈ openChoiceSet N M ∅ S := by rw [hEq]; exact hrhs
    simpa [Finset.openChoiceSet] using hleft
  tauto

/-- A valid encoding gives a full-sized independent choice set. -/
theorem roleChoice_independent_full {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {k : ℕ} (c : ForestEncoding N par L k)
    (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    roleChoice c ∈ forestIndepFamily N par L ∧ (roleChoice c).card = N := by
  constructor
  · apply roleChoice_mem_indep_of_subtree_balance c hL
    intro v hv
    exact (c.subtree_balance hpar.1 hv).symm
  · exact roleChoice_card_of_total_balance c (c.total_balance hpar.1)

/-- The full-sized choice set of a valid encoding gives a unique admissible choice. -/
theorem encoding_existsUnique_choice {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {k : ℕ} (c : ForestEncoding N par L k)
    (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    ∃! p : Finset (ℕ × ℕ) × Finset ℕ,
      IsAdmissibleMatching N par L p.1 ∧ p.2 ⊆ unmatchedVertices N p.1 ∧
      openChoiceSet N p.1 ∅ p.2 = roleChoice c := by
  have h := roleChoice_independent_full c hpar hL
  exact existsUnique_admissibleChoice hpar hL h.1 h.2

/-- On a fixed parent map, the opening and closing roles determine the full encoding. -/
theorem ForestEncoding.eq_of_open_close {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {k : ℕ} (c d : ForestEncoding N par L k) (hpar : IsParentMap N par)
    (ho : c.openAt = d.openAt) (hc : c.closeAt = d.closeAt) : c = d := by
  have hi : c.idleAt = d.idleAt := by
    funext v
    by_cases hv : v ∈ Icc 1 N
    · have h1 := c.oneHot v hv
      have h2 := d.oneHot v hv
      have hop := congrFun ho v
      have hcl := congrFun hc v
      omega
    · rw [(c.outsideZero v hv).2.2.1, (d.outsideZero v hv).2.2.1]
  have hh := c.height_eq_of_roles d hpar ho hc
  cases c
  cases d
  simp_all

/-- The three endpoint classes agree with the three roles of an encoding. -/
def HasRoles {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) (M : Finset (ℕ × ℕ)) : Prop :=
  ∀ v ∈ Icc 1 N,
    (v ∈ M.leftEndpoints ↔ c.openAt v = 1) ∧
    (v ∈ M.image Prod.snd ↔ c.closeAt v = 1) ∧
    (v ∈ unmatchedVertices N M ↔ c.idleAt v = 1)

/-- The global grade fixes the number of arcs. -/
theorem matching_card_of_roles {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ}
    (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) (hroles : HasRoles c M) : M.card = k := by
  classical
  have hsub : unmatchedVertices N M ⊆ Icc 1 N := Finset.sdiff_subset
  have hsum : (∑ v ∈ Icc 1 N, (c.idleAt v : ℤ)) =
      ((unmatchedVertices N M).card : ℤ) := by
    calc
      (∑ v ∈ Icc 1 N, (c.idleAt v : ℤ)) =
          ∑ v ∈ Icc 1 N, if v ∈ unmatchedVertices N M then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro v hv
        have hrole := (hroles v hv).2.2
        by_cases hU : v ∈ unmatchedVertices N M
        · have hi := hrole.mp hU
          simp [hU, hi]
        · have hi : c.idleAt v = 0 := by
            have h := c.oneHot v hv
            have hn : c.idleAt v ≠ 1 := fun heq => hU (hrole.mpr heq)
            omega
          simp [hU, hi]
      _ = ((unmatchedVertices N M).card : ℤ) := by
        simp [Finset.inter_eq_right.mpr hsub]
  have hg := c.grade
  rw [hsum] at hg
  have hcard := hM.card_unmatchedVertices_add_two_mul_card
  omega

/-- Reverse construction and uniqueness: every legal role-height encoding has exactly one
admissible matching, and its cardinality and endpoint roles agree with the encoding. -/
theorem encoding_existsUnique_matching {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {k : ℕ} (c : ForestEncoding N par L k)
    (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    ∃! M : Finset (ℕ × ℕ), IsAdmissibleMatching N par L M ∧ M.card = k ∧ HasRoles c M := by
  classical
  obtain ⟨⟨M, S⟩, ⟨hM, hS, hEq⟩, huniq⟩ := encoding_existsUnique_choice c hpar hL
  change IsAdmissibleMatching N par L M at hM
  change S ⊆ unmatchedVertices N M at hS
  change openChoiceSet N M ∅ S = roleChoice c at hEq
  have hroles : HasRoles c M := fun v hv => roles_of_choice c hM.isNoncrossingPartialMatching hS hEq hv
  refine ⟨M, ⟨hM, matching_card_of_roles c hM.isNoncrossingPartialMatching hroles, hroles⟩, ?_⟩
  intro M' hM'
  obtain ⟨hM', _, hroles'⟩ := hM'
  have hEq' := choiceSet_eq_roleChoice_of_roles c hM'.isNoncrossingPartialMatching
    (fun v hv => (hroles' v hv).2.1) (fun v hv => (hroles' v hv).2.2)
  have hp : (M', unmatchedVertices N M') = (M, S) :=
    huniq (M', unmatchedVertices N M') ⟨hM', Subset.rfl, hEq'⟩
  exact congrArg Prod.fst hp

/-- Two encodings represented by the same matching coincide. -/
theorem ForestEncoding.eq_of_hasRoles {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c d : ForestEncoding N par L k) (hpar : IsParentMap N par)
    {M : Finset (ℕ × ℕ)} (hc : HasRoles c M) (hd : HasRoles d M) : c = d := by
  apply c.eq_of_open_close d hpar
  · funext v
    by_cases hv : v ∈ Icc 1 N
    · have hiff := ((hc v hv).1).symm.trans (hd v hv).1
      have h1 := c.oneHot v hv
      have h2 := d.oneHot v hv
      by_cases h : c.openAt v = 1
      · have := hiff.mp h
        omega
      · have hn : d.openAt v ≠ 1 := fun h' => h (hiff.mpr h')
        omega
    · rw [(c.outsideZero v hv).1, (d.outsideZero v hv).1]
  · funext v
    by_cases hv : v ∈ Icc 1 N
    · have hiff := ((hc v hv).2.1).symm.trans (hd v hv).2.1
      have h1 := c.oneHot v hv
      have h2 := d.oneHot v hv
      by_cases h : c.closeAt v = 1
      · have := hiff.mp h
        omega
      · have hn : d.closeAt v ≠ 1 := fun h' => h (hiff.mpr h')
        omega
    · rw [(c.outsideZero v hv).2.1, (d.outsideZero v hv).2.1]

/-- The matching decoded from a legal encoding. -/
noncomputable def matchingOfEncoding {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) (hpar : IsPostorderForest N par)
    (hL : L ⊆ Icc 1 N) : Finset (ℕ × ℕ) :=
  Classical.choose (ExistsUnique.exists (encoding_existsUnique_matching c hpar hL))

/-- The decoded matching has the prescribed cardinality and endpoint roles. -/
theorem matchingOfEncoding_spec {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) (hpar : IsPostorderForest N par)
    (hL : L ⊆ Icc 1 N) :
    IsAdmissibleMatching N par L (matchingOfEncoding c hpar hL) ∧
      (matchingOfEncoding c hpar hL).card = k ∧ HasRoles c (matchingOfEncoding c hpar hL) :=
  Classical.choose_spec (ExistsUnique.exists (encoding_existsUnique_matching c hpar hL))

/-- Canonical matching encoding reproduces its endpoint classes. -/
theorem matchingEncoding_hasRoles {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} {k : ℕ} (hpar : IsParentMap N par)
    (hM : IsAdmissibleMatching N par L M) (hk : M.card = k) :
    HasRoles (matchingEncoding hpar hM hk) M := by
  classical
  intro v hv
  simp [matchingEncoding, matchingOpen, matchingClose, matchingIdle]

/-- The role-and-height equations are exactly an encoding of admissible matchings. -/
noncomputable def forestEncodingEquiv {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    ForestEncoding N par L k ≃ {M : Finset (ℕ × ℕ) // IsAdmissibleMatching N par L M ∧ M.card = k} where
  toFun c := ⟨matchingOfEncoding c hpar hL,
    (matchingOfEncoding_spec c hpar hL).1, (matchingOfEncoding_spec c hpar hL).2.1⟩
  invFun M := matchingEncoding hpar.1 M.property.1 M.property.2
  left_inv c := by
    apply ForestEncoding.eq_of_hasRoles _ _ hpar.1
    · exact matchingEncoding_hasRoles hpar.1 (matchingOfEncoding_spec c hpar hL).1
        (matchingOfEncoding_spec c hpar hL).2.1
    · exact (matchingOfEncoding_spec c hpar hL).2.2
  right_inv M := by
    apply Subtype.ext
    apply (encoding_existsUnique_matching (matchingEncoding hpar.1 M.property.1 M.property.2)
      hpar hL).unique
    · exact matchingOfEncoding_spec _ hpar hL
    · exact ⟨M.property.1, M.property.2,
        matchingEncoding_hasRoles hpar.1 M.property.1 M.property.2⟩

end AxiomII
