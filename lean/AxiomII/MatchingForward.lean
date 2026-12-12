/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/StackSorting/Matchings/Basic.lean
  LogNarayana/Forest/OpenPairPolynomial/Basic.lean
  LogNarayana/StackSorting/AdoptableForest/Basic.lean
-/

import AxiomII.ForestForward
import LogNarayana.StackSorting.Matchings.Basic

open scoped BigOperators

namespace AxiomII

/-- Opening, closing and idle indicators of a partial matching. -/
noncomputable def matchingOpen (M : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if v ∈ M.leftEndpoints then 1 else 0
noncomputable def matchingClose (M : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if v ∈ M.image Prod.snd then 1 else 0
noncomputable def matchingIdle (N : ℕ) (M : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if v ∈ M.unmatchedVertices N then 1 else 0

/-- Arcs whose left endpoint is inside the subtree and right endpoint is outside it. -/
noncomputable def matchingHeight (N : ℕ) (par : ℕ → Option ℕ)
    (M : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if v ∈ Finset.Icc 1 N then
    (M.filter fun p => p.1 ∈ subtreeVertices N par v ∧ p.2 ∉ subtreeVertices N par v).card
  else 0

private lemma matching_endpoints_disjoint {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) : Disjoint M.leftEndpoints (M.image Prod.snd) := by
  classical
  simp only [Finset.leftEndpoints, Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
  rintro _ ⟨p, hp, rfl⟩ q hq hqp
  obtain rfl := hM.eq_of_mem_of_mem p hp q hq p.1 (.inl rfl) (.inr hqp.symm)
  exact (hM.fst_lt_snd p hp).ne hqp.symm

private lemma endpoint_subset {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) :
    M.leftEndpoints ∪ M.image Prod.snd ⊆ Finset.Icc 1 N := by
  simp only [Finset.leftEndpoints, Finset.union_subset_iff, Finset.image_subset_iff, Finset.mem_Icc]
  exact ⟨fun p hp => ⟨hM.one_le_fst p hp, (hM.fst_lt_snd p hp).le.trans (hM.snd_le p hp)⟩,
    fun p hp => ⟨(hM.one_le_fst p hp).trans (hM.fst_lt_snd p hp).le, hM.snd_le p hp⟩⟩

/-- Exactly one local role is assigned to each vertex. -/
theorem matching_oneHot {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) {v : ℕ} (hv : v ∈ Finset.Icc 1 N) :
    matchingOpen M v + matchingClose M v + matchingIdle N M v = 1 := by
  classical
  have hd := matching_endpoints_disjoint hM
  have hdis : ¬ (v ∈ M.leftEndpoints ∧ v ∈ M.image Prod.snd) := by
    intro h; exact Finset.disjoint_left.mp hd h.1 h.2
  by_cases ho : v ∈ M.leftEndpoints <;> by_cases hc : v ∈ M.image Prod.snd <;>
    simp [matchingOpen, matchingClose, matchingIdle, Finset.unmatchedVertices, hv, ho, hc] at *

/-- The total idle count is N minus twice the number of matching arcs, over integers. -/
theorem matching_idle_grade {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) :
    (∑ v ∈ Finset.Icc 1 N, (matchingIdle N M v : ℤ)) = (N : ℤ) - 2 * (M.card : ℤ) := by
  classical
  have hsub : M.unmatchedVertices N ⊆ Finset.Icc 1 N := Finset.sdiff_subset
  have hsum : (∑ v ∈ Finset.Icc 1 N, (matchingIdle N M v : ℤ)) =
      (M.unmatchedVertices N).card := by
    simp [matchingIdle, Finset.inter_eq_right.mpr hsub]
  rw [hsum]
  have hcard := hM.card_unmatchedVertices_add_two_mul_card
  omega

/-- Every subtree height is bounded by the number of vertices. -/
theorem matching_heightBound {N : ℕ} {par : ℕ → Option ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) (v : ℕ) : matchingHeight N par M v ≤ N := by
  classical
  have hc := hM.card_unmatchedVertices_add_two_mul_card
  unfold matchingHeight
  split_ifs
  · have hf := Finset.card_filter_le M (fun p => p.1 ∈ subtreeVertices N par v ∧ p.2 ∉ subtreeVertices N par v)
    omega
  · omega

private lemma ancestors_comparable {par : ℕ → Option ℕ} {a u v : ℕ}
    (hu : IsAncestorOrSelf par u a) (hv : IsAncestorOrSelf par v a) :
    IsAncestorOrSelf par u v ∨ IsAncestorOrSelf par v u := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  have key : ∀ {i j u v}, (fun o : Option ℕ => o.bind par)^[i] (some a) = some u →
      (fun o : Option ℕ => o.bind par)^[j] (some a) = some v → i ≤ j →
      IsAncestorOrSelf par v u := fun hi hj hij =>
    ⟨_ - _, by rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]⟩
  rcases le_total i j with hij | hij
  · exact Or.inr (key hi hj hij)
  · exact Or.inl (key hj hi hij)

private lemma ancestor_of_root_eq {par : ℕ → Option ℕ} {root u : ℕ}
    (hr : par root = none) (h : IsAncestorOrSelf par u root) : u = root := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => simpa using hj.symm
  | succ j =>
    rw [Function.iterate_succ_apply] at hj
    have hnone : ∀ n : ℕ, (fun o : Option ℕ => o.bind par)^[n] none = none :=
      fun n => Function.iterate_fixed rfl n
    simp [hr, hnone] at hj

/-- No matching arc can leave the component of a root. -/
theorem matching_rootZero {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M)
    {v : ℕ} (hv : v ∈ Finset.Icc 1 N) (hroot : par v = none) :
    matchingHeight N par M v = 0 := by
  classical
  simp only [matchingHeight, hv, if_true]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpM, ha, hb⟩ := Finset.mem_filter.mp hp
  have hv_anc := (Finset.mem_filter.mp ha).2
  have hb_anc := (hM.isStrictAncestor p hpM).1
  have hBM := hM.isNoncrossingPartialMatching
  have hbI : p.2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
    ⟨by have := hBM.one_le_fst p hpM; have := hBM.fst_lt_snd p hpM; omega, hBM.snd_le p hpM⟩
  rcases ancestors_comparable hv_anc hb_anc with h | h
  · exact hb (Finset.mem_filter.mpr ⟨hbI, h⟩)
  · have heq := ancestor_of_root_eq hroot h
    subst heq
    exact hb (Finset.mem_filter.mpr ⟨hbI, ⟨0, rfl⟩⟩)

private lemma sum_open_eq_card {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) (S : Finset ℕ) :
    (∑ v ∈ S, matchingOpen M v) = (M.filter fun p => p.1 ∈ S).card := by
  classical
  have hset : (M.filter fun p => p.1 ∈ S).image Prod.fst = M.leftEndpoints ∩ S := by
    ext v
    simp [Finset.leftEndpoints, and_assoc]
  have hinj : (M.filter fun p => p.1 ∈ S).card =
      ((M.filter fun p => p.1 ∈ S).image Prod.fst).card := by
    symm
    apply Finset.card_image_of_injOn
    intro p hp q hq h
    exact hM.eq_of_mem_of_mem p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      p.1 (.inl rfl) (.inl h)
  rw [hinj, hset]
  simp [matchingOpen, Finset.inter_comm]
  congr 1
  ext x
  simp [Finset.leftEndpoints]

private lemma sum_close_eq_card {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) (S : Finset ℕ) :
    (∑ v ∈ S, matchingClose M v) = (M.filter fun p => p.2 ∈ S).card := by
  classical
  have hset : (M.filter fun p => p.2 ∈ S).image Prod.snd = M.image Prod.snd ∩ S := by
    ext v
    simp [and_assoc]
  have hinj : (M.filter fun p => p.2 ∈ S).card =
      ((M.filter fun p => p.2 ∈ S).image Prod.snd).card := by
    symm
    apply Finset.card_image_of_injOn
    intro p hp q hq h
    exact hM.eq_of_mem_of_mem p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      p.2 (.inr rfl) (.inr h)
  rw [hinj, hset]
  simp [matchingClose, Finset.inter_comm]
  congr 1
  ext x
  simp

/-- Arcs ending in a subtree also begin in it, so the open/close surplus counts exits. -/
theorem matching_subtree_balance {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M)
    {v : ℕ} (hv : v ∈ Finset.Icc 1 N) :
    matchingHeight N par M v + ∑ u ∈ subtreeVertices N par v, matchingClose M u =
      ∑ u ∈ subtreeVertices N par v, matchingOpen M u := by
  classical
  let S := subtreeVertices N par v
  have hsub : (M.filter fun p => p.2 ∈ S) ⊆ (M.filter fun p => p.1 ∈ S) := by
    intro p hp
    obtain ⟨hpM, hpS⟩ := Finset.mem_filter.mp hp
    have hvp := (Finset.mem_filter.mp hpS).2
    have hb := (hM.isStrictAncestor p hpM).1
    apply Finset.mem_filter.mpr
    refine ⟨hpM, Finset.mem_filter.mpr ⟨?_, ancestor_trans hvp hb⟩⟩
    have hm := hM.isNoncrossingPartialMatching
    exact Finset.mem_Icc.mpr ⟨hm.one_le_fst p hpM, by have := hm.fst_lt_snd p hpM; have := hm.snd_le p hpM; omega⟩
  have hs : (M.filter fun p => p.1 ∈ S ∧ p.2 ∉ S) =
      (M.filter fun p => p.1 ∈ S) \ (M.filter fun p => p.2 ∈ S) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [sum_open_eq_card hM.isNoncrossingPartialMatching,
    sum_close_eq_card hM.isNoncrossingPartialMatching]
  simp only [matchingHeight, hv, if_true]
  change (M.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card +
    (M.filter fun p => p.2 ∈ S).card = (M.filter fun p => p.1 ∈ S).card
  rw [hs, Finset.card_sdiff_of_subset hsub]
  have hle := Finset.card_le_card hsub
  omega

/-- The canonical outgoing-arc heights satisfy all local balance equations. -/
theorem matching_local_balance {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hpar : IsParentMap N par) (hM : IsAdmissibleMatching N par L M) :
    ∀ v ∈ Finset.Icc 1 N, matchingHeight N par M v + matchingClose M v =
      matchingOpen M v + ∑ u ∈ children N par v, matchingHeight N par M u :=
  local_of_subtree_balance hpar _ _ _ (fun _ hv => matching_subtree_balance hM hv)

/-- The role/height encoding obtained from an admissible matching. -/
noncomputable def matchingEncoding {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} {k : ℕ} (hpar : IsParentMap N par)
    (hM : IsAdmissibleMatching N par L M) (hk : M.card = k) :
    ForestEncoding N par L k where
  openAt := matchingOpen M
  closeAt := matchingClose M
  idleAt := matchingIdle N M
  height := matchingHeight N par M
  oneHot := fun _ hv => matching_oneHot hM.isNoncrossingPartialMatching hv
  markedOpen := by
    intro v hv
    simp [matchingOpen, hM.subset_leftEndpoints hv]
  heightBound := fun v _ => matching_heightBound hM.isNoncrossingPartialMatching v
  balance := matching_local_balance hpar hM
  rootZero := fun _ hv hr => matching_rootZero hM hv hr
  grade := by
    rw [← hk]
    exact matching_idle_grade hM.isNoncrossingPartialMatching
  outsideZero := by
    intro v hv
    have hsub := endpoint_subset hM.isNoncrossingPartialMatching
    have ho : v ∉ M.leftEndpoints := fun h => hv (hsub (Finset.mem_union_left _ h))
    have hc : v ∉ M.image Prod.snd := fun h => hv (hsub (Finset.mem_union_right _ h))
    have hi : v ∉ M.unmatchedVertices N := fun h => hv (Finset.sdiff_subset h)
    simp [matchingOpen, matchingClose, matchingIdle, matchingHeight, ho, hc, hi, hv]

@[simp] theorem matchingEncoding_open_iff {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} {k : ℕ} (hpar : IsParentMap N par)
    (hM : IsAdmissibleMatching N par L M) (hk : M.card = k) (v : ℕ) :
    (matchingEncoding hpar hM hk).openAt v = 1 ↔ v ∈ M.leftEndpoints := by
  classical
  simp [matchingEncoding, matchingOpen]

@[simp] theorem matchingEncoding_close_iff {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} {k : ℕ} (hpar : IsParentMap N par)
    (hM : IsAdmissibleMatching N par L M) (hk : M.card = k) (v : ℕ) :
    (matchingEncoding hpar hM hk).closeAt v = 1 ↔ v ∈ M.image Prod.snd := by
  classical
  simp [matchingEncoding, matchingClose]

@[simp] theorem matchingEncoding_idle_iff {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} {k : ℕ} (hpar : IsParentMap N par)
    (hM : IsAdmissibleMatching N par L M) (hk : M.card = k) (v : ℕ) :
    (matchingEncoding hpar hM hk).idleAt v = 1 ↔ v ∈ M.unmatchedVertices N := by
  classical
  simp [matchingEncoding, matchingIdle]

end AxiomII
