/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/StackSorting/AdoptableForest/Basic.lean
-/

import AxiomII.ForestEncoding

open scoped BigOperators

namespace AxiomII

lemma ancestor_trans {par : ℕ → Option ℕ} {u v w : ℕ}
    (hwv : IsAncestorOrSelf par w v) (hvu : IsAncestorOrSelf par v u) :
    IsAncestorOrSelf par w u := by
  obtain ⟨j, hj⟩ := hwv
  obtain ⟨i, hi⟩ := hvu
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

lemma ancestor_le {N : ℕ} {par : ℕ → Option ℕ} (hpar : IsParentMap N par)
    {u v : ℕ} (h : IsAncestorOrSelf par u v) : v ≤ u := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing u with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    cases hx : (fun o : Option ℕ => o.bind par)^[k] (some v) with
    | none => simp [hx] at hk
    | some x => exact (ih hx).trans (hpar x u (by simpa [hx] using hk)).2.1.le

/-- A strict descendant lies in exactly the subtree of its parent. -/
lemma parent_subtree_iff {N : ℕ} {par : ℕ → Option ℕ}
    (hpar : IsParentMap N par) {v u : ℕ} (hu : u ∈ Finset.Icc 1 N) :
    (∃ w ∈ subtreeVertices N par v, par u = some w) ↔
      u ∈ (subtreeVertices N par v).erase v := by
  classical
  constructor
  · rintro ⟨w, hw, hp⟩
    have hw' := (Finset.mem_filter.mp hw).2
    have ha : IsAncestorOrSelf par w u := ⟨1, by simpa using hp⟩
    have huV : u ∈ subtreeVertices N par v := Finset.mem_filter.mpr ⟨hu, ancestor_trans hw' ha⟩
    have hne : u ≠ v := by
      intro heq
      subst u
      have := (hpar v w hp).2.1
      have := ancestor_le hpar hw'
      omega
    exact Finset.mem_erase.mpr ⟨hne, huV⟩
  · intro huV
    have hne := (Finset.mem_erase.mp huV).1
    have ha := (Finset.mem_filter.mp (Finset.mem_erase.mp huV).2).2
    obtain ⟨k, hk⟩ := ha
    cases k with
    | zero => simp at hk; exact (hne hk).elim
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      cases hp : par u with
      | none =>
        have hnone : ∀ j : ℕ, (fun o : Option ℕ => o.bind par)^[j] none = none :=
          fun j => Function.iterate_fixed rfl j
        simp [hp, hnone] at hk
      | some w =>
        have hwanc : IsAncestorOrSelf par v w := ⟨k, by simpa [hp] using hk⟩
        have hwI : w ∈ Finset.Icc 1 N := by
          have h := hpar u w hp
          exact Finset.mem_Icc.mpr ⟨by omega, h.2.2⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hwI, hwanc⟩, rfl⟩

/-- Summing the child heights over a subtree counts every height once except at the root. -/
private lemma sum_children_subtree {N : ℕ} {par : ℕ → Option ℕ}
    (hpar : IsParentMap N par) (v : ℕ) (h : ℕ → ℕ) :
    (∑ w ∈ subtreeVertices N par v, ∑ u ∈ children N par w, h u) =
      ∑ u ∈ (subtreeVertices N par v).erase v, h u := by
  classical
  simp_rw [children, Finset.sum_filter]
  rw [Finset.sum_comm]
  have heq : ∀ u ∈ Finset.Icc 1 N,
      (∑ w ∈ subtreeVertices N par v, if par u = some w then h u else 0) =
        if u ∈ (subtreeVertices N par v).erase v then h u else 0 := by
    intro u hu
    cases hp : par u with
    | none => simp [hp, ← parent_subtree_iff hpar hu]
    | some w =>
      have hi : (u ∈ (subtreeVertices N par v).erase v) ↔
          w ∈ subtreeVertices N par v := by
        rw [← parent_subtree_iff hpar hu]
        simp [hp]
      simp [hp, Finset.sum_ite_eq, hi]
  rw [Finset.sum_congr rfl heq, ← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hu
    exact ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).1, hu⟩

/-- Telescoping the local equations over a subtree leaves its outgoing height. -/
theorem ForestEncoding.subtree_balance {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k v : ℕ} (E : ForestEncoding N par L k) (hpar : IsParentMap N par)
    (hv : v ∈ Finset.Icc 1 N) :
    E.height v + ∑ u ∈ subtreeVertices N par v, E.closeAt u =
      ∑ u ∈ subtreeVertices N par v, E.openAt u := by
  classical
  have hvV : v ∈ subtreeVertices N par v := Finset.mem_filter.mpr ⟨hv, ⟨0, rfl⟩⟩
  have heq : (∑ u ∈ subtreeVertices N par v, (E.height u + E.closeAt u)) =
      ∑ u ∈ subtreeVertices N par v, (E.openAt u + ∑ w ∈ children N par u, E.height w) := by
    apply Finset.sum_congr rfl
    intro u hu
    exact E.balance u (Finset.mem_filter.mp hu).1
  simp only [Finset.sum_add_distrib] at heq
  rw [sum_children_subtree hpar v E.height] at heq
  have hers := Finset.add_sum_erase (subtreeVertices N par v) E.height hvV
  omega

/-- The root-zero equations make the total number of openings equal the total closings. -/
theorem ForestEncoding.total_balance {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (E : ForestEncoding N par L k) (hpar : IsParentMap N par) :
    (∑ u ∈ Finset.Icc 1 N, E.openAt u) = ∑ u ∈ Finset.Icc 1 N, E.closeAt u := by
  classical
  have hsum : (∑ w ∈ Finset.Icc 1 N, ∑ u ∈ children N par w, E.height u) =
      ∑ u ∈ Finset.Icc 1 N, E.height u := by
    simp_rw [children, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    cases hp : par u with
    | none => simp [hp, E.rootZero u hu hp]
    | some w =>
      have hw : w ∈ Finset.Icc 1 N := by
        have h := hpar u w hp
        exact Finset.mem_Icc.mpr ⟨by omega, h.2.2⟩
      simp [hp, Finset.sum_ite_eq, hw]
  have heq : (∑ u ∈ Finset.Icc 1 N, (E.height u + E.closeAt u)) =
      ∑ u ∈ Finset.Icc 1 N, (E.openAt u + ∑ w ∈ children N par u, E.height w) := by
    apply Finset.sum_congr rfl
    intro u hu
    exact E.balance u hu
  simp only [Finset.sum_add_distrib] at heq
  rw [hsum] at heq
  omega

/-- On a fixed forest, opening and closing roles determine every height. -/
theorem ForestEncoding.height_eq_of_roles {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k k' : ℕ} (E : ForestEncoding N par L k) (F : ForestEncoding N par L k')
    (hpar : IsParentMap N par) (ho : E.openAt = F.openAt) (hc : E.closeAt = F.closeAt) :
    E.height = F.height := by
  classical
  funext v
  by_cases hv : v ∈ Finset.Icc 1 N
  · have hE := E.subtree_balance hpar hv
    have hF := F.subtree_balance hpar hv
    rw [ho, hc] at hE
    omega
  · rw [(E.outsideZero v hv).2.2.2, (F.outsideZero v hv).2.2.2]

/-- Conversely, subtree conservation implies the local balance equations. -/
theorem local_of_subtree_balance {N : ℕ} {par : ℕ → Option ℕ}
    (hpar : IsParentMap N par) (h op cl : ℕ → ℕ)
    (hsub : ∀ v ∈ Finset.Icc 1 N,
      h v + ∑ u ∈ subtreeVertices N par v, cl u =
        ∑ u ∈ subtreeVertices N par v, op u) :
    ∀ v ∈ Finset.Icc 1 N, h v + cl v = op v + ∑ u ∈ children N par v, h u := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv
    let S := subtreeVertices N par v
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, ⟨0, rfl⟩⟩
    have he : (∑ u ∈ S.erase v, (h u + cl u)) =
        ∑ u ∈ S.erase v, (op u + ∑ w ∈ children N par u, h w) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      have huI := (Finset.mem_filter.mp hu'.2).1
      have hle := ancestor_le hpar (Finset.mem_filter.mp hu'.2).2
      have hlt : u < v := by omega
      exact ih u hlt huI
    simp only [Finset.sum_add_distrib] at he
    have hs := Finset.add_sum_erase S (fun u => ∑ w ∈ children N par u, h w) hvS
    change (∑ w ∈ children N par v, h w) +
      (∑ u ∈ S.erase v, ∑ w ∈ children N par u, h w) =
      ∑ u ∈ S, ∑ w ∈ children N par u, h w at hs
    rw [sum_children_subtree hpar v h] at hs
    have ho := Finset.add_sum_erase S op hvS
    have hc := Finset.add_sum_erase S cl hvS
    have hb := hsub v hv
    change h v + (∑ u ∈ S, cl u) = ∑ u ∈ S, op u at hb
    dsimp [S] at *
    omega

end AxiomII
