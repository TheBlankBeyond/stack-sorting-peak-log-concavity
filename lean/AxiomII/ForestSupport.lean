import AxiomII.Polynomial

open Finset

namespace AxiomII

private theorem left_card_eq {N : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNoncrossingPartialMatching N M) : M.leftEndpoints.card = M.card := by
  classical
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  exact hM.eq_of_mem_of_mem p hp q hq p.1 (.inl rfl) (.inl heq)

/-- Each marked vertex must be the distinct left endpoint of a matching arc. -/
theorem marked_card_le_matching_card {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M) : L.card ≤ M.card := by
  have h := Finset.card_le_card hM.subset_leftEndpoints
  rwa [left_card_eq hM.isNoncrossingPartialMatching] at h

private theorem exists_unmarked_arc {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M) (h : L.card < M.card) :
    ∃ p ∈ M, p.1 ∉ L := by
  classical
  by_contra hn
  push Not at hn
  have hs : M.leftEndpoints ⊆ L := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact hn p hp
  have hc := Finset.card_le_card hs
  rw [left_card_eq hM.isNoncrossingPartialMatching] at hc
  omega

/-- Deleting an arc whose opening is not marked preserves admissibility. -/
theorem admissible_erase_unmarked {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M)
    {p : ℕ × ℕ} (hpL : p.1 ∉ L) : IsAdmissibleMatching N par L (M.erase p) := by
  classical
  have hsub : M.erase p ⊆ M := Finset.erase_subset _ _
  let h := hM.isNoncrossingPartialMatching
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha; exact h.one_le_fst a (hsub ha)
  · intro a ha; exact h.fst_lt_snd a (hsub ha)
  · intro a ha; exact h.snd_le a (hsub ha)
  · intro a ha b hb x hxa hxb
    exact h.eq_of_mem_of_mem a (hsub ha) b (hsub hb) x hxa hxb
  · intro a ha b hb; exact h.noncrossing a (hsub ha) b (hsub hb)
  · intro a ha; exact hM.isStrictAncestor a (hsub ha)
  · intro v hv
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (hM.subset_leftEndpoints hv)
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, heq⟩
    intro hqp
    subst q
    exact hpL (heq ▸ hv)

/-- Every size between the number of marks and the size of an admissible matching occurs. -/
theorem exists_admissible_card_between {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M) {k : ℕ}
    (hlo : L.card ≤ k) (hhi : k ≤ M.card) :
    ∃ M' ⊆ M, IsAdmissibleMatching N par L M' ∧ M'.card = k := by
  classical
  have H : ∀ n : ℕ, ∀ A : Finset (ℕ × ℕ), A.card = n →
      IsAdmissibleMatching N par L A → k ≤ n →
      ∃ A' ⊆ A, IsAdmissibleMatching N par L A' ∧ A'.card = k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA hgood hkn
      by_cases heq : k = n
      · exact ⟨A, Subset.rfl, hgood, hA.trans heq.symm⟩
      · have hlt : L.card < A.card := by omega
        obtain ⟨p, hp, hpL⟩ := exists_unmarked_arc hgood hlt
        have hcard : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hp
        have hnlt : (A.erase p).card < n := by omega
        have hkle : k ≤ (A.erase p).card := by omega
        obtain ⟨A', hsub, hA', hAc⟩ := ih (A.erase p).card hnlt (A.erase p) rfl
          (admissible_erase_unmarked hgood hpL) hkle
        exact ⟨A', hsub.trans (Finset.erase_subset _ _), hA', hAc⟩
  exact H M.card M rfl hM hhi

/-- The counting function is positive precisely when a matching of the requested size exists. -/
theorem admissibleCount_pos_iff {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} {k : ℕ} :
    0 < admissibleCount N par L k ↔
      ∃ M : Finset (ℕ × ℕ), IsAdmissibleMatching N par L M ∧ M.card = k := by
  classical
  unfold admissibleCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨hM, hk⟩ := Finset.mem_filter.mp hM
    exact ⟨M, mem_admissibleMatchings.mp hM, hk⟩
  · rintro ⟨M, hM, hk⟩
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_admissibleMatchings.mpr hM, hk⟩⟩

/-- Positive support is an interval down to the number of marks. -/
theorem admissibleCount_interval {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {j k : ℕ} (hk : 0 < admissibleCount N par L k) (hlow : L.card ≤ j) (hhigh : j ≤ k) :
    0 < admissibleCount N par L j := by
  obtain ⟨M, hM, hcard⟩ := admissibleCount_pos_iff.mp hk
  obtain ⟨M', _, hM', hcard'⟩ := exists_admissible_card_between hM hlow (hcard ▸ hhigh)
  exact admissibleCount_pos_iff.mpr ⟨M', hM', hcard'⟩

/-- No size below the number of marks occurs. -/
theorem admissibleCount_zero_below_marks {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (hk : k < L.card) : admissibleCount N par L k = 0 := by
  by_contra hn
  have hp : 0 < admissibleCount N par L k := Nat.pos_of_ne_zero hn
  obtain ⟨M, hM, hcard⟩ := admissibleCount_pos_iff.mp hp
  have hle := marked_card_le_matching_card hM
  omega

/-- Whenever support is nonempty, its least element is exactly the number of marks. -/
theorem admissibleCount_marks_pos_of_positive {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (hk : 0 < admissibleCount N par L k) :
    0 < admissibleCount N par L L.card := by
  obtain ⟨M, hM, hcard⟩ := admissibleCount_pos_iff.mp hk
  have hle := marked_card_le_matching_card hM
  apply admissibleCount_interval hk (le_refl _) 
  omega

end AxiomII
