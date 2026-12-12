import AxiomII.ForestCounts

/-! The marked-forest strengthening at each total vector of role and height exponents. -/

open Finset

namespace AxiomII
namespace ForestMatrix

theorem weighted_forest_stratum_of {N par L} (hp : IsParentMap N par)
    (hcenter : SignedFeasibility (mat hp)) (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k)
    (t : Edge N par → ℤ) :
    (Midpoint.pairsAt (cap L) (localMatrix hp) (stat hp) localTarget
      (level N (k - j)) (level N (k + j)) t).card +
    (Midpoint.diagonalsAt (cap L) (localMatrix hp) (stat hp) localTarget (level N k) t).card ≤
    (Midpoint.pairsAt (cap L) (localMatrix hp) (stat hp) localTarget
      (level N k) (level N k) t).card := by
  classical
  let B := localMatrix hp
  let q := stat hp
  let b := localTarget (N := N)
  let c := cap (N := N) (par := par) L
  let a := level N k
  let r := (j : ℤ)
  have ha₁ : level N (k-j) = a+2*r := by dsimp [level, a, r]; omega
  have ha₂ : level N (k+j) = a-2*r := by simp [level, a, r]; ring
  change (Midpoint.pairsAt c B q b (level N (k-j)) (level N (k+j)) t).card +
    (Midpoint.diagonalsAt c B q b a t).card ≤ (Midpoint.pairsAt c B q b a a t).card
  rw [ha₁, ha₂]
  have hbox := Counting.flows_card_le_of_feasible B q (4*r)
    (fun m => center_of_nonempty hp hcenter m _ (dvd_mul_right _ _))
  by_cases ht : t ∈ Midpoint.goodTotals c B q b a
  · have hweak := Midpoint.pairsAt_le_of_flow c B q b a r hbox t ht
    have hdiag := Midpoint.card_diagonalsAt_le_one c B q b a t
    by_cases hne : (Midpoint.diagonalsAt c B q b a t).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
      have hzero : (Midpoint.pairsAt c B q b (a+2*r) (a-2*r) t).card = 0 := by
        rw [← funext hxt]
        exact Midpoint.pairsAt_double_eq_zero_of_binary_stat c B q b a r
          (stat_binary hp) (by dsimp [r]; omega) x hxp
      have hone : 0 < (Midpoint.pairsAt c B q b a a t).card :=
        card_pos.mpr ⟨(x,x), (Midpoint.mem_pairsAt _ _ _ _ _ _ _ _).mpr ⟨hxp,hxp,hxt⟩⟩
      omega
    · have hzero := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      omega
  · have hzero : (Midpoint.pairsAt c B q b (a+2*r) (a-2*r) t).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₁,h₂,hs⟩ := (Midpoint.mem_pairsAt _ _ _ _ _ _ _ _).mp hp
      apply ht
      have h := Midpoint.pairTotal_mem_goodTotals c B q b a (a+2*r) (a-2*r)
        (by ring) p (Finset.mem_product.mpr ⟨h₁,h₂⟩)
      change (fun e => p.1 e + p.2 e) ∈ _ at h
      rwa [funext hs] at h
    have hdiag : (Midpoint.diagonalsAt c B q b a t).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
      apply ht
      have h := Midpoint.pairTotal_mem_goodTotals c B q b a a a (by ring) (x,x)
        (Finset.mem_product.mpr ⟨hxp,hxp⟩)
      change (fun e => x e + x e) ∈ _ at h
      rwa [funext hxt] at h
    rw [hzero, hdiag, zero_add]
    exact Nat.zero_le _

end ForestMatrix
end AxiomII
