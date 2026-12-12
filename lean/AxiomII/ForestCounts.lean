import AxiomII.ForestMatrix
import AxiomII.Midpoint
import AxiomII.Feasibility
import AxiomII.Polynomial

/-!
## Application to marked forests
The non-grade rows are fixed. The last row varies by two per matching pair.
-/

open scoped BigOperators
open Finset

namespace AxiomII
namespace ForestMatrix

abbrev LocalRow (N : ℕ) := Vertex N ⊕ Vertex N

def localRow {N : ℕ} (v : LocalRow N) : Row N :=
  v.elim role flow

def localMatrix {N par} (hp : IsParentMap N par) (v : LocalRow N) (e : Edge N par) : ℤ :=
  mat hp (localRow v) e

def stat {N par} (hp : IsParentMap N par) (e : Edge N par) : ℤ :=
  mat hp (grade N) e

def localTarget {N : ℕ} (v : LocalRow N) : ℤ := target 0 (localRow v)

def level (N k : ℕ) : ℤ := (N : ℤ) - 2 * (k : ℤ)

theorem mat_signed {N par} (hp : IsParentMap N par) : IsSignedIncidence (mat hp) := by
  exact ⟨left, right hp, ls, rs, left_ne_right hp, ls_sign, rs_sign, fun _ _ => rfl⟩

theorem point_spec {N par L k} (hp : IsParentMap N par) (x : Edge N par → ℤ) :
    x ∈ Midpoint.points (cap L) (localMatrix hp) (stat hp) localTarget (level N k) ↔
      Bounded L x ∧ eval hp x = target k := by
  rw [Midpoint.mem_points]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨h, hg⟩
    funext v
    rcases v with v | (v | v)
    · exact h (.inl v)
    · exact hg
    · exact h (.inr v)
  · intro h
    refine ⟨?_, congrFun h (grade N)⟩
    intro v
    rcases v with v | v
    · exact congrFun h (role v)
    · exact congrFun h (flow v)

/-- A flow in the homogeneous local rows has full incidence vector supported
at the statistic row. The latter's divisibility is exactly the needed premise. -/
theorem center_of_nonempty {N par} (hp : IsParentMap N par)
    (hcenter : SignedFeasibility (mat hp))
    (m : Edge N par → ℕ) (d : ℤ) (hd : (4 : ℤ) ∣ d)
    (hflow : (Counting.flows (localMatrix hp) (stat hp) m d).Nonempty) :
    (Counting.flows (localMatrix hp) (stat hp) m 0).Nonempty := by
  obtain ⟨x, hx⟩ := hflow
  rcases Counting.mem_flows.mp hx with ⟨hbox, hloc, hstat⟩
  have hxbox : ParityBox (fun e => (m e : ℤ)) x := fun e =>
    ⟨abs_le.mpr ⟨(hbox e).1,(hbox e).2.1⟩, Int.dvd_iff_emod_eq_zero.mpr (hbox e).2.2⟩
  have hxdiv (v : Row N) : (4 : ℤ) ∣ incidence (mat hp) x v := by
    rcases v with v | (v | v)
    · change (4 : ℤ) ∣ Midpoint.row (localMatrix hp) (.inl v) x
      rw [show Midpoint.row (localMatrix hp) (.inl v) x = 0 from hloc (.inl v)]
      exact dvd_zero _
    · change (4 : ℤ) ∣ Counting.defect (stat hp) x
      rwa [hstat]
    · change (4 : ℤ) ∣ Midpoint.row (localMatrix hp) (.inr v) x
      rw [show Midpoint.row (localMatrix hp) (.inr v) x = 0 from hloc (.inr v)]
      exact dvd_zero _
  obtain ⟨y, hybox, hy⟩ := hcenter _ x hxbox hxdiv
  refine ⟨y, Counting.mem_flows.mpr ⟨?_, ?_, hy (grade N)⟩⟩
  · intro e
    rcases abs_le.mp ((hybox e).1) with ⟨h₁,h₂⟩
    exact ⟨h₁,h₂,Int.emod_eq_zero_of_dvd ((hybox e).2)⟩
  · exact fun v => hy (localRow v)

theorem stat_binary {N par L} (hp : IsParentMap N par) (e : Edge N par)
    (he : stat hp e ≠ 0) : cap L e ≤ 1 := by
  rcases e with ⟨v,i⟩ | v
  · simp only [cap]
    split <;> omega
  · simp [stat, mat, left, right, ls, rs] at he

theorem count_eq_box {N par L k} (hp : IsParentMap N par)
    (hL : L ⊆ Icc 1 N)
    (equiv : ForestEncoding N par L k ≃
      {M : Finset (ℕ × ℕ) // IsAdmissibleMatching N par L M ∧ M.card = k}) :
    admissibleCount N par L k =
      (Midpoint.points (cap L) (localMatrix hp) (stat hp) localTarget (level N k)).card := by
  classical
  let e₁ : ↥((admissibleMatchings N par L).filter fun M => M.card = k) ≃
      {M : Finset (ℕ × ℕ) // IsAdmissibleMatching N par L M ∧ M.card = k} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  let e₂ : ↥(Midpoint.points (cap L) (localMatrix hp) (stat hp) localTarget (level N k)) ≃
      BoxSolution hp L k := Equiv.subtypeEquivRight (point_spec hp)
  unfold admissibleCount
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (e₁.trans (equiv.symm.trans ((solutionEquiv hp hL).trans e₂.symm)))

/-- The strengthened match-count bound given signed feasibility and the
forest matching equivalence. -/
theorem forest_counts_of {N par L} (hp : IsParentMap N par) (hL : L ⊆ Icc 1 N)
    (hcenter : SignedFeasibility (mat hp))
    (hequiv : ∀ k, ForestEncoding N par L k ≃
      {M : Finset (ℕ × ℕ) // IsAdmissibleMatching N par L M ∧ M.card = k})
    (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    admissibleCount N par L (k - j) * admissibleCount N par L (k + j) +
      admissibleCount N par L k ≤ admissibleCount N par L k ^ 2 := by
  have upper : level N k + 2 * (j : ℤ) = level N (k - j) := by
    simp only [level]
    omega
  have lower : level N k - 2 * (j : ℤ) = level N (k + j) := by
    simp [level]
    ring
  have hbox := Counting.flows_card_le_of_feasible (localMatrix hp) (stat hp) (4*(j : ℤ))
    (fun m => center_of_nonempty hp hcenter m _ (dvd_mul_right _ _))
  have hin := Midpoint.card_points_symmetric_strong_binary_stat
      (cap L) (localMatrix hp) (stat hp) localTarget (level N k) (j : ℤ) hbox
      (stat_binary hp) (by omega)
  simp only [upper, lower] at hin
  rw [count_eq_box hp hL (hequiv (k-j)), count_eq_box hp hL (hequiv (k+j)),
    count_eq_box hp hL (hequiv k), pow_two]
  exact hin

end ForestMatrix
end AxiomII
