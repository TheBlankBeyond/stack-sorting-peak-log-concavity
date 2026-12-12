import AxiomII.ForestMatrix
import AxiomII.ForestForward

open scoped BigOperators
open Finset

namespace AxiomII
namespace WeightedMatrix

abbrev Vertex := ForestMatrix.Vertex
abbrev Row := ForestMatrix.Row
abbrev Edge (N : ℕ) (par : ℕ → Option ℕ) := ForestMatrix.Edge N par ⊕ Vertex N

def left {N par} : Edge N par → Row N
  | .inl e => ForestMatrix.left e
  | .inr v => ForestMatrix.role v

def right {N par} (hp : IsParentMap N par) : Edge N par → Row N
  | .inl e => ForestMatrix.right hp e
  | .inr _ => ForestMatrix.grade N

def ls {N par} : Edge N par → ℤ
  | .inl e => ForestMatrix.ls e
  | .inr _ => 1

def rs {N par} : Edge N par → ℤ
  | .inl e => ForestMatrix.rs e
  | .inr _ => -1

theorem left_ne_right {N par} (hp : IsParentMap N par) (e : Edge N par) :
    left e ≠ right hp e := by
  cases e with
  | inl e => exact ForestMatrix.left_ne_right hp e
  | inr v => simp [left, right, ForestMatrix.role, ForestMatrix.grade]

theorem ls_sign {N par} (e : Edge N par) : ls e = 1 ∨ ls e = -1 := by
  cases e with
  | inl e => exact ForestMatrix.ls_sign e
  | inr v => simp [ls]

theorem rs_sign {N par} (e : Edge N par) : rs e = 1 ∨ rs e = -1 := by
  cases e with
  | inl e => exact ForestMatrix.rs_sign e
  | inr v => simp [rs]

def mat {N par} (hp : IsParentMap N par) (v : Row N) (e : Edge N par) : ℤ :=
  (if left e = v then ls e else 0) + (if right hp e = v then rs e else 0)

def eval {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) (v : Row N) : ℤ :=
  ∑ e, mat hp v e * x e

def cap {N par} (L : Finset ℕ) : Edge N par → ℕ
  | .inl e => ForestMatrix.cap L e
  | .inr v => ForestMatrix.cap (par := par) L (.inl (v, 2))

def target {N} (i : ℕ) : Row N → ℤ
  | .inl _ => 1
  | .inr (.some _) => 0
  | .inr .none => 2 * (i : ℤ) - (N : ℤ)

abbrev Bounded {N par} (L : Finset ℕ) (x : Edge N par → ℤ) :=
  ∀ e, 0 ≤ x e ∧ x e ≤ cap L e

abbrev BoxSolution {N par} (hp : IsParentMap N par) (L : Finset ℕ) (i : ℕ) :=
  {x : Edge N par → ℤ // Bounded L x ∧ eval hp x = target i}

/-- A legal matching encoding together with a choice of the positive-sign idle copy. -/
def WeightedForest (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ) (i : ℕ) :=
  Σ k : ℕ, {p : ForestEncoding N par L k × (Vertex N → ℕ) //
    (∀ v, p.2 v ≤ p.1.idleAt v) ∧
    (∑ v : Vertex N, (2 * (p.2 v : ℤ) - p.1.idleAt v)) = 2 * (i : ℤ) - (N : ℤ)}

theorem eval_role {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ)
    (v : Vertex N) :
    eval hp x (ForestMatrix.role v) = x (.inl (.inl (v, 0))) +
      x (.inl (.inl (v, 1))) + x (.inl (.inl (v, 2))) + x (.inr v) := by
  classical
  simp [eval, mat, left, right, ls, rs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_three, ite_mul, sum_const_zero,
    sum_add_distrib, Finset.sum_ite_eq', mem_attach, ForestMatrix.left,
    ForestMatrix.right, ForestMatrix.ls, ForestMatrix.rs, ForestMatrix.role,
    ForestMatrix.flow, ForestMatrix.grade]
  exact sum_eq_zero fun _ _ => rfl

theorem eval_grade {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) :
    eval hp x (ForestMatrix.grade N) =
      ∑ v : Vertex N, (x (.inl (.inl (v, 2))) - x (.inr v)) := by
  classical
  simp [eval, mat, left, right, ls, rs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_three, ite_mul, sum_const_zero,
    sum_add_distrib, Finset.sum_ite_eq', mem_attach, ForestMatrix.left,
    ForestMatrix.right, ForestMatrix.ls, ForestMatrix.rs, ForestMatrix.role,
    ForestMatrix.flow, ForestMatrix.grade, sum_sub_distrib]
  change (∑ v : Vertex N, x (.inl (.inl (v, 2)))) +
      (∑ _h : ForestMatrix.Height N par, (0 : ℤ)) +
      -(∑ v : Vertex N, x (.inr v)) =
      (∑ v : Vertex N, x (.inl (.inl (v, 2)))) -
      (∑ v : Vertex N, x (.inr v))
  rw [show (∑ _h : ForestMatrix.Height N par, (0 : ℤ)) = 0 from sum_eq_zero fun _ _ => rfl]
  ring

/-- Merge the two idle columns. -/
def merge {N par} (x : Edge N par → ℤ) : ForestMatrix.Edge N par → ℤ
  | .inl (v, i) => if i = 2 then x (.inl (.inl (v, i))) + x (.inr v)
                   else x (.inl (.inl (v, i)))
  | .inr h => x (.inl (.inr h))

theorem eval_decomp {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) (v : Row N) :
    eval hp x v = ForestMatrix.eval hp (fun e => x (.inl e)) v +
      ∑ u : Vertex N, ((if ForestMatrix.role u = v then 1 else 0) +
        (if ForestMatrix.grade N = v then -1 else 0)) * x (.inr u) := by
  classical
  unfold eval ForestMatrix.eval
  rw [Fintype.sum_sum_type]
  rfl

theorem eval_flow {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) (v : Vertex N) :
    eval hp x (ForestMatrix.flow v) = ForestMatrix.eval hp (merge x) (ForestMatrix.flow v) := by
  classical
  rw [eval_decomp, ForestMatrix.eval_flow, ForestMatrix.eval_flow]
  simp [ForestMatrix.role, ForestMatrix.flow, ForestMatrix.grade, merge]

theorem eval_role_merge {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) (v : Vertex N) :
    eval hp x (ForestMatrix.role v) = ForestMatrix.eval hp (merge x) (ForestMatrix.role v) := by
  rw [eval_role, ForestMatrix.eval_role]
  simp [merge]
  ring

/-- Split each idle indicator into its positive and negative copies. -/
def split {N par L k} (a : ForestEncoding N par L k) (s : Vertex N → ℕ) : Edge N par → ℤ
  | .inl (.inl (v, i)) => if i = 2 then s v else ForestMatrix.assign a (.inl (v, i))
  | .inl (.inr h) => ForestMatrix.assign a (.inr h)
  | .inr v => (a.idleAt v : ℤ) - (s v : ℤ)

theorem merge_split {N par L k} (a : ForestEncoding N par L k) (s : Vertex N → ℕ) :
    merge (split a s) = ForestMatrix.assign a := by
  funext e
  rcases e with ⟨v,i⟩ | h
  · fin_cases i <;> simp [merge, split, ForestMatrix.assign] <;> ring
  · rfl

theorem split_bounded {N par L k} (a : ForestEncoding N par L k) (s : Vertex N → ℕ)
    (hs : ∀ v, s v ≤ a.idleAt v) : Bounded L (split a s) := by
  intro e
  have ha := ForestMatrix.assign_bounded a
  rcases e with (⟨v,i⟩ | h) | v
  · fin_cases i
    · simpa [split, cap] using ha (.inl (v, 0))
    · simpa [split, cap] using ha (.inl (v, 1))
    · have hx := ha (.inl (v, 2))
      have hv : (s v : ℤ) ≤ (a.idleAt v : ℤ) := by exact_mod_cast hs v
      change 0 ≤ (a.idleAt v : ℤ) ∧ (a.idleAt v : ℤ) ≤ (ForestMatrix.cap (par := par) L (.inl (v, 2)) : ℤ) at hx
      change 0 ≤ (s v : ℤ) ∧ (s v : ℤ) ≤ (ForestMatrix.cap (par := par) L (.inl (v, 2)) : ℤ)
      omega
  · simpa [split, cap] using ha (.inr h)
  · have hx := ha (.inl (v, 2))
    have hv : (s v : ℤ) ≤ (a.idleAt v : ℤ) := by exact_mod_cast hs v
    change 0 ≤ (a.idleAt v : ℤ) ∧ (a.idleAt v : ℤ) ≤ (ForestMatrix.cap (par := par) L (.inl (v, 2)) : ℤ) at hx
    change 0 ≤ (a.idleAt v : ℤ) - (s v : ℤ) ∧ (a.idleAt v : ℤ) - (s v : ℤ) ≤ (ForestMatrix.cap (par := par) L (.inl (v, 2)) : ℤ)
    omega

theorem split_eval {N k i : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ} (hp : IsParentMap N par)
    (a : ForestEncoding N par L k) (s : Vertex N → ℕ)
    (hg : (∑ v : Vertex N, (2 * (s v : ℤ) - a.idleAt v)) = 2 * (i : ℤ) - (N : ℤ)) :
    eval hp (split a s) = target i := by
  funext r
  rcases r with v | (v | v)
  · rw [eval_role_merge, merge_split, ForestMatrix.assign_eval hp a]
    rfl
  · rw [eval_grade]
    change (∑ v : Vertex N, ((s v : ℤ) - ((a.idleAt v : ℤ) - (s v : ℤ)))) = 2 * (i : ℤ) - (N : ℤ)
    rw [← hg]
    apply sum_congr rfl
    intro v _
    ring
  · rw [eval_flow, merge_split, ForestMatrix.assign_eval hp a]
    rfl

def toSolution {N par L i} (hp : IsParentMap N par) : WeightedForest N par L i → BoxSolution hp L i
  | ⟨_, ⟨⟨a, s⟩, hs, hg⟩⟩ => ⟨split a s, split_bounded a s hs, split_eval hp a s hg⟩

/-- The weighted role equation forces the merged idle column to stay binary. -/
theorem merge_bounded {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    ForestMatrix.Bounded L (merge y.val) := by
  intro e
  have hb := y.property.1
  rcases e with ⟨v,j⟩ | h
  · fin_cases j
    · simpa [merge, cap] using hb (.inl (.inl (v, 0)))
    · simpa [merge, cap] using hb (.inl (.inl (v, 1)))
    · have hrole := congrFun y.property.2 (ForestMatrix.role v)
      rw [eval_role, target] at hrole
      have h0 := (hb (.inl (.inl (v, 0)))).1
      have h1 := (hb (.inl (.inl (v, 1)))).1
      have h2 := hb (.inl (.inl (v, 2)))
      have h3 := hb (.inr v)
      by_cases hL : v.val ∈ L
      · simp [cap, ForestMatrix.cap, hL] at h2 h3 ⊢
        simp only [merge]
        omega
      · simp [cap, ForestMatrix.cap, hL] at h2 h3 ⊢
        simp only [merge]
        omega
  · simpa [merge, cap] using hb (.inl (.inr h))

/-- In any solution, summing the forest-flow equations equates openings and closings. -/
theorem merge_open_eq_close {N par L i} (hp : IsParentMap N par)
    (y : BoxSolution hp L i) :
    (∑ v : Vertex N, merge y.val (.inl (v, 0))) =
      ∑ v : Vertex N, merge y.val (.inl (v, 1)) := by
  classical
  have hf : ∀ v : Vertex N, ForestMatrix.eval hp (merge y.val) (ForestMatrix.flow v) = 0 := by
    intro v
    rw [← eval_flow]
    have hh := congrFun y.property.2 (ForestMatrix.flow v)
    simpa [target] using hh
  have hs : (∑ v : Vertex N, ForestMatrix.eval hp (merge y.val) (ForestMatrix.flow v)) = 0 :=
    Finset.sum_eq_zero fun v _ => hf v
  simp only [ForestMatrix.eval_flow, sum_add_distrib, sum_sub_distrib] at hs
  have heq : (∑ v : Vertex N, ∑ h : ForestMatrix.Height N par,
        if ForestMatrix.parent hp h = v then merge y.val (.inr h) else 0) =
      ∑ v : Vertex N, ∑ h : ForestMatrix.Height N par,
        if h.val = v then merge y.val (.inr h) else 0 := by
    calc
      _ = ∑ h : ForestMatrix.Height N par, ∑ v : Vertex N,
          if ForestMatrix.parent hp h = v then merge y.val (.inr h) else 0 := Finset.sum_comm
      _ = ∑ h : ForestMatrix.Height N par, ∑ v : Vertex N,
          if h.val = v then merge y.val (.inr h) else 0 := by simp
      _ = _ := Finset.sum_comm
  rw [heq] at hs
  omega

/-- The pair count is recovered from the total number of open roles. -/
def pairCount {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) : ℕ :=
  (∑ v : Vertex N, merge y.val (.inl (v, 0))).toNat

theorem pairCount_coe {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    (pairCount hp y : ℤ) = ∑ v : Vertex N, merge y.val (.inl (v, 0)) := by
  unfold pairCount
  apply Int.toNat_of_nonneg
  apply Finset.sum_nonneg
  intro v _
  exact (merge_bounded hp y (.inl (v, 0))).1

theorem merge_grade {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    ForestMatrix.eval hp (merge y.val) (ForestMatrix.grade N) =
      (N : ℤ) - 2 * (pairCount hp y : ℤ) := by
  classical
  rw [ForestMatrix.eval_grade, pairCount_coe]
  have heq := merge_open_eq_close hp y
  have hr : ∀ v : Vertex N, merge y.val (.inl (v, 0)) +
      merge y.val (.inl (v, 1)) + merge y.val (.inl (v, 2)) = 1 := by
    intro v
    have h := congrFun y.property.2 (ForestMatrix.role v)
    rw [eval_role_merge, ForestMatrix.eval_role, target] at h
    exact h
  have hs : (∑ v : Vertex N, (merge y.val (.inl (v, 0)) +
      merge y.val (.inl (v, 1)) + merge y.val (.inl (v, 2)))) =
      ∑ _v : Vertex N, (1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro v _
    exact hr v
  simp only [sum_add_distrib] at hs
  have hc : (∑ _v : Vertex N, (1 : ℤ)) = (N : ℤ) := by
    simp [Vertex, Nat.card_Icc]
  rw [hc] at hs
  linarith only [hs, heq]

theorem merge_target {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    ForestMatrix.eval hp (merge y.val) = ForestMatrix.target (pairCount hp y) := by
  funext r
  rcases r with v | (v | v)
  · rw [← eval_role_merge]
    exact congrFun y.property.2 (ForestMatrix.role v)
  · exact merge_grade hp y
  · rw [← eval_flow]
    exact congrFun y.property.2 (ForestMatrix.flow v)

def mergedSolution {N par L i} (hp : IsParentMap N par) (y : BoxSolution hp L i) :
    ForestMatrix.BoxSolution hp L (pairCount hp y) :=
  ⟨merge y.val, merge_bounded hp y, merge_target hp y⟩

def chosen {N par L i} {hp : IsParentMap N par} (y : BoxSolution hp L i) (v : Vertex N) : ℕ :=
  (y.val (.inl (.inl (v, 2)))).toNat

theorem chosen_coe {N par L i} {hp : IsParentMap N par} (y : BoxSolution hp L i)
    (v : Vertex N) : (chosen y v : ℤ) = y.val (.inl (.inl (v, 2))) := by
  exact Int.toNat_of_nonneg (y.property.1 _).1

noncomputable def ofSolution {N par L i} (hp : IsParentMap N par) (hL : L ⊆ Icc 1 N)
    (y : BoxSolution hp L i) : WeightedForest N par L i := by
  let a := ForestMatrix.reconstruct hp hL (mergedSolution hp y)
  refine ⟨pairCount hp y, ⟨⟨a, chosen y⟩, ?_, ?_⟩⟩
  · intro v
    have hc := ForestMatrix.valRole_coe (merge_bounded hp y) 2 v
    change (a.idleAt v : ℤ) = merge y.val (.inl (v, 2)) at hc
    have hx := (y.property.1 (.inr v)).1
    have hs := chosen_coe y v
    simp only [merge, ↓reduceIte] at hc
    have : (chosen y v : ℤ) ≤ (a.idleAt v : ℤ) := by omega
    exact_mod_cast this
  · have hy := congrFun y.property.2 (ForestMatrix.grade N)
    rw [eval_grade, target] at hy
    calc
      (∑ v : Vertex N, (2 * (chosen y v : ℤ) - a.idleAt v)) =
          ∑ v : Vertex N, (y.val (.inl (.inl (v, 2))) - y.val (.inr v)) := by
        apply sum_congr rfl
        intro v _
        have hc := ForestMatrix.valRole_coe (merge_bounded hp y) 2 v
        change (a.idleAt v : ℤ) = merge y.val (.inl (v, 2)) at hc
        rw [chosen_coe y v, hc]
        simp only [merge, ↓reduceIte]
        ring
      _ = _ := hy

/-- Merging and then splitting recovers the weighted box solution. -/
theorem toSolution_ofSolution {N par L i} (hp : IsParentMap N par) (hL : L ⊆ Icc 1 N)
    (y : BoxSolution hp L i) : toSolution hp (ofSolution hp hL y) = y := by
  apply Subtype.ext
  funext e
  have hassign := congrArg Subtype.val ((ForestMatrix.solutionEquiv hp hL).right_inv (mergedSolution hp y))
  change ForestMatrix.assign (ForestMatrix.reconstruct hp hL (mergedSolution hp y)) = merge y.val at hassign
  change split (ForestMatrix.reconstruct hp hL (mergedSolution hp y)) (chosen y) e = y.val e
  rcases e with (⟨v,j⟩ | h) | v
  · fin_cases j
    · simpa [split, merge] using congrFun hassign (.inl (v, 0))
    · simpa [split, merge] using congrFun hassign (.inl (v, 1))
    · simpa [split] using chosen_coe y v
  · simpa [split, merge] using congrFun hassign (.inr h)
  · have h := congrFun hassign (.inl (v, 2))
    simp only [ForestMatrix.assign, Fin.reduceEq, ↓reduceIte, merge] at h
    simp only [split, chosen_coe]
    omega

/-- The sigma index of a weighted encoding is the number of paired openings. -/
theorem pairCount_toSolution {N par L i} (hp : IsParentMap N par)
    (p : WeightedForest N par L i) : pairCount hp (toSolution hp p) = p.1 := by
  rcases p with ⟨k, ⟨⟨a, s⟩, hs, hg⟩⟩
  have h := merge_grade hp (toSolution hp ⟨k, ⟨⟨a, s⟩, hs, hg⟩⟩)
  change ForestMatrix.eval hp (merge (split a s)) (ForestMatrix.grade N) = _ at h
  rw [merge_split, ForestMatrix.assign_eval hp a] at h
  change (N : ℤ) - 2 * (k : ℤ) =
    (N : ℤ) - 2 * (pairCount hp (toSolution hp ⟨k, ⟨⟨a, s⟩, hs, hg⟩⟩) : ℤ) at h
  change pairCount hp (toSolution hp ⟨k, ⟨⟨a, s⟩, hs, hg⟩⟩) = k
  have hh : (pairCount hp (toSolution hp ⟨k, ⟨⟨a, s⟩, hs, hg⟩⟩) : ℤ) = (k : ℤ) := by
    linarith only [h]
  exact_mod_cast hh

theorem toSolution_injective {N par L i} (hp : IsParentMap N par) (hL : L ⊆ Icc 1 N) :
    Function.Injective (toSolution (L := L) (i := i) hp) := by
  intro p q heq
  have hk : p.1 = q.1 := by
    have hh := congrArg (pairCount hp) heq
    rwa [pairCount_toSolution, pairCount_toSolution] at hh
  rcases p with ⟨k, ⟨⟨a,s⟩, ha, hga⟩⟩
  rcases q with ⟨l, ⟨⟨b,t⟩, hb, hgb⟩⟩
  simp only at hk
  subst l
  have hm := congrArg (fun y : BoxSolution hp L i => merge y.val) heq
  change merge (split a s) = merge (split b t) at hm
  rw [merge_split, merge_split] at hm
  have hab : a = b := (ForestMatrix.solutionEquiv hp hL).injective (Subtype.ext hm)
  have hst : s = t := by
    funext v
    have hh := congrArg (fun y : BoxSolution hp L i => y.val (.inl (.inl (v, 2)))) heq
    change (s v : ℤ) = (t v : ℤ) at hh
    exact_mod_cast hh
  subst b
  subst t
  rfl

/-- Exact split/merge equivalence for the weighted signed forest matrix. -/
noncomputable def solutionEquiv {N par L i} (hp : IsParentMap N par) (hL : L ⊆ Icc 1 N) :
    WeightedForest N par L i ≃ BoxSolution hp L i :=
  Equiv.ofBijective (toSolution hp) ⟨toSolution_injective hp hL,
    fun y => ⟨ofSolution hp hL y, toSolution_ofSolution hp hL y⟩⟩

end WeightedMatrix
end AxiomII
