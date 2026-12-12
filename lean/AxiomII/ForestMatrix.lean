import AxiomII.ForestEncoding

open scoped BigOperators
open Finset

namespace AxiomII
namespace ForestMatrix

abbrev Vertex (N : ℕ) := ↥(Icc 1 N)
abbrev Height (N : ℕ) (par : ℕ → Option ℕ) :=
  ↥((univ : Finset (Vertex N)).filter fun v => par v.val ≠ none)
abbrev Row (N : ℕ) := Vertex N ⊕ Option (Vertex N)
abbrev Edge (N : ℕ) (par : ℕ → Option ℕ) := (Vertex N × Fin 3) ⊕ Height N par

abbrev role {N} (v : Vertex N) : Row N := .inl v
abbrev flow {N} (v : Vertex N) : Row N := .inr (.some v)
abbrev grade (N : ℕ) : Row N := .inr .none

theorem child_parent_mem {N : ℕ} {par : ℕ → Option ℕ} (hp : IsParentMap N par)
    {v p : ℕ} (h : par v = some p) : p ∈ Icc 1 N := by
  have := hp v p h
  exact mem_Icc.mpr ⟨by omega, this.2.2⟩

def parent {N : ℕ} {par : ℕ → Option ℕ} (hp : IsParentMap N par)
    (v : Height N par) : Vertex N :=
  ⟨(par v.val.val).get (by
    have h := (mem_filter.mp v.property).2
    cases h' : par v.val.val with
    | none => exact False.elim (h h')
    | some p => rfl), by
    exact child_parent_mem hp (Option.some_get _).symm⟩

theorem parent_spec {N par} (hp : IsParentMap N par) (v : Height N par) :
    par v.val.val = some (parent hp v).val :=
  (Option.some_get _).symm

def left {N par} (e : Edge N par) : Row N :=
  match e with
  | .inl (v, _) => role v
  | .inr v => flow v.val

def right {N par} (hp : IsParentMap N par) (e : Edge N par) : Row N :=
  match e with
  | .inl (v, i) => if i = 2 then grade N else flow v
  | .inr v => flow (parent hp v)

def ls {N par} (e : Edge N par) : ℤ :=
  match e with
  | .inl _ => 1
  | .inr _ => -1

def rs {N par} (e : Edge N par) : ℤ :=
  match e with
  | .inl (_, i) => if i = 1 then -1 else 1
  | .inr _ => 1

theorem left_ne_right {N par} (hp : IsParentMap N par) (e : Edge N par) :
    left e ≠ right hp e := by
  rcases e with ⟨v, i⟩ | v
  · simp [left, right]; split <;> simp
  · have h := (hp _ _ (parent_spec hp v)).2.1
    intro h'
    have he : v.val = parent hp v := by simpa [left, right] using h'
    exact (ne_of_lt h) (congrArg Subtype.val he)

theorem ls_sign {N par} (e : Edge N par) : ls e = 1 ∨ ls e = -1 := by
  cases e <;> simp [ls]

theorem rs_sign {N par} (e : Edge N par) : rs e = 1 ∨ rs e = -1 := by
  rcases e with ⟨v, i⟩ | v
  · by_cases h : i = 1 <;> simp [rs, h]
  · simp [rs]

def mat {N par} (hp : IsParentMap N par) (v : Row N) (e : Edge N par) : ℤ :=
  (if left e = v then ls e else 0) + (if right hp e = v then rs e else 0)

def eval {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) (v : Row N) : ℤ :=
  ∑ e, mat hp v e * x e

def cap {N par} (L : Finset ℕ) (e : Edge N par) : ℕ :=
  match e with
  | .inl (v, i) => if i ≠ 0 ∧ v.val ∈ L then 0 else 1
  | .inr _ => N

def target {N} (k : ℕ) (v : Row N) : ℤ :=
  match v with
  | .inl _ => 1
  | .inr (.some _) => 0
  | .inr .none => (N : ℤ) - 2 * (k : ℤ)

abbrev Bounded {N par} (L : Finset ℕ) (x : Edge N par → ℤ) :=
  ∀ e, 0 ≤ x e ∧ x e ≤ cap L e

def assign {N par L k} (a : ForestEncoding N par L k) (e : Edge N par) : ℤ :=
  match e with
  | .inl (v, i) => if i = 0 then a.openAt v else if i = 1 then a.closeAt v else a.idleAt v
  | .inr v => a.height v.val

theorem assign_bounded {N par L k} (a : ForestEncoding N par L k) :
    Bounded L (assign a) := by
  rintro (⟨v, i⟩ | v)
  · fin_cases i <;> simp [assign, cap]
    all_goals have h := a.oneHot v v.property
    · omega
    · split
      · rename_i hL
        have hm := a.markedOpen v hL
        omega
      · omega
    · split
      · rename_i hL
        have hm := a.markedOpen v hL
        omega
      · omega
  · simpa [assign, cap] using a.heightBound v.val v.val.property

def valRole {N par} (x : Edge N par → ℤ) (i : Fin 3) (v : ℕ) : ℕ :=
  if h : v ∈ Icc 1 N then (x (.inl (⟨v, h⟩, i))).toNat else 0

def valHeight {N par} (x : Edge N par → ℤ) (v : ℕ) : ℕ :=
  if h : v ∈ Icc 1 N then
    if hp : par v ≠ none then
      (x (.inr ⟨⟨v, h⟩, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)).toNat else 0
  else 0

theorem valRole_coe {N par L} {x : Edge N par → ℤ} (hb : Bounded L x)
    (i : Fin 3) (v : Vertex N) :
    (valRole x i v : ℤ) = x (.inl (v, i)) := by
  simp [valRole, v.property, Int.toNat_of_nonneg (hb (.inl (v, i))).1]

theorem valHeight_coe {N par L} {x : Edge N par → ℤ} (hb : Bounded L x)
    (v : Height N par) :
    (valHeight x v.val : ℤ) = x (.inr v) := by
  have hh := (mem_filter.mp v.property).2
  simp only [valHeight, dite_eq_left v.val.property, dite_eq_left hh]
  exact Int.toNat_of_nonneg (hb (.inr v)).1

theorem eval_role {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ)
    (v : Vertex N) :
    eval hp x (role v) = x (.inl (v, 0)) + x (.inl (v, 1)) + x (.inl (v, 2)) := by
  classical
  simp [eval, mat, left, right, ls, rs, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, ite_mul, sum_const_zero, sum_add_distrib, Finset.sum_ite_eq',
    mem_attach]
  change (∑ _h : Height N par, (0 : ℤ)) = 0
  exact sum_eq_zero fun _ _ => rfl

theorem eval_grade {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ) :
    eval hp x (grade N) = ∑ v : Vertex N, x (.inl (v, 2)) := by
  classical
  simp [eval, mat, left, right, ls, rs, Fintype.sum_sum_type, Fintype.sum_prod_type,
    sum_const_zero]
  change (∑ _h : Height N par, (0 : ℤ)) = 0
  exact sum_eq_zero fun _ _ => rfl

theorem eval_flow {N par} (hp : IsParentMap N par) (x : Edge N par → ℤ)
    (v : Vertex N) :
    eval hp x (flow v) = x (.inl (v, 0)) - x (.inl (v, 1)) +
      (∑ h : Height N par, if parent hp h = v then x (.inr h) else 0) -
      (∑ h : Height N par, if h.val = v then x (.inr h) else 0) := by
  classical
  simp [eval, mat, left, right, ls, rs, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    sub_eq_add_neg]
  have h : (∑ h : Height N par, if h.val = v then -x (.inr h) else 0) =
      -(∑ h : Height N par, if h.val = v then x (.inr h) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    split <;> simp_all
  change (∑ h : Height N par, if h.val = v then -x (.inr h) else 0) +
      (x (.inl (v, 0)) + -x (.inl (v, 1)) +
        ∑ h : Height N par, if parent hp h = v then x (.inr h) else 0) =
      (x (.inl (v, 0)) + -x (.inl (v, 1)) +
        ∑ h : Height N par, if parent hp h = v then x (.inr h) else 0) -
        (∑ h : Height N par, if h.val = v then x (.inr h) else 0)
  rw [h]
  ring

theorem eval_role_nat {N par L} (hp : IsParentMap N par) {x : Edge N par → ℤ}
    (hb : Bounded L x) (v : Vertex N) :
    eval hp x (role v) =
      (valRole x 0 v : ℤ) + (valRole x 1 v : ℤ) + (valRole x 2 v : ℤ) := by
  simp only [eval_role, valRole_coe hb]

theorem eval_grade_nat {N par L} (hp : IsParentMap N par) {x : Edge N par → ℤ}
    (hb : Bounded L x) :
    eval hp x (grade N) = ∑ v ∈ Icc 1 N, (valRole x 2 v : ℤ) := by
  rw [eval_grade, ← sum_coe_sort (Icc 1 N) (fun v => (valRole x 2 v : ℤ))]
  exact sum_congr rfl (fun v _ => (valRole_coe hb 2 v).symm)

theorem sum_own_height {N par L} {x : Edge N par → ℤ}
    (hb : Bounded L x) (v : Vertex N) :
    (∑ h : Height N par, if h.val = v then x (.inr h) else 0) = (valHeight x v : ℤ) := by
  classical
  by_cases hp : par v.val = none
  · rw [valHeight, dite_eq_left v.property, dite_eq_right (not_not_intro hp), Nat.cast_zero]
    apply sum_eq_zero
    intro h _
    refine ite_eq_right ?_
    intro hh
    exact (mem_filter.mp h.property).2 (by simpa [hh] using hp)
  · let h : Height N par := ⟨v,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    rw [show (valHeight x v : ℤ) = x (.inr h) from valHeight_coe hb h]
    change (∑ i : Height N par, if i.val = h.val then x (.inr i) else 0) = x (.inr h)
    simp only [← Subtype.ext_iff, Finset.sum_ite_eq', mem_univ, ite_true]

theorem sum_children_height {N par L} (hp : IsParentMap N par)
    {x : Edge N par → ℤ} (hb : Bounded L x) (v : Vertex N) :
    (∑ h : Height N par, if parent hp h = v then x (.inr h) else 0) =
    ∑ u ∈ children N par v, (valHeight x u : ℤ) := by
  classical
  have hcond (h : Height N par) : (parent hp h = v) ↔ par h.val.val = some v.val := by
    rw [parent_spec hp h, Option.some.injEq, Subtype.ext_iff]
  simp only [hcond, ← valHeight_coe hb]
  rw [sum_coe_sort ((univ : Finset (Vertex N)).filter fun v => par v.val ≠ none)
    (fun h => if par h.val = some v.val then (valHeight x h : ℤ) else 0)]
  trans ∑ h : Vertex N, if par h.val = some v.val then (valHeight x h : ℤ) else 0
  · apply sum_subset (filter_subset _ _)
    intro h _ hz
    apply ite_eq_right
    intro he
    exact hz (mem_filter.mpr ⟨mem_univ _, by simp [he]⟩)
  · rw [sum_coe_sort (Icc 1 N)
      (fun h => if par h = some v.val then (valHeight x h : ℤ) else 0)]
    simp [children, sum_filter]

theorem eval_flow_nat {N par L} (hp : IsParentMap N par) {x : Edge N par → ℤ}
    (hb : Bounded L x) (v : Vertex N) :
    eval hp x (flow v) =
      (valRole x 0 v : ℤ) - (valRole x 1 v : ℤ) +
      (∑ u ∈ children N par v, (valHeight x u : ℤ)) - valHeight x v := by
  rw [eval_flow, sum_children_height hp hb, sum_own_height hb]
  simp only [valRole_coe hb]

theorem valRole_assign {N par L k} (a : ForestEncoding N par L k) (v : ℕ) :
    valRole (assign a) 0 v = a.openAt v ∧
    valRole (assign a) 1 v = a.closeAt v ∧
    valRole (assign a) 2 v = a.idleAt v := by
  by_cases h : v ∈ Icc 1 N
  · simp [valRole, h, assign]
  · rcases a.outsideZero v h with ⟨h₁,h₂,h₃,_⟩
    simp [valRole, h, h₁,h₂,h₃]

theorem valHeight_assign {N par L k} (a : ForestEncoding N par L k) (v : ℕ) :
    valHeight (assign a) v = a.height v := by
  by_cases h : v ∈ Icc 1 N
  · by_cases hp : par v = none
    · simp [valHeight, h, hp, a.rootZero v h hp]
    · simp [valHeight, h, hp, assign]
  · simp [valHeight, h, (a.outsideZero v h).2.2.2]

theorem assign_eval {N par L k} (hp : IsParentMap N par) (a : ForestEncoding N par L k) :
    eval hp (assign a) = target k := by
  have hb := assign_bounded a
  funext v
  rcases v with v | (v | v)
  · rw [eval_role_nat hp hb]
    simp only [(valRole_assign a v).1, (valRole_assign a v).2.1, (valRole_assign a v).2.2, target]
    exact_mod_cast a.oneHot v v.property
  · rw [eval_grade_nat hp hb, target, ← a.grade]
    apply sum_congr rfl
    intro v _
    rw [(valRole_assign a v).2.2]
  · rw [eval_flow_nat hp hb]
    simp only [(valRole_assign a v).1, (valRole_assign a v).2.1, valHeight_assign, target]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (a.balance v v.property)
    push_cast at h
    linarith

abbrev BoxSolution {N par} (hp : IsParentMap N par) (L : Finset ℕ) (k : ℕ) :=
  {x : Edge N par → ℤ // Bounded L x ∧ eval hp x = target k}

noncomputable def reconstruct {N par L k} (hp : IsParentMap N par)
    (hL : L ⊆ Icc 1 N) (sol : BoxSolution hp L k) : ForestEncoding N par L k where
  openAt := valRole sol.val 0
  closeAt := valRole sol.val 1
  idleAt := valRole sol.val 2
  height := valHeight sol.val
  oneHot := by
    intro v hv
    have h := congrFun sol.property.2 (role ⟨v, hv⟩)
    rw [eval_role_nat hp sol.property.1, target] at h
    exact_mod_cast h
  markedOpen := by
    intro v hv
    let w : Vertex N := ⟨v, hL hv⟩
    have h := congrFun sol.property.2 (role w)
    have hc := sol.property.1 (.inl (w, 1))
    have hu := sol.property.1 (.inl (w, 2))
    have hvw : w.val ∈ L := hv
    rw [eval_role_nat hp sol.property.1, target] at h
    simp [cap, hvw] at hc hu
    rw [← valRole_coe sol.property.1 1 w] at hc
    rw [← valRole_coe sol.property.1 2 w] at hu
    change valRole sol.val 0 w = 1
    omega
  heightBound := by
    intro v hv
    by_cases hr : par v = none
    · simp [valHeight, hv, hr]
    · let w : Height N par := ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
      have hh := (sol.property.1 (.inr w)).2
      change sol.val (.inr w) ≤ (N : ℤ) at hh
      rw [← valHeight_coe sol.property.1 w] at hh
      exact_mod_cast hh
  balance := by
    intro v hv
    have h := congrFun sol.property.2 (flow ⟨v, hv⟩)
    rw [eval_flow_nat hp sol.property.1, target] at h
    have h' : (valHeight sol.val v : ℤ) + valRole sol.val 1 v =
        (valRole sol.val 0 v : ℤ) + ∑ w ∈ children N par v, (valHeight sol.val w : ℤ) := by
      linarith
    exact_mod_cast h'
  rootZero := by
    intro v hv hr
    simp [valHeight, hv, hr]
  grade := by
    have h := congrFun sol.property.2 (grade N)
    rwa [eval_grade_nat hp sol.property.1, target] at h
  outsideZero := by
    intro v hv
    simp [valRole, valHeight, hv]

private theorem enc_ext {N par L k} {a b : ForestEncoding N par L k}
    (h₁ : a.openAt = b.openAt) (h₂ : a.closeAt = b.closeAt)
    (h₃ : a.idleAt = b.idleAt) (h₄ : a.height = b.height) : a = b := by
  cases a
  cases b
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

noncomputable def solutionEquiv {N par L k} (hp : IsParentMap N par)
    (hL : L ⊆ Icc 1 N) : ForestEncoding N par L k ≃ BoxSolution hp L k where
  toFun a := ⟨assign a, assign_bounded a, assign_eval hp a⟩
  invFun := reconstruct hp hL
  left_inv a := by
    apply enc_ext
    · funext v
      exact (valRole_assign a v).1
    · funext v
      exact (valRole_assign a v).2.1
    · funext v
      exact (valRole_assign a v).2.2
    · exact funext (valHeight_assign a)
  right_inv sol := by
    apply Subtype.ext
    funext e
    rcases e with ⟨v, i⟩ | v
    · fin_cases i <;> simp [assign, reconstruct, valRole_coe sol.property.1]
    · exact valHeight_coe sol.property.1 v

end ForestMatrix
end AxiomII
