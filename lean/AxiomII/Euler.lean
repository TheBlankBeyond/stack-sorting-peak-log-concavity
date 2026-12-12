import Mathlib

open scoped BigOperators
open Finset

namespace AxiomII.Euler

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- The two orientations of each edge are kept distinct even for parallel edges. -/
def start (a b : E → V) (d : E × Bool) : V := if d.2 then a d.1 else b d.1
def stop (a b : E → V) (d : E × Bool) : V := if d.2 then b d.1 else a d.1

def hit (a b : E → V) (v : V) (e : E) : Prop := a e = v ∨ b e = v

inductive Trail (a b : E → V) : V → V → Finset E → List (E × Bool) → Prop
  | nil (v : V) : Trail a b v v ∅ []
  | cons (d : E × Bool) {v : V} {s : Finset E} {l : List (E × Bool)}
      (fresh : d.1 ∉ s) (tail : Trail a b (stop a b d) v s l) :
      Trail a b (start a b d) v (insert d.1 s) (d :: l)

variable {a b : E → V}

def mark (v w : V) : ZMod 2 := if v = w then 1 else 0

def bdry (a b : E → V) (s : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ s, (mark (a e) v + mark (b e) v)

theorem mark_step (d : E × Bool) (v : V) :
    mark (a d.1) v + mark (b d.1) v =
      mark (start a b d) v + mark (stop a b d) v := by
  rcases d with ⟨e, d⟩
  cases d <;> simp [start, stop, add_comm]

theorem cancel (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h, zero_mul]

theorem Trail.boundary {u v : V} {s : Finset E} {l : List (E × Bool)}
    (h : Trail a b u v s l) (w : V) :
    bdry a b s w = mark u w + mark v w := by
  induction h with
  | nil x => simp [bdry, cancel]
  | cons d fresh tail ih =>
    simp only [bdry, sum_insert fresh]
    rw [mark_step (a := a) (b := b), ← bdry, ih]
    rename_i v s l
    calc
      _ = (mark (stop a b d) w + mark (stop a b d) w) +
          (mark (start a b d) w + mark v w) := by abel
      _ = _ := by rw [cancel, zero_add]

theorem Trail.append {u v w : V} {s t : Finset E} {l m : List (E × Bool)}
    (h : Trail a b u v s l) (g : Trail a b v w t m) (hst : Disjoint s t) :
    Trail a b u w (s ∪ t) (l ++ m) := by
  induction h with
  | nil _ => simpa using g
  | cons d fresh tail ih =>
    rw [insert_union, List.cons_append]
    have hh := disjoint_insert_left.mp hst
    exact .cons d (by simp [fresh, hh.1]) (ih g hh.2)

theorem Trail.edge_mem {u v : V} {s : Finset E} {l : List (E × Bool)}
    (h : Trail a b u v s l) (e : E) : e ∈ s ↔ e ∈ l.map Prod.fst := by
  induction h with
  | nil _ => simp
  | cons d fresh tail ih => simp [ih]

theorem Trail.distinct {u v : V} {s : Finset E} {l : List (E × Bool)}
    (h : Trail a b u v s l) : (l.map Prod.fst).Nodup := by
  induction h with
  | nil _ => simp
  | cons d fresh tail ih =>
    simpa [← tail.edge_mem, fresh] using ih

theorem Trail.splice {u v w : V} {s t : Finset E} {l m : List (E × Bool)}
    (h : Trail a b u v s l) (g : Trail a b w w t m) (hst : Disjoint s t)
    (hv : w = v ∨ ∃ e ∈ s, hit a b w e) :
    ∃ n, Trail a b u v (s ∪ t) n := by
  induction h with
  | nil x =>
    have hw : w = x := by simpa using hv
    subst w
    exact ⟨m, by simpa using g⟩
  | cons d fresh tail ih =>
    rename_i v₁ s₁ l₁
    by_cases hw : w = start a b d
    · subst w
      exact ⟨_, by simpa [union_comm] using g.append (.cons d fresh tail) hst.symm⟩
    · have ds := (disjoint_insert_left.mp hst)
      by_cases hw' : w = stop a b d
      · subst w
        have hNew := g.append tail ds.2.symm
        exact ⟨_, by
          rw [insert_union]
          exact .cons d (by simp [ds.1, fresh, union_comm]) (by simpa [union_comm] using hNew)⟩
      · have hv' : w = v₁ ∨ ∃ e ∈ s₁, hit a b w e := by
          rcases hv with h | ⟨e, he, hj⟩
          · exact Or.inl h
          · rcases mem_insert.mp he with rfl | hs
            · exfalso
              rcases d with ⟨e, dir⟩
              cases dir <;> simp_all [hit, start, stop, eq_comm]
            · exact Or.inr ⟨e, hs, hj⟩
        obtain ⟨n, hn⟩ := ih ds.2 hv'
        exact ⟨d :: n, by rw [insert_union]; exact .cons d (by simp [fresh, ds.1]) hn⟩

theorem take_step {s : Finset E} {u w : V} (hs : bdry a b s u = 1) :
    ∃ d : E × Bool, d.1 ∈ s ∧ start a b d = u := by
  by_contra! h
  have hzero : bdry a b s u = 0 := by
    apply sum_eq_zero
    intro e he
    have ha := h (e, true) he
    have hb := h (e, false) he
    simp [mark, start] at ha hb
    simp [mark, ha, hb]
  rw [hzero] at hs
  exact zero_ne_one hs

theorem step_erase {u w : V} {s : Finset E}
    (h : ∀ v, bdry a b s v = mark u v + mark w v)
    {d : E × Bool} (hd : d.1 ∈ s) (hu : start a b d = u) :
    ∀ v, bdry a b (s.erase d.1) v = mark (stop a b d) v + mark w v := by
  intro v
  have hh := h v
  conv at hh => lhs; rw [← insert_erase hd]
  rw [bdry, sum_insert (notMem_erase _ _), mark_step (a := a) (b := b), hu] at hh
  change mark u v + mark (stop a b d) v + bdry a b (s.erase d.1) v =
    mark u v + mark w v at hh
  have hc := add_left_cancel (show mark u v + (mark (stop a b d) v + bdry a b (s.erase d.1) v) =
      mark u v + mark w v by simpa only [add_assoc] using hh)
  calc
    _ = mark (stop a b d) v + (mark (stop a b d) v + bdry a b (s.erase d.1) v) := by
      rw [← add_assoc, cancel, zero_add]
    _ = _ := by rw [hc]

/-- The parity boundary of the unused edges guarantees a trail from the current vertex to its goal. -/
theorem reach_by_trail {u w : V} {s : Finset E}
    (h : ∀ v, bdry a b s v = mark u v + mark w v) :
    ∃ t ⊆ s, ∃ l, Trail a b u w t l := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases huw : u = w
    · subst w; exact ⟨∅, empty_subset _, [], .nil _⟩
    · have hs : bdry a b s u = 1 := by rw [h]; simp [mark, Ne.symm huw]
      obtain ⟨d, hd, hu⟩ := take_step (a := a) (b := b) (w := w) hs
      obtain ⟨t, ht, l, hl⟩ :=
        ih (s.erase d.1) (erase_ssubset hd) (step_erase h hd hu)
      refine ⟨insert d.1 t, insert_subset hd (ht.trans (erase_subset _ _)), d :: l, ?_⟩
      rw [← hu]
      exact .cons d (fun hc => notMem_erase _ _ (ht hc)) hl

theorem closed_of_incident {s : Finset E} {u : V} {e : E}
    (h : ∀ v, bdry a b s v = 0) (he : e ∈ s) (hu : hit a b u e) :
    ∃ t ⊆ s, ∃ l, Trail a b u u t l ∧ e ∈ t := by
  obtain ⟨d, hde, hdu⟩ : ∃ d : E × Bool, d.1 = e ∧ start a b d = u := by
    rcases hu with ha | hb
    · exact ⟨(e, true), rfl, by simpa [start] using ha⟩
    · exact ⟨(e, false), rfl, by simpa [start] using hb⟩
  have hd : d.1 ∈ s := hde ▸ he
  have hb : ∀ v, bdry a b s v = mark u v + mark u v := by simp [h, cancel]
  obtain ⟨t, ht, l, hl⟩ := reach_by_trail (step_erase hb hd hdu)
  refine ⟨insert d.1 t, insert_subset hd (ht.trans (erase_subset _ _)), d :: l, ?_, ?_⟩
  · have hh := Trail.cons d (fun h' => notMem_erase _ _ (ht h')) hl
    simpa only [hdu] using hh
  · simp [hde]

/-- A nonempty even-degree edge set contains a nonempty closed trail that meets
no edge of its remainder at any vertex. No connectivity hypothesis is required. -/
theorem isolated_tour {s : Finset E} (hne : s.Nonempty)
    (h : ∀ v, bdry a b s v = 0) :
    ∃ t ⊆ s, ∃ u l, Trail a b u u t l ∧ t.Nonempty ∧
      ∀ e ∈ t, ∀ f ∈ s \ t, ∀ w, hit a b w e → ¬ hit a b w f := by
  classical
  let candidates := s.powerset.filter fun t => ∃ u l, Trail a b u u t l
  have hc : ∀ t, t ∈ candidates ↔ t ⊆ s ∧ ∃ u l, Trail a b u u t l := by
    intro t
    simp [candidates]
  obtain ⟨e, he⟩ := hne
  obtain ⟨t₀, ht₀, l₀, hl₀, he₀⟩ := closed_of_incident h he (Or.inl (rfl : a e = a e))
  have h₀ : t₀ ∈ candidates := (hc t₀).mpr ⟨ht₀, _, _, hl₀⟩
  obtain ⟨t, ht, hm⟩ := candidates.exists_max_image card ⟨t₀, h₀⟩
  obtain ⟨hst, u, l, hl⟩ := (hc t).mp ht
  have htne : t.Nonempty := by
    have hpos : 0 < t₀.card := card_pos.mpr ⟨e, he₀⟩
    exact card_pos.mp (lt_of_lt_of_le hpos (hm _ h₀))
  refine ⟨t, hst, u, l, hl, htne, ?_⟩
  intro e' he' f hf w hw hw'
  have hrem : ∀ v, bdry a b (s \ t) v = 0 := by
    intro v
    have hd : Disjoint (s \ t) t := disjoint_sdiff_self_left
    have hu : s \ t ∪ t = s := sdiff_union_of_subset hst
    have hh := h v
    rwa [← hu, bdry, sum_union hd, ← bdry, ← bdry, hl.boundary, cancel, add_zero] at hh
  obtain ⟨r, hr, m, hg, hfr⟩ := closed_of_incident hrem hf hw'
  have hd : Disjoint t r := disjoint_sdiff_self_right.mono_right hr
  obtain ⟨n, hn⟩ := hl.splice hg hd (Or.inr ⟨e', he', hw⟩)
  have hurr : t ∪ r ∈ candidates :=
    (hc _).mpr ⟨union_subset hst (hr.trans sdiff_subset), _, _, hn⟩
  have hle := hm _ hurr
  rw [card_union_of_disjoint hd] at hle
  have hpos : 0 < r.card := card_pos.mpr ⟨f, hfr⟩
  omega

end AxiomII.Euler
