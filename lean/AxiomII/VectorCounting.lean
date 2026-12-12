import AxiomII.Counting
import AxiomII.Feasibility

/-!
Reduction of a simultaneous vector defect to the scalar signed-box lemma by
adding one homogenizing coordinate.  Central feasibility remains an explicit
hypothesis, as in the scalar counting theorem.
-/

namespace AxiomII.Counting

open Finset
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

noncomputable def vectorFlows (B : V → E → ℤ) (m : E → ℕ) (d : V → ℤ) :
    Finset (E → ℤ) := by
  classical
  exact (integerBox m).filter fun x => centered m x ∧ ∀ v, defect (B v) x = d v

@[simp] theorem mem_vectorFlows {B : V → E → ℤ} {m : E → ℕ}
    {d : V → ℤ} {x : E → ℤ} :
    x ∈ vectorFlows B m d ↔ centered m x ∧ ∀ v, defect (B v) x = d v := by
  classical
  simp only [vectorFlows, Finset.mem_filter, mem_integerBox]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun e => ⟨(h.1 e).1, (h.1 e).2.1⟩, h⟩

def augmentMatrix (B : V → E → ℤ) (a : V → ℤ) (v : V) : Option E → ℤ
  | none => -a v
  | some e => B v e

def augmentStat : Option E → ℤ
  | none => 1
  | some _ => 0

def augmentPoint (x : E → ℤ) (z : ℤ) : Option E → ℤ
  | none => z
  | some e => x e

def augmentRadius (m : E → ℕ) (n : ℕ) : Option E → ℕ
  | none => n
  | some e => m e

def projectPoint (x : Option E → ℤ) : E → ℤ := fun e => x (some e)
def projectRadius (m : Option E → ℕ) : E → ℕ := fun e => m (some e)

@[simp] theorem augment_defect (x : Option E → ℤ) : defect (augmentStat : Option E → ℤ) x = x none := by
  simp [defect, augmentStat, Fintype.sum_option]

@[simp] theorem augment_balanced (B : V → E → ℤ) (a : V → ℤ) (x : Option E → ℤ) :
    balanced (augmentMatrix B a) x ↔
      ∀ v, defect (B v) (projectPoint x) = a v * x none := by
  simp only [balanced, defect, Fintype.sum_option, augmentMatrix, projectPoint, neg_mul]
  constructor <;> intro h v <;> have hh := h v <;> linarith

@[simp] theorem project_augment (x : E → ℤ) (z : ℤ) : projectPoint (augmentPoint x z) = x := by
  rfl

@[simp] theorem radius_project_augment (m : E → ℕ) (n : ℕ) :
    projectRadius (augmentRadius m n) = m := by
  funext e
  rfl

@[simp] theorem point_augment_project (x : Option E → ℤ) : augmentPoint (projectPoint x) (x none) = x := by
  funext e
  cases e <;> rfl

@[simp] theorem centered_augment (m : Option E → ℕ) (x : E → ℤ) (z : ℤ) :
    centered m (augmentPoint x z) ↔ centered (projectRadius m) x ∧
      (-(m none : ℤ) ≤ z ∧ z ≤ (m none : ℤ) ∧ (z - (m none : ℤ)) % 2 = 0) := by
  unfold centered
  constructor
  · intro h
    exact ⟨fun e => h (some e), h none⟩
  · rintro ⟨hx, hz⟩ e
    cases e with
    | none => exact hz
    | some e => exact hx e

/-- Projection of an augmented solution at scalar defect z. -/
theorem augment_project_flow (B : V → E → ℤ) (a : V → ℤ)
    (r : Option E → ℕ) (z : ℤ) (x : Option E → ℤ)
    (hx : x ∈ flows (augmentMatrix B a) augmentStat r z) :
    x none = z ∧ projectPoint x ∈ vectorFlows B (projectRadius r) (fun v => a v * z) := by
  obtain ⟨hc, hb, hq⟩ := mem_flows.mp hx
  have hz : x none = z := by simpa using hq
  constructor
  · exact hz
  · apply mem_vectorFlows.mpr
    constructor
    · intro e
      exact hc (some e)
    · intro v
      have h := (augment_balanced B a x).mp hb v
      simpa [hz] using h

/-- Reconstruction of an augmented solution when the extra coordinate is in its box. -/
theorem augment_build_flow (B : V → E → ℤ) (a : V → ℤ)
    (r : Option E → ℕ) (z : ℤ) (x : E → ℤ)
    (hx : x ∈ vectorFlows B (projectRadius r) (fun v => a v * z))
    (hz : -(r none : ℤ) ≤ z ∧ z ≤ (r none : ℤ) ∧ (z - (r none : ℤ)) % 2 = 0) :
    augmentPoint x z ∈ flows (augmentMatrix B a) augmentStat r z := by
  obtain ⟨hc, hb⟩ := mem_vectorFlows.mp hx
  apply mem_flows.mpr
  constructor
  · exact (centered_augment r x z).mpr ⟨hc, hz⟩
  constructor
  · apply (augment_balanced B a _).mpr
    simpa [augmentPoint] using hb
  · simp [augment_defect, augmentPoint]

/-- The added coordinate introduces no multiplicity when the scalar defect is fixed. -/
theorem augment_card (B : V → E → ℤ) (a : V → ℤ)
    (m : E → ℕ) (z : ℤ)
    (hz : -(4 : ℤ) ≤ z ∧ z ≤ 4 ∧ (z - 4) % 2 = 0) :
    (flows (augmentMatrix B a) augmentStat (augmentRadius m 4) z).card =
      (vectorFlows B m (fun v => a v * z)).card := by
  classical
  apply Finset.card_nbij' projectPoint (fun x => augmentPoint x z)
  · intro x hx
    have h := augment_project_flow B a (augmentRadius m 4) z x hx
    simpa only [radius_project_augment, Finset.mem_coe] using h.2
  · intro x hx
    apply augment_build_flow B a (augmentRadius m 4) z x
    · simpa only [radius_project_augment, Finset.mem_coe] using hx
    · simpa [augmentRadius] using hz
  · intro x hx
    have h := augment_project_flow B a (augmentRadius m 4) z x hx
    rw [← h.1]
    exact point_augment_project x
  · intro x hx
    exact project_augment x z

/-- The scalar feasibility hypothesis follows from vector feasibility. -/
theorem augment_feasible (B : V → E → ℤ) (a : V → ℤ)
    (feasible : ∀ m : E → ℕ,
      (vectorFlows B m (fun v => 4 * a v)).Nonempty →
        (vectorFlows B m 0).Nonempty) :
    ∀ r : Option E → ℕ,
      (flows (augmentMatrix B a) augmentStat r 4).Nonempty →
        (flows (augmentMatrix B a) augmentStat r 0).Nonempty := by
  intro r ⟨x, hx⟩
  have hp := augment_project_flow B a r 4 x hx
  have hvec : (vectorFlows B (projectRadius r) (fun v => 4 * a v)).Nonempty := by
    refine ⟨projectPoint x, ?_⟩
    simpa [mul_comm] using hp.2
  obtain ⟨y, hy⟩ := feasible (projectRadius r) hvec
  refine ⟨augmentPoint y 0, ?_⟩
  apply augment_build_flow B a r 0 y
  · simpa using hy
  · have hc := (mem_flows.mp hx).1 none
    rw [hp.1] at hc
    omega

/-- Simultaneous row deviations divisible by four are centrally dominated. -/
theorem vectorFlows_card_le_of_feasible (B : V → E → ℤ) (a : V → ℤ)
    (feasible : ∀ m : E → ℕ,
      (vectorFlows B m (fun v => 4 * a v)).Nonempty →
        (vectorFlows B m 0).Nonempty)
    (m : E → ℕ) :
    (vectorFlows B m (fun v => 4 * a v)).card ≤ (vectorFlows B m 0).card := by
  have h := flows_card_le_of_feasible (augmentMatrix B a) augmentStat 4
      (augment_feasible B a feasible) (augmentRadius m 4)
  have h4 := augment_card B a m 4 (by decide)
  have h0 := augment_card B a m 0 (by decide)
  rw [h4, h0] at h
  have heq : (fun v => a v * 4) = (fun v => 4 * a v) := by
    funext v
    ring
  have hzero : (fun v => a v * 0) = (0 : V → ℤ) := by
    funext v
    simp
  rw [heq, hzero] at h
  exact h

/-- The matrix-level central feasibility property discharges the sole
hypothesis in the vector counting theorem. -/
theorem vectorFlows_card_le_of_signedFeasibility [DecidableEq V]
    (B : V → E → ℤ) (hcenter : AxiomII.SignedFeasibility B)
    (a : V → ℤ) (m : E → ℕ) :
    (vectorFlows B m (fun v => 4 * a v)).card ≤ (vectorFlows B m 0).card := by
  apply vectorFlows_card_le_of_feasible B a
  intro r ⟨x, hx⟩
  obtain ⟨hbox, hrows⟩ := mem_vectorFlows.mp hx
  have hpar : AxiomII.ParityBox (fun e => (r e : ℤ)) x := by
    intro e
    refine ⟨abs_le.mpr ⟨(hbox e).1, (hbox e).2.1⟩, ?_⟩
    exact Int.dvd_iff_emod_eq_zero.mpr (hbox e).2.2
  have hdiv : ∀ v, (4 : ℤ) ∣ AxiomII.incidence B x v := by
    intro v
    change (4 : ℤ) ∣ defect (B v) x
    rw [hrows v]
    exact ⟨a v, rfl⟩
  obtain ⟨y, hybox, hyrows⟩ := hcenter _ x hpar hdiv
  refine ⟨y, mem_vectorFlows.mpr ⟨?_, ?_⟩⟩
  · intro e
    obtain ⟨hl, hr⟩ := abs_le.mp (hybox e).1
    exact ⟨hl, hr, Int.emod_eq_zero_of_dvd (hybox e).2⟩
  · intro v
    exact hyrows v

end AxiomII.Counting
