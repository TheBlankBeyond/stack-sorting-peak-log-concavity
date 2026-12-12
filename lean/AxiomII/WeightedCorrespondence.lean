import AxiomII.Polynomial
import AxiomII.ForestReverse
import AxiomII.WeightedDescent
import LogNarayana.StackSorting.Matchings.Basic

/-! Matching / idle-choice expansion of the peak-weighted descent polynomial. -/

open Finset Polynomial
open scoped BigOperators

namespace AxiomII

variable (R : Type*) [CommSemiring R]

/-- The official homogeneous peak polynomial, with the second variable set to one. -/
noncomputable def peakDescentPolynomial (lam : R) (π : List ℕ) : R[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 1)
    (π.fiberPeakPolynomial R lam)

/-- Each unmatched vertex makes one independent binary choice. -/
theorem sum_idle_choices (U : Finset ℕ) (k : ℕ) (lam : R) :
    (Polynomial.C lam * Polynomial.X) ^ k * (Polynomial.X + 1) ^ U.card =
      ∑ D ∈ U.powerset, Polynomial.C (lam ^ k) * Polynomial.X ^ (k + D.card) := by
  classical
  rw [← Finset.prod_const, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  simp only [Finset.prod_const, Finset.prod_const_one, mul_one]
  simp [mul_pow, pow_add, mul_assoc]

set_option maxHeartbeats 600000 in
/-- Specializing the official peak polynomial gives the matching/idle-choice sum. -/
theorem peakDescentPolynomial_eq_choices {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (lam : R) :
    peakDescentPolynomial R lam π =
      ∑ M ∈ (π.fiberMatchings_finite.toFinset),
        ∑ D ∈ (M.unmatchedVertices (n - 1)).powerset,
          Polynomial.C (lam ^ M.card) * Polynomial.X ^ (M.card + D.card) := by
  classical
  let φ : MvPolynomial (Fin 2) R →+* R[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 1)
  change φ (π.fiberPeakPolynomial R lam) = _
  rw [List.fiberPeakPolynomial_eq_finsum_fiberMatchings R hn hπ lam,
    finsum_mem_eq_finite_toFinset_sum _ (List.fiberMatchings_finite π), map_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hM' := ((List.fiberMatchings_finite π).mem_toFinset.mp hM).1
  have hcard := hM'.card_unmatchedVertices_add_two_mul_card
  rw [hπ.2.1] at hcard
  have hdiff : n - 1 - 2 * M.card = (M.unmatchedVertices (n - 1)).card := by omega
  simp only [map_mul, map_add, map_pow]
  have hC : φ (MvPolynomial.C lam) = Polynomial.C lam := by simp [φ]
  have hX0 : φ (MvPolynomial.X 0) = Polynomial.X := by simp [φ]
  have hX1 : φ (MvPolynomial.X 1) = 1 := by simp [φ]
  rw [hC, hX0, hX1]
  simpa only [mul_one, hdiff, map_pow] using sum_idle_choices R (M.unmatchedVertices (n - 1)) M.card lam

/-- A descent coefficient counts all matching/idle choices of the specified size,
with one factor of `lam` for every matching edge. -/
theorem coeff_peakDescentPolynomial_eq_choices {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (lam : R) (i : ℕ) :
    (peakDescentPolynomial R lam π).coeff i =
      ∑ M ∈ (π.fiberMatchings_finite.toFinset),
        ∑ D ∈ (M.unmatchedVertices (n - 1)).powerset,
          if M.card + D.card = i then lam ^ M.card else 0 := by
  classical
  rw [peakDescentPolynomial_eq_choices R hn hπ lam]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, eq_comm]

/-- Vertices selected by the positive-sign idle indicator. -/
noncomputable def selectedIdle {N : ℕ} (f : ForestMatrix.Vertex N → ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (ForestMatrix.Vertex N)).filter fun v => f v = 1).image Subtype.val

@[simp] theorem mem_selectedIdle_val {N : ℕ} (f : ForestMatrix.Vertex N → ℕ)
    (v : ForestMatrix.Vertex N) : v.val ∈ selectedIdle f ↔ f v = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h
    have hwv : w = v := Subtype.ext heq
    subst w
    exact (Finset.mem_filter.mp hw).2
  · intro h
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- Reconstitute the positive-sign idle indicator of a chosen vertex subset. -/
noncomputable def idleIndicator {N : ℕ} (D : Finset ℕ) (v : ForestMatrix.Vertex N) : ℕ :=
  if v.val ∈ D then 1 else 0

@[simp] theorem selectedIdle_idleIndicator {N : ℕ} {D : Finset ℕ} (hD : D ⊆ Icc 1 N) :
    selectedIdle (idleIndicator (N := N) D) = D := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    have h' := (Finset.mem_filter.mp hw).2
    simpa [idleIndicator] using h'
  · intro hv
    let w : ForestMatrix.Vertex N := ⟨v, hD hv⟩
    exact (mem_selectedIdle_val _ w).mpr (by simp [idleIndicator, w, hv])

/-- The 0–1 bound makes selection and indicator mutually inverse. -/
theorem idleIndicator_selectedIdle {N : ℕ} (f : ForestMatrix.Vertex N → ℕ)
    (hf : ∀ v, f v ≤ 1) : idleIndicator (selectedIdle f) = f := by
  classical
  funext v
  by_cases h : f v = 1
  · simp [idleIndicator, mem_selectedIdle_val, h]
  · have hzero : f v = 0 := by have := hf v; omega
    simp [idleIndicator, mem_selectedIdle_val, h, hzero]

/-- A split indicator selects only unmatched vertices of its matching. -/
theorem selectedIdle_subset_unmatched {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)} (hm : HasRoles c M)
    (f : ForestMatrix.Vertex N → ℕ) (hf : ∀ v, f v ≤ c.idleAt v) :
    selectedIdle f ⊆ unmatchedVertices N M := by
  classical
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  have h1 : f v = 1 := (Finset.mem_filter.mp hv).2
  have hot := c.oneHot v.val v.property
  have hbound := hf v
  have hidle : c.idleAt v.val = 1 := by omega
  exact ((hm v.val v.property).2.2).mpr hidle

/-- The indicator of an unmatched subset is a valid split. -/
theorem idleIndicator_le_idle {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k : ℕ} (c : ForestEncoding N par L k) {M : Finset (ℕ × ℕ)} (hm : HasRoles c M)
    {D : Finset ℕ} (hD : D ⊆ unmatchedVertices N M) (v : ForestMatrix.Vertex N) :
    idleIndicator D v ≤ c.idleAt v.val := by
  classical
  by_cases hv : v.val ∈ D
  · have hu := hD hv
    have hi := ((hm v.val v.property).2.2).mp hu
    simp [idleIndicator, hv, hi]
  · simp [idleIndicator, hv]

/-- The sum of a 0–1 indicator equals the cardinality of its selected subset. -/
theorem sum_indicator_eq_selectedIdle_card {N : ℕ} (f : ForestMatrix.Vertex N → ℕ)
    (hf : ∀ v, f v ≤ 1) :
    (∑ v : ForestMatrix.Vertex N, (f v : ℤ)) = (selectedIdle f).card := by
  classical
  calc
    (∑ v : ForestMatrix.Vertex N, (f v : ℤ)) =
        ∑ v : ForestMatrix.Vertex N, if f v = 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hb := hf v
      by_cases h : f v = 1 <;> simp [h] <;> omega
    _ = (((Finset.univ : Finset (ForestMatrix.Vertex N)).filter fun v => f v = 1).card : ℤ) := by
      rw [Finset.sum_boole]
    _ = (selectedIdle f).card := by
      rw [selectedIdle, Finset.card_image_of_injective _ Subtype.val_injective]

/-- The signed grade is exactly the number of pairs plus selected idle vertices. -/
theorem idle_grade_iff {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {k i : ℕ} (c : ForestEncoding N par L k) (f : ForestMatrix.Vertex N → ℕ)
    (hf : ∀ v, f v ≤ c.idleAt v) :
    (∑ v : ForestMatrix.Vertex N, (2 * (f v : ℤ) - c.idleAt v.val)) =
        2 * (i : ℤ) - N ↔ k + (selectedIdle f).card = i := by
  classical
  have hf1 : ∀ v, f v ≤ 1 := by
    intro v
    have := c.oneHot v.val v.property
    have := hf v
    omega
  have hsum := sum_indicator_eq_selectedIdle_card f hf1
  have hidle : (∑ v : ForestMatrix.Vertex N, (c.idleAt v.val : ℤ)) =
      (N : ℤ) - 2 * (k : ℤ) := by
    calc
      _ = ∑ v ∈ Icc 1 N, (c.idleAt v : ℤ) :=
        Finset.sum_coe_sort (Icc 1 N) (fun v => (c.idleAt v : ℤ))
      _ = _ := c.grade
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hidle]
  omega

/-- Matching and idle subset realizing a prescribed number of descents. -/
def MatchingChoice (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ) (i : ℕ) :=
  {p : Finset (ℕ × ℕ) × Finset ℕ // IsAdmissibleMatching N par L p.1 ∧
    p.2 ⊆ unmatchedVertices N p.1 ∧ p.1.card + p.2.card = i}

/-- Decode the split idle variables as an admissible matching and subset. -/
noncomputable def weightedForestToChoice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    WeightedMatrix.WeightedForest N par L i → MatchingChoice N par L i := by
  classical
  rintro ⟨k, ⟨⟨c, f⟩, hf, hg⟩⟩
  let M := matchingOfEncoding c hpar hL
  have hm := matchingOfEncoding_spec c hpar hL
  have hs := selectedIdle_subset_unmatched c hm.2.2 f hf
  have hgrade := (idle_grade_iff c f hf).mp hg
  refine ⟨(M, selectedIdle f), hm.1, hs, ?_⟩
  change M.card + (selectedIdle f).card = i
  rw [hm.2.1]
  exact hgrade

/-- The unindexed matching can be encoded at its own cardinality. -/
theorem matchingOf_matchingEncoding {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N)
    {M : Finset (ℕ × ℕ)} (hM : IsAdmissibleMatching N par L M) :
    matchingOfEncoding (matchingEncoding hpar.1 hM rfl) hpar hL = M := by
  apply (encoding_existsUnique_matching (matchingEncoding hpar.1 hM rfl) hpar hL).unique
  · exact matchingOfEncoding_spec _ hpar hL
  · exact ⟨hM, rfl, matchingEncoding_hasRoles hpar.1 hM rfl⟩

/-- Every admissible matching with an eligible idle subset comes from a split encoding. -/
theorem weightedForestToChoice_surjective {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    Function.Surjective (weightedForestToChoice (i := i) hpar hL) := by
  classical
  rintro ⟨⟨M, D⟩, hM, hD, hgrade⟩
  let c : ForestEncoding N par L M.card := matchingEncoding hpar.1 hM rfl
  let f : ForestMatrix.Vertex N → ℕ := idleIndicator D
  have hm : HasRoles c M := matchingEncoding_hasRoles hpar.1 hM rfl
  have hf : ∀ v, f v ≤ c.idleAt v := idleIndicator_le_idle c hm hD
  have hDi : selectedIdle f = D := selectedIdle_idleIndicator (hD.trans Finset.sdiff_subset)
  have hg : (∑ v : ForestMatrix.Vertex N, (2 * (f v : ℤ) - c.idleAt v.val)) =
      2 * (i : ℤ) - N := (idle_grade_iff c f hf).mpr (by rw [hDi]; exact hgrade)
  refine ⟨⟨M.card, ⟨(c, f), hf, hg⟩⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change matchingOfEncoding (matchingEncoding hpar.1 hM rfl) hpar hL = M
    exact matchingOf_matchingEncoding hpar hL hM
  · exact hDi

/-- The matching and selected subset uniquely determine the split encoding. -/
theorem weightedForestToChoice_injective {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    Function.Injective (weightedForestToChoice (i := i) hpar hL) := by
  classical
  rintro ⟨k, ⟨⟨c, f⟩, hf, hg⟩⟩ ⟨k', ⟨⟨c', f'⟩, hf', hg'⟩⟩ h
  have hpair := congrArg Subtype.val h
  change (matchingOfEncoding c hpar hL, selectedIdle f) =
    (matchingOfEncoding c' hpar hL, selectedIdle f') at hpair
  have hM := congrArg Prod.fst hpair
  have hD := congrArg Prod.snd hpair
  change matchingOfEncoding c hpar hL = matchingOfEncoding c' hpar hL at hM
  change selectedIdle f = selectedIdle f' at hD
  change ∀ v, f v ≤ c.idleAt v.val at hf
  change ∀ v, f' v ≤ c'.idleAt v.val at hf'
  have hm := matchingOfEncoding_spec c hpar hL
  have hm' := matchingOfEncoding_spec c' hpar hL
  have hk : k = k' := by rw [← hm.2.1, ← hm'.2.1, hM]
  subst k'
  have hroles' : HasRoles c' (matchingOfEncoding c hpar hL) := by rw [hM]; exact hm'.2.2
  have hc : c = c' := ForestEncoding.eq_of_hasRoles c c' hpar.1 hm.2.2 hroles'
  subst c'
  have hf1 : ∀ v, f v ≤ 1 := by
    intro v; have := c.oneHot v.val v.property; have := hf v; omega
  have hf1' : ∀ v, f' v ≤ 1 := by
    intro v; have := c.oneHot v.val v.property; have := hf' v; omega
  have heq : f = f' := by
    calc
      f = idleIndicator (selectedIdle f) := (idleIndicator_selectedIdle f hf1).symm
      _ = idleIndicator (selectedIdle f') := congrArg idleIndicator hD
      _ = f' := idleIndicator_selectedIdle f' hf1'
  subst f'
  rfl

/-- Split idle assignments are equivalent to matching/subset choices of the descent grade. -/
noncomputable def weightedForestEquivChoice {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    WeightedMatrix.WeightedForest N par L i ≃ MatchingChoice N par L i :=
  Equiv.ofBijective (weightedForestToChoice hpar hL)
    ⟨weightedForestToChoice_injective hpar hL, weightedForestToChoice_surjective hpar hL⟩

/-- A finite enumeration of matching/idle-subset choices at a given descent grade. -/
noncomputable def matchingChoices (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ)
    (i : ℕ) : Finset (Finset (ℕ × ℕ) × Finset ℕ) := by
  classical
  exact ((admissibleMatchings N par L) ×ˢ (Icc 1 N).powerset).filter fun p =>
    p.2 ⊆ unmatchedVertices N p.1 ∧ p.1.card + p.2.card = i

@[simp] theorem mem_matchingChoices {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} {p : Finset (ℕ × ℕ) × Finset ℕ} :
    p ∈ matchingChoices N par L i ↔ IsAdmissibleMatching N par L p.1 ∧
      p.2 ⊆ unmatchedVertices N p.1 ∧ p.1.card + p.2.card = i := by
  classical
  simp only [matchingChoices, mem_filter, mem_product, mem_powerset, mem_admissibleMatchings]
  constructor
  · rintro ⟨⟨hM, _⟩, hD, hg⟩
    exact ⟨hM, hD, hg⟩
  · rintro ⟨hM, hD, hg⟩
    exact ⟨⟨hM, hD.trans Finset.sdiff_subset⟩, hD, hg⟩

/-- Membership in the concrete finite enumeration is the matching-choice predicate. -/
noncomputable def matchingChoicesEquiv {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} : ↥(matchingChoices N par L i) ≃ MatchingChoice N par L i :=
  Equiv.subtypeEquivRight fun _ => mem_matchingChoices

/-- The official weighted descent coefficient is a finite matching-choice sum. -/
theorem coeff_peakDescentPolynomial_eq_matchingChoices {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) (lam : R) (i : ℕ) :
    (peakDescentPolynomial R lam π).coeff i =
      ∑ p ∈ matchingChoices (n - 1) π.adoptableForest π.descentSet i, lam ^ p.1.card := by
  classical
  rw [coeff_peakDescentPolynomial_eq_choices R hn hπ lam i]
  have hset : π.fiberMatchings_finite.toFinset =
      admissibleMatchings (n - 1) π.adoptableForest π.descentSet := by
    ext M
    simp only [Set.Finite.mem_toFinset, mem_admissibleMatchings]
    rw [List.fiberMatchings_eq_setOf_isAdmissibleMatching hπ]
    rfl
  rw [hset]
  unfold matchingChoices
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hsub : M.unmatchedVertices (n - 1) ⊆ Icc 1 (n - 1) := Finset.sdiff_subset
  have heq : ((M.unmatchedVertices (n - 1)).powerset.filter
        (fun D => M.card + D.card = i)) =
      ((Icc 1 (n - 1)).powerset.filter
        (fun D => D ⊆ M.unmatchedVertices (n - 1) ∧ M.card + D.card = i)) := by
    ext D
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hD, hi⟩
      exact ⟨hD.trans hsub, hD, hi⟩
    · rintro ⟨_, hD, hi⟩
      exact ⟨hD, hi⟩
  calc
    (∑ D ∈ (M.unmatchedVertices (n - 1)).powerset,
        if M.card + D.card = i then lam ^ M.card else 0) =
        ∑ D ∈ ((M.unmatchedVertices (n - 1)).powerset.filter
          (fun D => M.card + D.card = i)), lam ^ M.card := by rw [Finset.sum_filter]
    _ = ∑ D ∈ ((Icc 1 (n - 1)).powerset.filter
          (fun D => D ⊆ M.unmatchedVertices (n - 1) ∧ M.card + D.card = i)), lam ^ M.card := by
      rw [heq]
    _ = _ := by rw [Finset.sum_filter]

/-- The matching decoded from a weighted encoding has the sigma-index number of pairs. -/
theorem weightedForestEquivChoice_card {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N)
    (w : WeightedMatrix.WeightedForest N par L i) :
    ((weightedForestEquivChoice hpar hL w).val.1).card = w.1 := by
  rcases w with ⟨k, ⟨⟨c, f⟩, hf, hg⟩⟩
  exact (matchingOfEncoding_spec c hpar hL).2.1

/-- A weighted box solution is the same object as a finite matching/idle choice. -/
noncomputable def pointToMatchingChoices {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) :
    ↥(VectorMidpoint.vectorPoints (WeightedMatrix.cap L) (WeightedMatrix.mat hpar.1)
      (WeightedMatrix.target i)) ≃ ↥(matchingChoices N par L i) :=
  (WeightedMatrix.pointToSolution hpar.1 L i).trans
    ((WeightedMatrix.solutionEquiv hpar.1 hL).symm.trans
      ((weightedForestEquivChoice hpar hL).trans matchingChoicesEquiv.symm))

/-- This equivalence preserves the exponent of the peak-weight variable. -/
theorem pointToMatchingChoices_weight {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i : ℕ} (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N)
    (x : ↥(VectorMidpoint.vectorPoints (WeightedMatrix.cap L) (WeightedMatrix.mat hpar.1)
      (WeightedMatrix.target i))) :
    WeightedMatrix.peakWeight x.val = ((pointToMatchingChoices hpar hL x).val.1).card := by
  let y := WeightedMatrix.pointToSolution hpar.1 L i x
  let w := (WeightedMatrix.solutionEquiv hpar.1 hL).symm y
  have hy : WeightedMatrix.toSolution hpar.1 w = y :=
    (WeightedMatrix.solutionEquiv hpar.1 hL).apply_symm_apply y
  have ha := WeightedMatrix.peakWeight_eq_pairCount hpar.1 y
  have hb := WeightedMatrix.pairCount_toSolution hpar.1 w
  rw [hy] at hb
  have hw : ((weightedForestEquivChoice hpar hL w).val.1).card = w.1 :=
    weightedForestEquivChoice_card hpar hL w
  change WeightedMatrix.peakWeight y.val =
    ((weightedForestEquivChoice hpar hL w).val.1).card
  exact ha.trans (hb.trans hw.symm)

/-- The split-box polynomial is the sum over matching/idle-subset choices. -/
theorem weightedAt_eq_matchingChoices {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    (hpar : IsPostorderForest N par) (hL : L ⊆ Icc 1 N) (i : ℕ) :
    WeightedMatrix.weightedAt hpar.1 L i =
      ∑ p ∈ matchingChoices N par L i, (Polynomial.X : ℕ[X]) ^ p.1.card := by
  classical
  rw [WeightedMatrix.weightedAt_eq_sum]
  rw [← Finset.sum_coe_sort (VectorMidpoint.vectorPoints (WeightedMatrix.cap L)
    (WeightedMatrix.mat hpar.1) (WeightedMatrix.target i))
      (fun x => (Polynomial.X : ℕ[X]) ^ WeightedMatrix.peakWeight x),
    ← Finset.sum_coe_sort (matchingChoices N par L i)
      (fun p => (Polynomial.X : ℕ[X]) ^ p.1.card)]
  apply Fintype.sum_equiv (pointToMatchingChoices hpar hL)
  intro x
  rw [pointToMatchingChoices_weight hpar hL x]

/-- The split-box polynomial is the descent coefficient of the official peak polynomial. -/
theorem weightedAt_eq_peakDescentCoefficient {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (hpar : IsPostorderForest (n - 1) π.adoptableForest)
    (hL : π.descentSet ⊆ Icc 1 (n - 1)) (i : ℕ) :
    WeightedMatrix.weightedAt hpar.1 π.descentSet i =
      (peakDescentPolynomial (Polynomial ℕ) Polynomial.X π).coeff i := by
  rw [weightedAt_eq_matchingChoices hpar hL i,
    coeff_peakDescentPolynomial_eq_matchingChoices (Polynomial ℕ) hn hπ Polynomial.X i]

end AxiomII
