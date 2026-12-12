/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/Nestohedron/QuadraticReplacement/Basic.lean
  LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean
-/

import AxiomII.WeightedNarayana
import AxiomII.WeightedCorrespondence
import AxiomII.ForestSupport

open Polynomial Finset
open scoped BigOperators

namespace AxiomII.WeightedNarayana

theorem peakDescent_eq_aeval (lam : ℝ) (π : List ℕ) :
    AxiomII.peakDescentPolynomial ℝ lam π =
      MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X]) (π.fiberPeakPolynomial ℝ lam) := by
  unfold AxiomII.peakDescentPolynomial
  rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The possible descent grades of matching/idle choices form an interval. -/
theorem matchingChoices_interval {N : ℕ} {par : ℕ → Option ℕ} {L : Finset ℕ}
    {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : (AxiomII.matchingChoices N par L i).Nonempty)
    (hk : (AxiomII.matchingChoices N par L k).Nonempty) :
    (AxiomII.matchingChoices N par L j).Nonempty := by
  classical
  obtain ⟨⟨Mi, Di⟩, hi⟩ := hi
  obtain ⟨⟨Mk, Dk⟩, hk⟩ := hk
  obtain ⟨hMi, hDi, hig⟩ := AxiomII.mem_matchingChoices.mp hi
  obtain ⟨hMk, hDk, hkg⟩ := AxiomII.mem_matchingChoices.mp hk
  have hLi := AxiomII.marked_card_le_matching_card hMi
  have hLk := AxiomII.marked_card_le_matching_card hMk
  obtain ⟨M, _, hM, hcard⟩ := AxiomII.exists_admissible_card_between hMi (le_refl L.card) hLi
  have hU := hM.isNoncrossingPartialMatching.card_unmatchedVertices_add_two_mul_card
  have hUk := hMk.isNoncrossingPartialMatching.card_unmatchedVertices_add_two_mul_card
  have hDkle := Finset.card_le_card hDk
  have hneed : j - L.card ≤ (M.unmatchedVertices N).card := by omega
  obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq hneed
  refine ⟨(M,D), AxiomII.mem_matchingChoices.mpr ⟨hM, hD, ?_⟩⟩
  change M.card + D.card = j
  omega

/-- A positive peak weight makes a descent coefficient positive exactly when
there is a matching/idle choice of that grade. -/
theorem peak_coeff_pos_iff {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    0 < (AxiomII.peakDescentPolynomial ℝ lam π).coeff i ↔
      (AxiomII.matchingChoices (n - 1) π.adoptableForest π.descentSet i).Nonempty := by
  rw [AxiomII.coeff_peakDescentPolynomial_eq_matchingChoices ℝ hn hπ lam i]
  constructor
  · intro hp
    by_contra he
    have hz := Finset.not_nonempty_iff_eq_empty.mp he
    simp [hz] at hp
  · intro he
    exact Finset.sum_pos (fun p _ => pow_pos hlam _) he

theorem peak_hasNoInternalZeros {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 < lam) :
    HasNoInternalZeros (AxiomII.peakDescentPolynomial ℝ lam π).natDegree
      (AxiomII.peakDescentPolynomial ℝ lam π).coeff := by
  intro i j k hij hjk hkd hi hk
  apply (peak_coeff_pos_iff hn hπ hlam j).mpr
  exact matchingChoices_interval hij hjk ((peak_coeff_pos_iff hn hπ hlam i).mp hi)
    ((peak_coeff_pos_iff hn hπ hlam k).mp hk)

/-- Multiplication by X shifts support without creating gaps. -/
theorem noInternalZeros_mul_X {f : ℝ[X]}
    (hf : HasNoInternalZeros f.natDegree f.coeff) :
    HasNoInternalZeros (f * X).natDegree (f * X).coeff := by
  by_cases hf0 : f = 0
  · simp [hf0, HasNoInternalZeros]
  · intro i j k hij hjk hkd hi hk
    rw [Polynomial.natDegree_mul_X hf0] at hkd
    cases i with
    | zero => simp at hi
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          simp only [Polynomial.coeff_mul_X] at hi hk ⊢
          exact hf i j k (by omega) (by omega) (by omega) hi hk

/-- Multiplication by a positive scalar preserves support. -/
theorem noInternalZeros_C_mul {f : ℝ[X]} {c : ℝ} (hc : 0 < c)
    (hf : HasNoInternalZeros f.natDegree f.coeff) :
    HasNoInternalZeros (C c * f).natDegree (C c * f).coeff := by
  rw [Polynomial.natDegree_C_mul hc.ne']
  intro i j k hij hjk hkd hi hk
  simp only [Polynomial.coeff_C_mul, mul_pos_iff_of_pos_left hc] at hi hk ⊢
  exact hf i j k hij hjk hkd hi hk

/-- An ultra-log-concave polynomial has interval support. -/
theorem noInternalZeros_of_ultra {d : ℕ} {f : ℝ[X]}
    (hf : f.IsUltraLogConcave d) : HasNoInternalZeros f.natDegree f.coeff := by
  obtain ⟨hdeg, -, hnz⟩ := hf
  intro i j k hij hjk hkd hi hk
  have hc : ∀ m, m ≤ d → (0 : ℝ) < d.choose m := fun m hm => by
    exact_mod_cast Nat.choose_pos hm
  have hj := hnz i j k hij hjk (hkd.trans hdeg) (div_pos hi (hc i (by omega)))
    (div_pos hk (hc k (by omega)))
  exact (div_pos_iff_of_pos_right (hc j (by omega))).1 hj

/-- Positive lambda gives interval support for the valid-composition sum. -/
theorem noInternalZeros_valid_of_fiber
    (hfert : RefinedFertilityFormula) {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 < lam) :
    HasNoInternalZeros
      (∑ q ∈ π.validCompositions,
        ∏ i : Fin (π.numDescents + 1), deformedNarayanaPolynomial ℝ lam (q i)).natDegree
      (∑ q ∈ π.validCompositions,
        ∏ i : Fin (π.numDescents + 1), deformedNarayanaPolynomial ℝ lam (q i)).coeff := by
  have hid := weighted_valid_composition_identity hfert hn hπ lam
  have hne : lam ^ π.numDescents ≠ 0 := pow_ne_zero _ hlam.ne'
  have heq : (∑ q ∈ π.validCompositions,
      ∏ i : Fin (π.numDescents + 1), deformedNarayanaPolynomial ℝ lam (q i)) =
      C (lam ^ π.numDescents)⁻¹ *
        (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
          (List.fiberPeakPolynomial ℝ lam π) * X) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hne)
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, one_mul]
    exact hid
  rw [heq]
  apply noInternalZeros_C_mul (by positivity)
  apply noInternalZeros_mul_X
  rw [← peakDescent_eq_aeval]
  exact peak_hasNoInternalZeros hn hπ hlam

/-- The deformed Narayana sum has interval support for all lambda ≥ 0. -/
theorem noInternalZeros_deformed_sum
    (hreal : IntegralBinaryNestohedronRealization)
    (hfert : RefinedFertilityFormula)
    {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 ≤ r)
    {P : Set (Fin r → ℝ)} (hP : IsIntegralBinaryNestohedron ℝ P) :
    HasNoInternalZeros
      (∑ᶠ q ∈ P.latticePoints, ∏ i,
        deformedNarayanaPolynomial ℝ lam ⌊q i⌋₊).natDegree
      (∑ᶠ q ∈ P.latticePoints, ∏ i,
        deformedNarayanaPolynomial ℝ lam ⌊q i⌋₊).coeff := by
  classical
  rcases hlam.eq_or_lt with rfl | hpos
  · rcases P.latticePoints.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, finsum_mem_empty]
      intro i j k hij hjk hkd hi hk
      simp at hi
    obtain ⟨S, hS⟩ := exists_nat_coordinate_sum hP.1 hne
    exact noInternalZeros_of_ultra
      (Polynomial.isUltraLogConcave_finsum_latticePoints_prod_deformedNarayanaPolynomial_zero
        hP hne hS)
  · obtain ⟨n, hn, π, hπ, rfl, hlat⟩ := hreal r hr P hP
    have hinj : Set.InjOn (fun (q : Fin (π.numDescents + 1) → ℕ) i => (q i : ℝ))
        π.validCompositions := fun q _ q' _ h => _root_.funext fun i => by
          simpa using congrFun h i
    rw [hlat, finsum_mem_image (by simpa using hinj), finsum_mem_coe_finset]
    simp only [Fin.cast_eq_self, Nat.floor_natCast]
    exact noInternalZeros_valid_of_fiber hfert hn hπ hpos

/-- Restricted noncrossing deformed sums also have interval support. -/
theorem noInternalZeros_restricted_deformed
    (hKr : Finpartition.KrewerasBlockSizeCount)
    (hreal : IntegralBinaryNestohedronRealization)
    (hfert : RefinedFertilityFormula)
    {n k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hnak : a * k ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HasNoInternalZeros
      (restrictedNoncrossingDeformedNarayanaPoly ℝ lam (Finset.Icc 1 n) a k).natDegree
      (restrictedNoncrossingDeformedNarayanaPoly ℝ lam (Finset.Icc 1 n) a k).coeff := by
  rw [restrictedNoncrossingDeformedNarayanaPoly_eq_sum_antidiagonalTuple hKr n k a ha lam]
  apply noInternalZeros_C_mul (by positivity)
  have hS := noInternalZeros_deformed_sum hreal hfert hlam hk
    (isIntegralBinaryNestohedron_image_smul_coordSimplex_univ hk (a := (a : ℤ))
      (by exact_mod_cast ha) (n - a * k))
  rw [translated_simplex_latticePoints_eq_image hk hnak, finsum_mem_image,
    finsum_mem_coe_finset] at hS
  · simpa using hS
  · exact fun p _ q _ h => _root_.funext fun i => by exact_mod_cast congrFun h i

end AxiomII.WeightedNarayana
