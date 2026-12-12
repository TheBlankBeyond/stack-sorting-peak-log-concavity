/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/Nestohedron/QuadraticReplacement/Basic.lean
  LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean
-/

import LogNarayana.Nestohedron.QuadraticReplacement.Basic
import LogNarayana.Noncrossing.RestrictedRefinement.Basic

/-!
Conditional transfer from peak-weighted fiber log-concavity to deformed
Narayana sums.  The two cited fertility and realization statements remain
explicit hypotheses; no Lorentzian closure hypothesis is needed.
-/

namespace AxiomII.WeightedNarayana

open Polynomial Finset
open scoped BigOperators

/-- The algebraic weighted fertility identity, with no division by lambda. -/
theorem weighted_valid_composition_identity
    (hfert : RefinedFertilityFormula) {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) (lam : ℝ) :
    C (lam ^ π.numDescents) *
        (∑ q ∈ π.validCompositions,
          ∏ i : Fin (π.numDescents + 1), deformedNarayanaPolynomial ℝ lam (q i)) =
      MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
        (List.fiberPeakPolynomial ℝ lam π) * X := by
  have hH : List.fiberPeakPolynomial ℝ lam π =
      ((MvPolynomial.C lam * MvPolynomial.X 0 * MvPolynomial.X 1) ^ π.numDescents *
        ∑ q ∈ π.validCompositions,
          ∏ i : Fin (π.numDescents + 1), MvPolynomial.aeval
            ![MvPolynomial.X 0 + MvPolynomial.X 1,
              MvPolynomial.C lam * MvPolynomial.X 0 * MvPolynomial.X 1]
            (narayanaQ ℝ (q i - 1))) := by
    rw [List.fiberPeakPolynomial_eq_finsum_fiberMatchings ℝ hn hπ lam,
      List.finsum_fiberMatchings_eq_sum_validCompositions hfert hn hπ]
  have hcomp : ∀ Q : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X]) (MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.X 1,
          MvPolynomial.C lam * MvPolynomial.X 0 * MvPolynomial.X 1] Q) =
        MvPolynomial.aeval ![1 + X, C lam * X] Q := fun Q => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp [add_comm]
  rw [hH]
  simp only [map_mul, map_pow, map_sum, map_prod, hcomp, deformedNarayanaPolynomial,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Polynomial.algebraMap_eq, ← Finset.mul_sum]
  rw [mul_pow, ← C_pow, pow_succ]
  ring

/-- Multiplication by X preserves ordinary log-concavity. -/
theorem logConcave_mul_X {f : ℝ[X]} (hf : f.IsLogConcave) : (f * X).IsLogConcave := by
  constructor
  · intro j
    cases j with
    | zero => simp
    | succ j => simpa [coeff_mul_X] using hf.1 j
  · intro j
    cases j with
    | zero => simp [coeff_mul_X, sq_nonneg]
    | succ j => simpa [coeff_mul_X, Nat.add_assoc] using hf.2 j

/-- Multiplication by a nonnegative scalar preserves ordinary log-concavity. -/
theorem logConcave_C_mul {f : ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (hf : f.IsLogConcave) :
    (C c * f).IsLogConcave := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [coeff_C_mul]
  · exact mul_nonneg hc (hf.1 j)
  · nlinarith [mul_le_mul_of_nonneg_left (hf.2 j) (mul_nonneg hc hc)]

/-- Positive-lambda transfer for the valid compositions of one permutation. -/
theorem logConcave_valid_compositions_of_fiber
    (hfert : RefinedFertilityFormula) {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) {lam : ℝ} (hlam : 0 < lam)
    (hfiber : (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
      (List.fiberPeakPolynomial ℝ lam π)).IsLogConcave) :
    (∑ q ∈ π.validCompositions,
      ∏ i : Fin (π.numDescents + 1), deformedNarayanaPolynomial ℝ lam (q i)).IsLogConcave := by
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
  exact logConcave_C_mul (by positivity) (logConcave_mul_X hfiber)

/-- The positive-lambda nestohedron transfer, with only the cited realization
and fertility identities and the fiber statement assumed. -/
theorem logConcave_deformed_sum_pos_of_fiber
    (hreal : IntegralBinaryNestohedronRealization)
    (hfert : RefinedFertilityFormula)
    {lam : ℝ} (hlam : 0 < lam)
    (hfiber : ∀ (n : ℕ), 1 ≤ n → ∀ π ∈ permWords n,
      (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
        (List.fiberPeakPolynomial ℝ lam π)).IsLogConcave)
    {r : ℕ} (hr : 1 ≤ r) {P : Set (Fin r → ℝ)}
    (hP : IsIntegralBinaryNestohedron ℝ P) :
    (∑ᶠ q ∈ P.latticePoints, ∏ i,
      deformedNarayanaPolynomial ℝ lam ⌊q i⌋₊).IsLogConcave := by
  classical
  obtain ⟨n, hn, π, hπ, rfl, hlat⟩ := hreal r hr P hP
  have hinj : Set.InjOn (fun (q : Fin (π.numDescents + 1) → ℕ) i => (q i : ℝ))
      π.validCompositions := fun q _ q' _ h => _root_.funext fun i => by
        simpa using congrFun h i
  rw [hlat, finsum_mem_image (by simpa using hinj), finsum_mem_coe_finset]
  simp only [Fin.cast_eq_self, Nat.floor_natCast]
  exact logConcave_valid_compositions_of_fiber hfert hn hπ hlam (hfiber n hn π hπ)

/-- A nonempty lattice set supplies a natural common coordinate sum. -/
theorem exists_nat_coordinate_sum {α : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrder α] {P : Set (α → ℝ)} (hP : IsBinaryNestohedron ℝ P)
    (hne : P.latticePoints.Nonempty) : ∃ S : ℕ, ∀ v ∈ P, ∑ i, v i = S := by
  obtain ⟨𝓑, h𝓑, c, hc, rfl⟩ := hP
  obtain ⟨q₀, hq₀P, hq₀Z⟩ := hne
  have hfloor (i : α) : (⌊q₀ i⌋₊ : ℝ) = q₀ i := by
    obtain ⟨z, hz⟩ := hq₀Z i
    have hpos := pos_of_mem_nestohedron h𝓑 hc hq₀P i
    rw [← hz] at hpos ⊢
    lift z to ℕ using by exact_mod_cast hpos.le
    simp
  refine ⟨∑ i, ⌊q₀ i⌋₊, fun v hv => ?_⟩
  rw [sum_eq_sum_of_mem_nestohedron hv, ← sum_eq_sum_of_mem_nestohedron hq₀P]
  push_cast
  simp [hfloor]

/-- Corollary 4.7 ordinary log-concavity for all nonnegative lambda, reduced to
peak-weighted fiber log-concavity. The realization and fertility identities
are cited hypotheses, and the lambda-zero case uses the existing zero theorem. -/
theorem logConcave_deformed_sum_of_fiber
    (hreal : IntegralBinaryNestohedronRealization)
    (hfert : RefinedFertilityFormula)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfiber : ∀ (n : ℕ), 1 ≤ n → ∀ π ∈ permWords n,
      (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
        (List.fiberPeakPolynomial ℝ lam π)).IsLogConcave)
    {r : ℕ} (hr : 1 ≤ r) {P : Set (Fin r → ℝ)}
    (hP : IsIntegralBinaryNestohedron ℝ P) :
    (∑ᶠ q ∈ P.latticePoints, ∏ i,
      deformedNarayanaPolynomial ℝ lam ⌊q i⌋₊).IsLogConcave := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rcases P.latticePoints.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, finsum_mem_empty]
      exact ⟨fun j => by simp, fun j => by simp⟩
    obtain ⟨S, hS⟩ := exists_nat_coordinate_sum hP.1 hne
    exact (Polynomial.isUltraLogConcave_finsum_latticePoints_prod_deformedNarayanaPolynomial_zero
      hP hne hS).isLogConcave
  · exact logConcave_deformed_sum_pos_of_fiber hreal hfert hpos hfiber hr hP

/-- Lattice points of the translated simplex, expressed as positive compositions. -/
theorem translated_simplex_latticePoints_eq_image {n k a : ℕ} (hk : 1 ≤ k)
    (hnak : a * k ≤ n) :
    Set.latticePoints ((fun y : Fin k → ℝ =>
        ((a : ℤ) : ℝ) • (1 : Fin k → ℝ) + ((n - a * k : ℕ) : ℝ) • y) ''
        coordSimplex ℝ (Set.univ : Set (Fin k))) =
      (fun q : Fin k → ℕ => fun i => (q i : ℝ)) ''
        ↑((Finset.Nat.antidiagonalTuple k n).filter (fun q => ∀ i, a ≤ q i)) := by
  rw [latticePoints_image_smul_coordSimplex_univ hk]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨q, ⟨hqa, hqs⟩, rfl⟩
    have hq0 : ∀ i, 0 ≤ q i := fun i => (Int.natCast_nonneg a).trans (hqa i)
    refine ⟨fun i => (q i).toNat, ⟨?_, fun i => (Int.le_toNat (hq0 i)).2 (hqa i)⟩,
      funext fun i => by exact_mod_cast Int.toNat_of_nonneg (hq0 i)⟩
    zify [hnak] at hqs ⊢
    simp only [Int.toNat_of_nonneg (hq0 _)]
    omega
  · rintro ⟨q, ⟨hqs, hqa⟩, rfl⟩
    refine ⟨fun i => (q i : ℤ), ⟨fun i => Int.ofNat_le.2 (hqa i), ?_⟩, by simp⟩
    push_cast [hnak]
    rw [← Nat.cast_sum, hqs]
    ring

/-- Conditional extension of the restricted noncrossing deformed sum to all
nonnegative lambda, via its public composition-sum identity. -/
theorem logConcave_restricted_deformed_of_fiber
    (hKr : Finpartition.KrewerasBlockSizeCount)
    (hreal : IntegralBinaryNestohedronRealization)
    (hfert : RefinedFertilityFormula)
    {n k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hnak : a * k ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfiber : ∀ (m : ℕ), 1 ≤ m → ∀ π ∈ permWords m,
      (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])
        (List.fiberPeakPolynomial ℝ lam π)).IsLogConcave) :
    (restrictedNoncrossingDeformedNarayanaPoly ℝ lam (Finset.Icc 1 n) a k).IsLogConcave := by
  rw [restrictedNoncrossingDeformedNarayanaPoly_eq_sum_antidiagonalTuple hKr n k a ha lam]
  refine logConcave_C_mul (by positivity) ?_
  have hS := logConcave_deformed_sum_of_fiber hreal hfert hlam hfiber hk
    (isIntegralBinaryNestohedron_image_smul_coordSimplex_univ hk (a := (a : ℤ))
      (by exact_mod_cast ha) (n - a * k))
  rw [translated_simplex_latticePoints_eq_image hk hnak, finsum_mem_image,
    finsum_mem_coe_finset] at hS
  · simpa using hS
  · exact fun p _ q _ h => _root_.funext fun i => by exact_mod_cast congrFun h i

end AxiomII.WeightedNarayana
