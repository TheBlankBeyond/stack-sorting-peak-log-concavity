/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/StackSorting/Peaks.lean
  LogNarayana/StackSorting/FiberMatroid/Basic.lean
-/

import LogNarayana.StackSorting.AdoptableForest.Basic
import LogNarayana.Polynomial.LogConcave.Defs

/-!
# The matching-count / fiber-polynomial bridge

The official fiber matching polynomial is indexed by a finite set of matchings.
Here we expose its coefficients as the natural-number cardinalities of the
corresponding admissible matchings in the adoptable forest.
-/

open Polynomial

namespace AxiomII

/-- All admissible matchings for a finite forest, as an explicit finite set. -/
noncomputable def admissibleMatchings (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ) :
    Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).powerset).filter
    (IsAdmissibleMatching N par L)

/-- The number of admissible matchings with exactly `k` pairs. -/
noncomputable def admissibleCount (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ)
    (k : ℕ) : ℕ := by
  classical
  exact ((admissibleMatchings N par L).filter (fun M => M.card = k)).card

@[simp] theorem mem_admissibleMatchings {N : ℕ} {par : ℕ → Option ℕ}
    {L : Finset ℕ} {M : Finset (ℕ × ℕ)} :
    M ∈ admissibleMatchings N par L ↔ IsAdmissibleMatching N par L M := by
  classical
  simp only [admissibleMatchings, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro p hp
    have hM := h.isNoncrossingPartialMatching
    have := hM.one_le_fst p hp
    have := hM.fst_lt_snd p hp
    have := hM.snd_le p hp
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega

/-- The upstream polynomial coefficient counts its matching fiber at that size. -/
theorem coeff_fiberMatchingPolynomial_count (R : Type*) [CommSemiring R]
    (π : List ℕ) (k : ℕ) :
    (π.fiberMatchingPolynomial R).coeff k =
      (((List.fiberMatchings_finite π).toFinset.filter (fun M => M.card = k)).card : R) := by
  classical
  rw [List.fiberMatchingPolynomial,
    finsum_mem_eq_finite_toFinset_sum _ (List.fiberMatchings_finite π), finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext M
  simp [eq_comm]

/-- For permutation words, fiber polynomial coefficients are the counts of the
admissible matchings in the official adoptable forest. -/
theorem coeff_fiberMatchingPolynomial_admissibleCount (R : Type*) [CommSemiring R]
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) (k : ℕ) :
    (π.fiberMatchingPolynomial R).coeff k =
      (admissibleCount (n - 1) π.adoptableForest π.descentSet k : R) := by
  classical
  rw [coeff_fiberMatchingPolynomial_count]
  unfold admissibleCount
  congr 2
  ext M
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_admissibleMatchings]
  rw [List.fiberMatchings_eq_setOf_isAdmissibleMatching hπ]
  rfl

/-- The coefficientwise count inequalities imply the upstream polynomial's
log-concavity, including coefficient nonnegativity. -/
theorem fiberMatchingPolynomial_isLogConcave_of_admissibleCount
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n)
    (hcount : ∀ k,
      admissibleCount (n - 1) π.adoptableForest π.descentSet k *
        admissibleCount (n - 1) π.adoptableForest π.descentSet (k + 2) ≤
      admissibleCount (n - 1) π.adoptableForest π.descentSet (k + 1) ^ 2) :
    (π.fiberMatchingPolynomial ℝ).IsLogConcave := by
  constructor
  · intro k
    rw [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
    exact Nat.cast_nonneg _
  · intro k
    simp only [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
    exact_mod_cast hcount k

/-- General bridge for any independently defined counting sequence known to
count the admissible matchings. -/
theorem fiberMatchingPolynomial_isLogConcave_of_count
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) (c : ℕ → ℕ)
    (hc : ∀ k, c k = admissibleCount (n - 1) π.adoptableForest π.descentSet k)
    (hlog : ∀ k, c k * c (k + 2) ≤ c (k + 1) ^ 2) :
    (π.fiberMatchingPolynomial ℝ).IsLogConcave := by
  apply fiberMatchingPolynomial_isLogConcave_of_admissibleCount hπ
  intro k
  simpa only [← hc] using hlog k

/-- A strengthened count inequality transfers coefficientwise at any positive
separation `j`. The assumption `j ≤ k` means the lower index `k - j` is a
natural index; a negative lower index can be interpreted as zero separately. -/
theorem coeff_strong_of_admissibleCount
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n)
    (hstrong : ∀ k j, j ≤ k → 0 < j →
      admissibleCount (n - 1) π.adoptableForest π.descentSet (k - j) *
        admissibleCount (n - 1) π.adoptableForest π.descentSet (k + j) +
        admissibleCount (n - 1) π.adoptableForest π.descentSet k ≤
      admissibleCount (n - 1) π.adoptableForest π.descentSet k ^ 2) :
    ∀ k j, j ≤ k → 0 < j →
      (π.fiberMatchingPolynomial ℝ).coeff (k - j) *
        (π.fiberMatchingPolynomial ℝ).coeff (k + j) +
        (π.fiberMatchingPolynomial ℝ).coeff k ≤
      (π.fiberMatchingPolynomial ℝ).coeff k ^ 2 := by
  intro k j hj hjpos
  simp only [coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
  exact_mod_cast hstrong k j hj hjpos

/-- The same coefficient inequality with the usual zero convention for a
negative lower index. -/
theorem coeff_strong_zero_extend_of_admissibleCount
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n)
    (hstrong : ∀ k j, j ≤ k → 0 < j →
      admissibleCount (n - 1) π.adoptableForest π.descentSet (k - j) *
        admissibleCount (n - 1) π.adoptableForest π.descentSet (k + j) +
        admissibleCount (n - 1) π.adoptableForest π.descentSet k ≤
      admissibleCount (n - 1) π.adoptableForest π.descentSet k ^ 2) :
    ∀ k j, 0 < j →
      (if j ≤ k then (π.fiberMatchingPolynomial ℝ).coeff (k - j) else 0) *
        (π.fiberMatchingPolynomial ℝ).coeff (k + j) +
        (π.fiberMatchingPolynomial ℝ).coeff k ≤
      (π.fiberMatchingPolynomial ℝ).coeff k ^ 2 := by
  intro k j hjpos
  by_cases hj : j ≤ k
  · simp only [ite_eq_left hj]
    exact coeff_strong_of_admissibleCount hπ hstrong k j hj hjpos
  · simp only [ite_eq_right hj, zero_mul, zero_add,
      coeff_fiberMatchingPolynomial_admissibleCount ℝ hπ]
    have hnat : admissibleCount (n - 1) π.adoptableForest π.descentSet k ≤
        admissibleCount (n - 1) π.adoptableForest π.descentSet k ^ 2 := by
      nlinarith
    exact_mod_cast hnat

/-- A forest-level count theorem supplies the polynomial result for every
permutation through its adoptable forest. -/
theorem fiberMatchingPolynomial_isLogConcave_of_forestCounts
    (hforests : ∀ (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ),
      IsPostorderForest N par → L ⊆ Finset.Icc 1 N →
      (∀ v ∈ L, IsLeaf par v) → ∀ k,
      admissibleCount N par L k * admissibleCount N par L (k + 2) ≤
        admissibleCount N par L (k + 1) ^ 2)
    {n : ℕ} {π : List ℕ} (hπ : π ∈ permWords n) :
    (π.fiberMatchingPolynomial ℝ).IsLogConcave := by
  apply fiberMatchingPolynomial_isLogConcave_of_admissibleCount hπ
  apply hforests (n - 1) π.adoptableForest π.descentSet
  · simpa only [hπ.2.1] using List.isPostorderForest_adoptableForest π
  · intro v hv
    simp only [List.descentSet, Finset.mem_filter, Finset.mem_Ico] at hv
    simp only [Finset.mem_Icc]
    have hlen := hπ.2.1
    omega
  · intro v hv
    exact List.isLeaf_adoptableForest_of_mem_descentSet π hv

end AxiomII
