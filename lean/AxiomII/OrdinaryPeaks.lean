/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified by The Blank Beyond: this file includes adapted proof material from
the following upstream LogNarayana file(s), together with new proofs:
  LogNarayana/Noncrossing/RestrictedRefinement/Basic.lean
-/

import LogNarayana.StackSorting.FurtherDirections.Basic

/-!
# Ordinary peak polynomial

The ordinary peak polynomial of a stack-sorting fiber is a positive geometric
rescaling of its matching polynomial. This module records that consequence
conditionally on log-concavity of the matching polynomial.
-/

open Polynomial

namespace AxiomII

/-- Substituting `b X` preserves log-concavity for nonnegative `b`. -/
theorem isLogConcave_comp_C_mul_X {f : ℝ[X]} {b : ℝ}
    (hb : 0 ≤ b) (hf : f.IsLogConcave) :
    (f.comp (C b * X)).IsLogConcave := by
  constructor
  · intro k
    simp only [comp_C_mul_X_coeff]
    exact mul_nonneg (hf.1 k) (pow_nonneg hb k)
  · intro k
    simp only [comp_C_mul_X_coeff]
    have hpow : b ^ k * b ^ (k + 2) = (b ^ (k + 1)) ^ 2 := by
      simp only [pow_succ]
      ring
    calc
      (f.coeff k * b ^ k) * (f.coeff (k + 2) * b ^ (k + 2)) =
          (f.coeff k * f.coeff (k + 2)) * (b ^ k * b ^ (k + 2)) := by ring
      _ ≤ f.coeff (k + 1) ^ 2 * (b ^ k * b ^ (k + 2)) :=
        mul_le_mul_of_nonneg_right (hf.2 k)
          (mul_nonneg (pow_nonneg hb k) (pow_nonneg hb (k + 2)))
      _ = (f.coeff (k + 1) * b ^ (k + 1)) ^ 2 := by rw [hpow]; ring

/-- Multiplication by a nonnegative scalar preserves log-concavity. -/
theorem isLogConcave_C_mul {f : ℝ[X]} {c : ℝ} (hc : 0 ≤ c)
    (hf : f.IsLogConcave) : (C c * f).IsLogConcave := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [coeff_C_mul]
  · exact mul_nonneg hc (hf.1 j)
  · nlinarith [mul_le_mul_of_nonneg_left (hf.2 j) (mul_nonneg hc hc)]

/-- If the matching polynomial is log-concave, so is the ordinary peak
polynomial of its stack-sorting fiber. -/
theorem ordinary_peak_isLogConcave_of_gamma {n : ℕ} (hn : 1 ≤ n) {π : List ℕ}
    (hπ : π ∈ permWords n) (hgamma : (π.fiberMatchingPolynomial ℝ).IsLogConcave) :
    (∑ σ ∈ List.stackFiber π, (X : ℝ[X]) ^ σ.peakCount).IsLogConcave := by
  rw [List.sum_stackFiber_X_pow_peakCount hn hπ]
  have hs : (2 : ℝ[X]) ^ (n - 1) = C ((2 : ℝ) ^ (n - 1)) := by rw [map_pow, map_ofNat]
  rw [hs]
  exact isLogConcave_C_mul (by positivity)
    (isLogConcave_comp_C_mul_X (by positivity) hgamma)

end AxiomII
