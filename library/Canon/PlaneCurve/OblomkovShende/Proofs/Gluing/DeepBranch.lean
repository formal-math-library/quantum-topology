/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Ideals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div

/-!
# The branch `x = y ^ N`

In `ℂ[[x]][y]` the branch `y ^ N - x` is read by `x ↦ T ^ N`, `y ↦ T`.  A monic `W` that is `y ^ n`
at `x = 0`, with `n < N`, meets it with multiplicity `n`, and the top coefficient at `x = 0` of a
remainder modulo `W` is the coefficient of `T ^ (n - 1)` of the restriction.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.branchRes`: the restriction to the branch.
* `SkeinStructure.PlaneCurve.Gluing.deepBranch`: the data of the union with `W`.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.coeff_branchRes_eq`: low coefficients of the restriction.
* `SkeinStructure.PlaneCurve.Gluing.pow_sub_mem`: `y ^ n` is `W` modulo `x`.
-/

open Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

/-- The restriction to the branch `x = y ^ N`. -/
def branchRes (N : ℕ) (hN : N ≠ 0) : Polynomial (PowerSeries ℂ) →ₐ[ℂ] PowerSeries ℂ :=
  { Polynomial.eval₂RingHom (PowerSeries.expand N hN).toRingHom PowerSeries.X with
    commutes' := fun c => by
      simp [IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) (Polynomial (PowerSeries ℂ)),
        PowerSeries.expand_C] }

variable {N : ℕ} {hN : N ≠ 0}

/-- A series in `x` restricts to the series at `T ^ N`. -/
theorem branchRes_C (c : PowerSeries ℂ) : branchRes N hN (C c) = PowerSeries.expand N hN c :=
  eval₂_C _ _

/-- The variable `y` restricts to `T`. -/
theorem branchRes_X : branchRes N hN X = PowerSeries.X :=
  eval₂_X _ _

/-- The variable `x` restricts to `T ^ N`. -/
theorem branchRes_C_X : branchRes N hN (C PowerSeries.X) = PowerSeries.X ^ N := by
  rw [branchRes_C, PowerSeries.expand_X]

/-- The coefficients of the restriction of a polynomial of degree less than `N`. -/
theorem coeff_branchRes {r : Polynomial (PowerSeries ℂ)} (hr : r.degree < N) (s : ℕ) :
    PowerSeries.coeff s (branchRes N hN r) = PowerSeries.coeff (s / N) (r.coeff (s % N)) := by
  have e : branchRes N hN r =
      ∑ i ∈ Finset.range N, PowerSeries.expand N hN (r.coeff i) * PowerSeries.X ^ i := by
    conv_lhs => rw [r.as_sum_range' N (by
      rcases eq_or_ne r 0 with rfl | h
      · simpa using Nat.pos_of_ne_zero hN
      · exact (natDegree_lt_iff_degree_lt h).2 hr)]
    simp [map_sum, ← C_mul_X_pow_eq_monomial, branchRes_C, branchRes_X]
  rw [e, map_sum, Finset.sum_eq_single (s % N)]
  · rw [PowerSeries.coeff_mul_X_pow', if_pos (Nat.mod_le _ _), PowerSeries.coeff_expand,
      if_pos (Nat.dvd_sub_mod s), ← Nat.div_eq_sub_mod_div]
  · intro i hi hne
    rw [PowerSeries.coeff_mul_X_pow']
    split
    · next his =>
      rw [PowerSeries.coeff_expand, if_neg]
      intro hdvd
      have h := (Nat.modEq_iff_dvd' his).2 hdvd
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)] at h
      exact hne h
    · rfl
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt s (Nat.pos_of_ne_zero hN))) h

/-- The equation of the branch. -/
def branchEq (N : ℕ) : Polynomial (PowerSeries ℂ) := X ^ N - C PowerSeries.X

/-- The equation of the branch is monic. -/
theorem monic_branchEq (hN : N ≠ 0) : (branchEq N).Monic := monic_X_pow_sub_C _ hN

/-- The branch has degree `N`. -/
theorem natDegree_branchEq (N : ℕ) : (branchEq N).natDegree = N := natDegree_X_pow_sub_C

/-- The equation of the branch restricts to zero. -/
theorem branchRes_branchEq : branchRes N hN (branchEq N) = 0 := by
  rw [branchEq, map_sub, map_pow, branchRes_X, branchRes_C_X, sub_self]

/-- The kernel of the restriction is the equation of the branch. -/
theorem branchRes_eq_zero_iff (a : Polynomial (PowerSeries ℂ)) :
    branchRes N hN a = 0 ↔ branchEq N ∣ a := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => by rw [hc, map_mul, branchRes_branchEq, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd (monic_branchEq hN)]
  have hdeg : (a %ₘ branchEq N).degree < N := by
    refine (degree_modByMonic_lt a (monic_branchEq hN)).trans_le ?_
    rw [degree_eq_natDegree (monic_branchEq hN).ne_zero, natDegree_branchEq]
  have h0 : branchRes N hN (a %ₘ branchEq N) = 0 := by
    rw [← h]
    conv_rhs => rw [← modByMonic_add_div a (branchEq N)]
    rw [map_add, map_mul, branchRes_branchEq, zero_mul, add_zero]
  ext i m
  by_cases hi : i < N
  · have h1 := coeff_branchRes (hN := hN) hdeg (N * m + i)
    rw [h0, map_zero, Nat.mul_add_div (Nat.pos_of_ne_zero hN), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at h1
    simpa using h1.symm
  · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast not_lt.1 hi))]
    simp

/-- The restriction to the branch is surjective. -/
theorem branchRes_surjective : Function.Surjective (branchRes N hN) := fun g => by
  refine ⟨∑ i : Fin N, C (PowerSeries.mk fun m => PowerSeries.coeff (N * m + i) g) * X ^ (i : ℕ),
    PowerSeries.ext fun s => ?_⟩
  rw [coeff_branchRes (degree_sum_fin_lt _), finsetSum_coeff,
    Finset.sum_eq_single ⟨s % N, Nat.mod_lt s (Nat.pos_of_ne_zero hN)⟩
      (fun i _ hi => by rw [coeff_C_mul_X_pow, if_neg fun h => hi (Fin.ext h.symm)]) (by simp),
    coeff_C_mul_X_pow, if_pos rfl, PowerSeries.coeff_mk, Nat.div_add_mod]

variable {W : Polynomial (PowerSeries ℂ)} {n : ℕ}

/-- A polynomial that is `y ^ n` at `x = 0` differs from it by a multiple of `x`. -/
theorem pow_sub_mem (hW0 : W.map PowerSeries.constantCoeff = X ^ n) :
    ∃ W' : Polynomial (PowerSeries ℂ), W = X ^ n + C PowerSeries.X * W' := by
  have hdvd : C (PowerSeries.X : PowerSeries ℂ) ∣ W - X ^ n :=
    (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [PowerSeries.X_dvd_iff, ← coeff_map, Polynomial.map_sub, hW0, Polynomial.map_pow, map_X,
        sub_self, coeff_zero]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by rw [← hc, add_sub_cancel]⟩

/-- The restriction of `W` is `T ^ n` times a unit. -/
theorem exists_branchRes_eq (hW0 : W.map PowerSeries.constantCoeff = X ^ n) (hn : n < N) :
    ∃ v : (PowerSeries ℂ)ˣ, branchRes N hN W = PowerSeries.X ^ n * (v : PowerSeries ℂ) := by
  obtain ⟨W', hW'⟩ := pow_sub_mem hW0
  have hu : IsUnit (1 + PowerSeries.X ^ (N - n) * branchRes N hN W') := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [zero_pow (show N - n ≠ 0 by omega)]
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, hW', map_add, map_pow, map_mul, branchRes_X, branchRes_C_X, mul_add,
    mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn.le]

/-- The union of `W` with the branch `x = y ^ N`. -/
def deepBranch (N : ℕ) (hW : W.Monic) (hW0 : W.map PowerSeries.constantCoeff = X ^ n)
    (hn : n < N) : Branch ℂ (Polynomial (PowerSeries ℂ)) where
  res := branchRes N (by omega)
  x := C PowerSeries.X
  y := X
  p := W
  b := branchEq N
  n := n
  N := N
  u := 1
  v := (exists_branchRes_eq hW0 hn).choose
  res_surjective := branchRes_surjective
  res_eq_zero := branchRes_eq_zero_iff
  res_y := branchRes_X
  res_x := by rw [branchRes_C_X, Units.val_one, mul_one]
  res_p := (exists_branchRes_eq hW0 hn).choose_spec
  regular a h := by
    rw [← modByMonic_eq_zero_iff_dvd hW] at h ⊢
    rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_zero] at h
    exact h.resolve_left PowerSeries.X_ne_zero

/-- The degree is read off the reduction at `x = 0`. -/
theorem natDegree_eq_of_map (hW : W.Monic) (hW0 : W.map PowerSeries.constantCoeff = X ^ n) :
    W.natDegree = n := by
  rw [← hW.natDegree_map PowerSeries.constantCoeff, hW0, natDegree_X_pow]

/-- Below `T ^ n` the restriction is read by the remainder modulo `W` at `x = 0`. -/
theorem coeff_branchRes_eq (hW : W.Monic) (hW0 : W.map PowerSeries.constantCoeff = X ^ n)
    (hn : n < N) (a : Polynomial (PowerSeries ℂ)) {s : ℕ} (hs : s < n) :
    PowerSeries.coeff s (branchRes N hN a) = PowerSeries.constantCoeff ((a %ₘ W).coeff s) := by
  obtain ⟨v, hv⟩ := exists_branchRes_eq (hN := hN) hW0 hn
  have hdeg : (a %ₘ W).degree < (N : ℕ) := by
    refine (degree_modByMonic_lt a hW).trans_le ?_
    rw [degree_eq_natDegree hW.ne_zero, natDegree_eq_of_map hW hW0]
    exact_mod_cast hn.le
  have h0 : PowerSeries.coeff s (PowerSeries.X ^ n * (v : PowerSeries ℂ) *
      branchRes N hN (a /ₘ W)) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  conv_lhs => rw [← modByMonic_add_div a W]
  rw [map_add, map_mul, hv, map_add, h0, add_zero, coeff_branchRes hdeg,
    Nat.div_eq_of_lt (hs.trans hn), Nat.mod_eq_of_lt (hs.trans hn),
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

end SkeinStructure.PlaneCurve.Gluing

end
