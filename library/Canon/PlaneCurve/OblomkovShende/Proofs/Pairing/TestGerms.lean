/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.Twist
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.XExpansion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.CrossedStaircase
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.LinearPower
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Product
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.IdealCoordinates
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.Invariance
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RotateSeries
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The pairing at the test germs

A product of powers of lines `y = c x`, `c ≠ 0`, beside a staircase becomes, with the axes
exchanged, the twist of a product with the crossed staircase.  So its evaluated series is the
twist of the complete functions of the exponents times the series of the crossed staircase.

## Main results

* `SkeinStructure.PlaneCurve.symSeries_prod_linear_pow`: lines with distinct constant roots.
* `SkeinStructure.PlaneCurve.symSeries_prod_line_pow`: lines through the origin.
* `SkeinStructure.PlaneCurve.evalSeries_symSeries_lines_mul_staircase`: the pairing at test germs.
-/

open Polynomial
open SkeinStructure.PlaneGerm (xSeries toSeries xVar)
open SymmetricFunction (complete)

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

/-- The exchange of the axes. -/
private theorem exists_algEquiv_exchange :
    ∃ ρ : convergentSeries ≃ₐ[ℂ] convergentSeries,
      ρ (_root_.PlaneCurve.X 0) = _root_.PlaneCurve.X 1 ∧
      ρ (_root_.PlaneCurve.X 1) = _root_.PlaneCurve.X 0 := by
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_rotate (w := ((1 : ℂ), (0 : ℂ))) (by simp)
  refine ⟨ρ, ?_, ?_⟩ <;>
  · refine germHom_injective ?_
    rw [germHom_apply, germHom_apply]
    refine Filter.Germ.coe_eq.2 ((hρ _).1.trans (Filter.Eventually.of_forall fun p => ?_))
    simp [germFun_X, rotate_apply]

/-- A product of a list of monic polynomials is monic. -/
private theorem monic_list_prod {R : Type*} [CommRing R] {β : Type*} (l : List β)
    (f : β → Polynomial R) (h : ∀ b ∈ l, (f b).Monic) : (l.map f).prod.Monic := by
  simpa using monic_multiset_prod_of_monic (l : Multiset β) f h

/-- A product of powers of the variable. -/
private theorem prod_map_X_pow (l : List ℕ) :
    (l.map fun N => (Polynomial.X : Polynomial ℂ) ^ N).prod = Polynomial.X ^ l.sum := by
  induction l with
  | nil => simp
  | cons N l ih => simp [ih, pow_add]

/-- The twist of a line. -/
private theorem twistPoly_X_sub_C (s : PowerSeries ℂ) :
    twistPoly (X - C s) = X - C (s * PowerSeries.X) := by
  rw [twistPoly, X_sub_C_scaleRoots, mul_comm]

/-- The twist of constant roots gives lines. -/
private theorem twistPoly_prod_linear_pow (U : Finset ℂ) (r : ℂ → ℂ) (k : ℂ → ℕ) :
    twistPoly (∏ c ∈ U, (X - C (PowerSeries.C (r c))) ^ k c) =
      ∏ c ∈ U, (X - C (PowerSeries.C (r c) * PowerSeries.X)) ^ k c := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [twistPoly, one_scaleRoots]
  | @insert c U hc ih =>
    rw [Finset.prod_insert hc, Finset.prod_insert hc, twistPoly, mul_scaleRoots_of_noZeroDivisors,
      ← twistPoly, ← twistPoly, ih]
    congr 1
    generalize k c = j
    induction j with
    | zero => simp [twistPoly, one_scaleRoots]
    | succ j ih' => rw [pow_succ, twistPoly, mul_scaleRoots_of_noZeroDivisors, ← twistPoly,
        ← twistPoly, ih', twistPoly_X_sub_C, ← pow_succ]

/-- A product of powers of lines with distinct constant roots gives the complete functions. -/
theorem symSeries_prod_linear_pow {α : Type} (T : Finset α) (r : α → ℂ) (hr : Set.InjOn r T)
    (k : α → ℕ) :
    symSeries (∏ i ∈ T, (X - C (PowerSeries.C (r i))) ^ k i) =
      PowerSeries.C (∏ i ∈ T, complete ℤ (k i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [complete] using symSeries_linear_pow 0 0
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, symSeries_mul _ _ ((monic_X_sub_C _).pow _)
      (monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C _).pow _), symSeries_linear_pow,
      ih (hr.mono (Finset.coe_subset.2 (Finset.subset_insert i T))), map_mul]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, PowerSeries.constantCoeff_C]
    refine IsCoprime.prod_right fun j hj => IsCoprime.pow ?_
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2
      fun h => (ne_of_mem_of_not_mem hj hi).symm
        (hr (Finset.mem_insert_self i T) (Finset.mem_insert_of_mem hj) h)))

/-- The series of a product of powers of lines is the twist of the complete functions. -/
theorem symSeries_prod_line_pow (T : Finset ℂ) (k : ℂ → ℕ) :
    symSeries (∏ c ∈ T, (X - C (PowerSeries.C c * PowerSeries.X)) ^ k c) =
      twistSeries (PowerSeries.C (∏ c ∈ T, complete ℤ (k c))) := by
  rw [← twistPoly_prod_linear_pow T (fun c => c) k, twistSeries_symSeries _
    (monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C _).pow _)]
  exact congrArg _ (symSeries_prod_linear_pow T (fun c => c) Function.injective_id.injOn k)

/-- The pairing of a product of powers of lines off the axis with a staircase. -/
theorem evalSeries_symSeries_lines_mul_staircase (T : Finset ℂ) (hT : (0 : ℂ) ∉ T) (k : ℂ → ℕ)
    (Ns : List ℕ) (hN : ∀ N ∈ Ns, 1 < N) :
    evalSeries (symSeries
        ((∏ c ∈ T, (X - C (PowerSeries.C c * PowerSeries.X)) ^ k c) * staircase Ns)) =
      evalSeries (twistSeries (PowerSeries.C (∏ c ∈ T, complete ℤ (k c)) *
        symSeries (crossedStaircase Ns))) := by
  classical
  set A : Polynomial xSeries := ∏ c ∈ T, (X - C (algebraMap ℂ xSeries c * xVar)) ^ k c with hA
  set B : Polynomial xSeries := (Ns.map fun N => (X ^ N - C xVar : Polynomial xSeries)).prod with hB
  set A' : Polynomial xSeries :=
    ∏ c ∈ T, (X - C (algebraMap ℂ xSeries c⁻¹ * xVar) : Polynomial xSeries) ^ k c
    with hA'
  set B' : Polynomial xSeries := (Ns.map fun N => (X - C (xVar ^ N) : Polynomial xSeries)).prod
    with hB'
  set a : Polynomial (PowerSeries ℂ) := ∏ c ∈ T,
    (X - C (PowerSeries.C c⁻¹) : Polynomial (PowerSeries ℂ)) ^ k c with ha
  have hAm : A.Monic := monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C _).pow _
  have hAm' : A'.Monic := monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C _).pow _
  have ham : a.Monic := monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C _).pow _
  have hBm : B.Monic := monic_list_prod _ _ fun N hN' =>
    monic_X_pow_sub_C _ (by have := hN N hN'; omega)
  have hBm' : B'.Monic := monic_list_prod _ _ fun N _ => monic_X_sub_C _
  have hbm : (crossedStaircase Ns).Monic := monic_crossedStaircase Ns
  have hmap : (A * B).map xExpansion =
      (∏ c ∈ T, (X - C (PowerSeries.C c * PowerSeries.X)) ^ k c) * staircase Ns := by
    simp [hA, hB, staircase, Polynomial.map_prod, Polynomial.map_list_prod, xExpansion_xVar,
      xExpansion_algebraMap, Function.comp_def]
  have hmap' : (A' * B').map xExpansion = twistPoly (a * crossedStaircase Ns) := by
    rw [twistPoly, mul_scaleRoots_of_noZeroDivisors, ← twistPoly, ← twistPoly,
      twistPoly_crossedStaircase fun N hN' => (hN N hN').le, ha, twistPoly_prod_linear_pow,
      Polynomial.map_mul, hA', hB', crossedStaircase]
    congr 1
    · simp [Polynomial.map_prod, xExpansion_xVar, xExpansion_algebraMap]
    · simp [Polynomial.map_list_prod, Function.comp_def, xExpansion_xVar]
  have hres : ∀ W : Polynomial xSeries, W.Monic →
      ((W.map xExpansion).map PowerSeries.constantCoeff =
        Polynomial.X ^ ((W.map xExpansion).map PowerSeries.constantCoeff).natDegree) →
      germSeries (toSeries W) = evalSeries (symSeries (W.map xExpansion)) := fun W hW h => by
    refine germSeries_toSeries W hW ?_
    rwa [(hW.map _).natDegree_map, hW.natDegree_map] at h
  have hpure : ∀ {n : ℕ} {W : Polynomial xSeries},
      (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n →
      (W.map xExpansion).map PowerSeries.constantCoeff =
        Polynomial.X ^ ((W.map xExpansion).map PowerSeries.constantCoeff).natDegree :=
    fun h => by rw [h, natDegree_X_pow]
  have h0 : ((A * B).map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (∑ c ∈ T, k c + Ns.sum) := by
    simp [hmap, staircase, Polynomial.map_prod, Polynomial.map_list_prod, Function.comp_def,
      pow_add, Finset.prod_pow_eq_pow_sum, prod_map_X_pow]
  have h0' : ((A' * B').map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (∑ c ∈ T, k c + Ns.length) := by
    simp only [Polynomial.map_mul, hA', hB', Polynomial.map_prod, Polynomial.map_list_prod,
      List.map_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      map_mul, map_pow, xExpansion_xVar, PowerSeries.constantCoeff_X, mul_zero, map_zero,
      sub_zero, Finset.prod_pow_eq_pow_sum, pow_add]
    congr 1
    refine (List.prod_eq_pow_card _ Polynomial.X fun p hp => ?_).trans (by simp)
    obtain ⟨N, hN', rfl⟩ := List.mem_map.1 hp
    have := hN N hN'
    simp [xExpansion_xVar, zero_pow (show N ≠ 0 by omega)]
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_algEquiv_exchange
  have halg : ∀ c : ℂ, toSeries (Polynomial.C (algebraMap ℂ xSeries c * xVar)) =
      algebraMap ℂ convergentSeries c * _root_.PlaneCurve.X 0 := fun c => by
    rw [toSeries, Polynomial.aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
    rfl
  have hassoc : Associated (ρ (toSeries (A * B))) (toSeries (A' * B')) := by
    rw [map_mul, map_mul, map_mul]
    refine Associated.mul_mul ?_ ?_
    · simp only [hA, hA', map_prod, map_pow, map_sub]
      refine Associated.prod _ _ _ fun c hc => Associated.pow_pow ?_
      have hc0 : c ≠ 0 := fun h => hT (h ▸ hc)
      have hX : toSeries (Polynomial.X : Polynomial xSeries) = _root_.PlaneCurve.X 1 := by
        simp [toSeries]
      rw [hX, halg, halg, map_mul, AlgEquiv.commutes, hρ0, hρ1]
      refine ⟨(Units.map (algebraMap ℂ convergentSeries).toMonoidHom
        (Units.mk0 (-c⁻¹) (by simp [hc0]))), ?_⟩
      show _ * algebraMap ℂ convergentSeries (-c⁻¹) = _
      rw [map_neg]
      linear_combination (_root_.PlaneCurve.X 1 : convergentSeries) *
        ((map_mul (algebraMap ℂ convergentSeries) c c⁻¹).symm.trans
          ((congrArg _ (mul_inv_cancel₀ hc0)).trans (map_one _)))
    · simp only [hB, hB', map_list_prod, List.map_map]
      clear hmap hmap' h0 h0' hBm hBm' hbm hB hB' hN
      induction Ns with
      | nil => simp
      | cons N Ns ih =>
        simp only [List.map_cons, List.prod_cons]
        refine Associated.mul_mul ⟨-1, ?_⟩ ih
        have hx : toSeries (Polynomial.C xVar) = _root_.PlaneCurve.X 0 := by
          rw [toSeries, Polynomial.aeval_C]
          rfl
        simp only [Function.comp_apply, map_sub, map_pow, hx]
        simp [toSeries, hρ0, hρ1]
  calc evalSeries (symSeries
        ((∏ c ∈ T, (X - C (PowerSeries.C c * PowerSeries.X)) ^ k c) * staircase Ns))
      = germSeries (toSeries (A * B)) := by
        rw [hres _ (hAm.mul hBm) (hpure h0), hmap]
    _ = germSeries (toSeries (A' * B')) := by
        rw [← germSeries_algEquiv ρ (toSeries (A * B)), germSeries_of_associated hassoc]
    _ = evalSeries (twistSeries (symSeries (a * crossedStaircase Ns))) := by
        rw [hres _ (hAm'.mul hBm') (hpure h0'), hmap', twistSeries_symSeries _ (ham.mul hbm)]
    _ = _ := by
        rw [symSeries_mul a _ ham hbm, ha,
          symSeries_prod_linear_pow T _ inv_injective.injOn k]
        rw [map_constantCoeff_crossedStaircase hN, ha, Polynomial.map_prod]
        refine IsCoprime.prod_left fun c hc => ?_
        simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          PowerSeries.constantCoeff_C]
        refine IsCoprime.pow ?_
        simpa using isCoprime_X_sub_C_of_isUnit_sub (R := ℂ) (a := c⁻¹) (b := 0)
          (isUnit_iff_ne_zero.2 (by simpa using (fun h => hT (h ▸ hc) : ¬ c = 0)))

end SkeinStructure.PlaneCurve

end
