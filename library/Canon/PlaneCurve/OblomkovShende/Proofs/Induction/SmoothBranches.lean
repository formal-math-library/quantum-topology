/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.MilnorDrop
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.Split
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Polar
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Smooth branches at a blow-up

Smooth germs transverse to the axis have linear Weierstrass polynomials, multiples of `x` under the
blow-up; the residue of a blown-down polynomial is a power of `y`.

## Main results

* `SkeinStructure.PlaneCurve.exists_linearFactors`: the product of smooth transverse germs.
* `SkeinStructure.PlaneCurve.exists_of_mul_transverse`: the factors of a transverse germ are
  transverse.
-/

open Polynomial
open SkeinStructure.PlaneGerm
open MvPowerSeries (coeff constantCoeff)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

/-- The degree of the lowest monomials is the order of the power series. -/
theorem isOrder_iff_order {g : convergentSeries} {n : ℕ} : IsOrder g n ↔ g.1.order = n := by
  simp only [MvPowerSeries.order_eq_nat, IsOrder, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  exact ⟨fun ⟨h, d, hd, hne⟩ => ⟨⟨d, hne, hd⟩, h⟩, fun ⟨⟨d, hne, hd⟩, h⟩ => ⟨h, d, hd, hne⟩⟩

/-- The order is unique. -/
theorem IsOrder.unique {g : convergentSeries} {a b : ℕ} (ha : IsOrder g a) (hb : IsOrder g b) :
    a = b := by
  exact_mod_cast (isOrder_iff_order.1 ha).symm.trans (isOrder_iff_order.1 hb)

/-- The germ `1` has order zero. -/
theorem isOrder_one : IsOrder (1 : convergentSeries) 0 :=
  ⟨fun d hd => absurd hd (Nat.not_lt_zero _), 0, by simp, by simp⟩

/-- A germ regular in `y` of degree `k` has order at most `k`. -/
theorem order_le_of_isYRegular {g : convergentSeries} {k : ℕ} (hg : IsYRegular k g) :
    g.1.order ≤ k :=
  (MvPowerSeries.order_le hg.2).trans (by simp)

/-- The factors of a germ whose tangent cone avoids the axis avoid it too. -/
theorem exists_of_mul_transverse {a b : convergentSeries} {k : ℕ} (h : IsOrder (a * b) k)
    (h' : IsYRegular k (a * b)) :
    ∃ i j, i + j = k ∧ (IsOrder a i ∧ IsYRegular i a) ∧ IsOrder b j ∧ IsYRegular j b := by
  obtain ⟨i, j, hij, hi, hj⟩ := h'.exists_of_mul
  have e : a.1.order + b.1.order = k := by
    rw [← MvPowerSeries.order_mul, ← Subalgebra.coe_mul]
    exact isOrder_iff_order.1 h
  obtain ⟨i', hi'⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top i) (order_le_of_isYRegular hi))
  obtain ⟨j', hj'⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top j) (order_le_of_isYRegular hj))
  have hile : i' ≤ i := by exact_mod_cast hi'.trans_le (order_le_of_isYRegular hi)
  have hjle : j' ≤ j := by exact_mod_cast hj'.trans_le (order_le_of_isYRegular hj)
  rw [← hi', ← hj'] at e
  have e' : i' + j' = k := by exact_mod_cast e
  obtain rfl : i' = i := by omega
  obtain rfl : j' = j := by omega
  exact ⟨i', j', e', ⟨isOrder_iff_order.2 hi'.symm, hi⟩, isOrder_iff_order.2 hj'.symm, hj⟩

/-- A polynomial with residue `y ^ n`, `n` positive, vanishes at the origin. -/
theorem constantCoeff_toSeries_eq_zero {W : Polynomial xSeries} {n : ℕ}
    (hpos : 0 < n) (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n) :
    constantCoeff (toSeries W).1 = 0 := by
  have h := congrArg (fun p => Polynomial.coeff p 0) h0
  simp only [← coeff_single_toSeries, Polynomial.coeff_X_pow, if_neg hpos.ne,
    Finsupp.single_zero] at h
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h

/-- Shifting by a constant moves the residual root to the origin. -/
theorem map_comp_X_add_C {P : Polynomial xSeries} {c : ℂ} {k : ℕ}
    (h : P.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ k) :
    ((P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))).map xExpansion).map
      PowerSeries.constantCoeff = Polynomial.X ^ k := by
  rw [Polynomial.map_map, Polynomial.map_comp, h, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  have e : PowerSeries.constantCoeff.comp xExpansion (algebraMap ℂ xSeries c) = c := by
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    show PowerSeries.coeff 0
      (PowerSeries.mk fun k => coeff (Finsupp.single 0 k) (MvPowerSeries.C c)) = c
    simp
  simp [e]

/-- The residue of a blown-down polynomial is a power of `y`. -/
theorem map_scaleRoots_xVar {W : Polynomial xSeries} (hW : W.Monic) :
    ((W.scaleRoots xVar).map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ W.natDegree := by
  have e : PowerSeries.constantCoeff.comp xExpansion xVar = 0 := by
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    show PowerSeries.coeff 0
      (PowerSeries.mk fun k => coeff (Finsupp.single 0 k) (MvPowerSeries.X (0 : Fin 2))) = 0
    simp [MvPowerSeries.coeff_X, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  rw [Polynomial.map_map, Polynomial.map_scaleRoots _ _ _ (by simp [hW.leadingCoeff]), e,
    Polynomial.scaleRoots_zero, (hW.map _).leadingCoeff, hW.natDegree_map, one_smul]

/-- The product of the linear factors of a list of roots. -/
def linearProd (L : List xSeries) : Polynomial xSeries :=
  (L.map fun a => Polynomial.X - Polynomial.C a).prod

/-- The empty product of linear factors. -/
@[simp] theorem linearProd_nil : linearProd [] = 1 := rfl

/-- One more linear factor. -/
@[simp] theorem linearProd_cons (a : xSeries) (L : List xSeries) :
    linearProd (a :: L) = (Polynomial.X - Polynomial.C a) * linearProd L := rfl

/-- Products of linear factors are monic. -/
theorem monic_linearProd (L : List xSeries) : (linearProd L).Monic := by
  induction L with
  | nil => simp
  | cons a L ih => simpa using (monic_X_sub_C a).mul ih

/-- The degree of a product of linear factors is their number. -/
theorem natDegree_linearProd (L : List xSeries) : (linearProd L).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [linearProd_cons, (monic_X_sub_C a).natDegree_mul (monic_linearProd L), natDegree_X_sub_C,
      ih, List.length_cons, Nat.add_comm]

/-- Smooth germs with a transverse product have linear Weierstrass polynomials, multiples of `x`
under the blow-up. -/
theorem exists_linearFactors (gs : List convergentSeries) (h : ∀ g ∈ gs, IsOrder g 1) {k : ℕ}
    (ho : IsOrder gs.prod k) (hy : IsYRegular k gs.prod) :
    ∃ L : List xSeries, L.length = k ∧
      Associated gs.prod (toSeries ((linearProd L).scaleRoots xVar)) := by
  induction gs generalizing k with
  | nil =>
    refine ⟨[], ?_, by simp⟩
    exact isOrder_one.unique (by simpa using ho)
  | cons g gs ih =>
    rw [List.prod_cons] at ho hy ⊢
    obtain ⟨i, j, hij, hi, hj⟩ := exists_of_mul_transverse ho hy
    obtain rfl : 1 = i := (h g (by simp)).unique hi.1
    obtain ⟨L, hL, hass⟩ := ih (fun g' hg => h g' (by simp [hg])) hj.1 hj.2
    obtain ⟨W, hW, hdeg, hWg⟩ := exists_scaleRoots hi.1 (by rw [form_axis]; exact hi.2.2)
    refine ⟨-W.coeff 0 :: L, by simp [hL, ← hij]; omega, ?_⟩
    rw [linearProd_cons, mul_scaleRoots_of_noZeroDivisors, map_mul, map_neg, sub_neg_eq_add,
      ← hW.eq_X_add_C hdeg]
    exact hWg.mul_mul hass

/-- A root which vanishes at the origin gives a smooth germ. -/
theorem isOrder_linearFactor {a : xSeries} (ha : coeff 0 a.1.1 = 0) :
    IsOrder (toSeries (Polynomial.X - Polynomial.C a)) 1 := by
  refine ⟨fun d hd => ?_, Finsupp.single 1 1, by simp, ?_⟩
  · obtain rfl : d = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
    rw [coeff_toSeries]
    simpa [coeff_X] using ha
  · rw [coeff_toSeries]
    simp

/-- A staircase branch is smooth. -/
theorem isOrder_staircaseBranch {N : ℕ} (hN : 1 < N) :
    IsOrder (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) 1 := by
  classical
  have hc : ∀ d, coeff d (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0 : convergentSeries).1 =
      (if d = Finsupp.single 1 N then 1 else 0) - (if d = Finsupp.single 0 1 then 1 else 0) :=
    fun d => by
    rw [Subalgebra.coe_sub, map_sub, coe_X_pow, MvPowerSeries.coeff_monomial,
      _root_.PlaneCurve.X, MvPowerSeries.coeff_X]
  refine ⟨fun d hd => ?_, Finsupp.single 0 1, by simp, ?_⟩
  · obtain rfl : d = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
    rw [hc, if_neg, if_neg, sub_zero]
    · exact fun e => by simpa using (DFunLike.congr_fun e 0).symm
    · intro e
      have := DFunLike.congr_fun e 1
      simp at this
      omega
  · rw [hc, if_neg, if_pos rfl]
    · simp
    · intro e
      have := DFunLike.congr_fun e 0
      simp at this

end SkeinStructure.PlaneCurve
