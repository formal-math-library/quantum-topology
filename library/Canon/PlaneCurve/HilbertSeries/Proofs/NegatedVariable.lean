/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.Homfly.QuantumSpecialization
import Canon.PlaneCurve.HilbertSeries.Statements

/-!
# The HOMFLY series with the opposite sign of the skein parameter

Replacing `a` by `-a` in the coefficients carries the series of `Homfly.reducedSeries`, with
`a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)`, to the invariant with `q - q⁻¹` on the right.  The
series of the nested Hilbert schemes only has even powers of `a`, so it is fixed.

## Main results

* `PlaneCurve.isHomflyPolynomial_negA_reducedSeries`: the invariant so obtained.
* `PlaneCurve.homfly_identity_of_unreduced`: the identity for `q - q⁻¹` from that for `q⁻¹ - q`.
-/

open scoped Manifold
open LaurentPolynomial (T C)

noncomputable section

namespace PlaneCurve

/-- The unit `-a` of `ℤ[a, a⁻¹]`. -/
def negVar : (LaurentPolynomial ℤ)ˣ := -(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- The unit `negVar` is `-a`. -/
@[simp]
theorem coe_negVar : (negVar : LaurentPolynomial ℤ) = -T 1 := by
  rw [negVar, Units.val_neg, IsUnit.unit_spec]

/-- The inverse of `-a` is `-a⁻¹`. -/
@[simp]
theorem coe_negVar_inv : ((negVar⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = -T (-1) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [coe_negVar, neg_mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero])

/-- The substitution `a ↦ -a` in the coefficients of a Laurent series in `q` over `ℤ[a, a⁻¹]`. -/
def negA : LaurentSeries (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ) where
  toFun x := x.map (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) negVar)
  map_one' := HahnSeries.map_one (LaurentPolynomial.eval₂
    (Int.castRingHom (LaurentPolynomial ℤ)) negVar).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (LaurentPolynomial.eval₂
    (Int.castRingHom (LaurentPolynomial ℤ)) negVar).toNonUnitalRingHom
  map_zero' := by ext a : 2; simp
  map_add' _ _ := HahnSeries.map_add (LaurentPolynomial.eval₂
    (Int.castRingHom (LaurentPolynomial ℤ)) negVar).toAddMonoidHom

/-- The power `a^j` goes to `(-1)^j a^j`. -/
theorem eval₂_negVar_T (j : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) negVar (T j) =
      ((j.negOnePow : ℤ) : LaurentPolynomial ℤ) * T j := by
  rw [LaurentPolynomial.eval₂_T]
  induction j with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, Int.negOnePow_succ, LaurentPolynomial.T_add, coe_negVar,
      Units.val_neg]
    push_cast
    ring
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, coe_negVar_inv, sub_eq_add_neg, LaurentPolynomial.T_add,
      Int.negOnePow_add, Int.negOnePow_neg 1, Int.negOnePow_one]
    push_cast
    ring

/-- A monomial in `q` keeps its degree. -/
@[simp]
theorem negA_single (n : ℤ) (r : LaurentPolynomial ℤ) :
    negA (HahnSeries.single n r) = HahnSeries.single n
      (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) negVar r) :=
  HahnSeries.map_single (LaurentPolynomial.eval₂
    (Int.castRingHom (LaurentPolynomial ℤ)) negVar).toZeroHom

/-- A constant in `q` is sent to the constant with `-a` for `a`. -/
theorem negA_C_T (j : ℤ) :
    negA (HahnSeries.C (T j)) = HahnSeries.C (((j.negOnePow : ℤ) : LaurentPolynomial ℤ) * T j) := by
  rw [HahnSeries.C_apply, negA_single, eval₂_negVar_T, HahnSeries.C_apply]

/-- The series `q⁻¹ - q` is fixed. -/
theorem negA_qInvSubQ : negA Homfly.qInvSubQ.val = Homfly.qInvSubQ.val := by
  simp [Homfly.qInvSubQ, negA_single]

/-- The series of the nested Hilbert schemes is fixed. -/
theorem negA_nestedHilbertSeries (f : convergentSeries) :
    negA (nestedHilbertSeries f) = nestedHilbertSeries f := by
  set e := LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) negVar with he
  have hT : e (T 2) = T 2 := by
    rw [he, eval₂_negVar_T, Int.negOnePow_even _ (by norm_num)]
    simp
  have hfix : ∀ φ : PowerSeries (LaurentPolynomial ℤ), (∀ n, e (PowerSeries.coeff n φ) =
      PowerSeries.coeff n φ) → negA (HahnSeries.ofPowerSeries ℤ _ φ) =
        HahnSeries.ofPowerSeries ℤ _ φ := fun φ h => by
    ext n : 2
    show e ((HahnSeries.ofPowerSeries ℤ _ φ).coeff n) = _
    rcases lt_or_ge n 0 with hn | hn
    · rw [PowerSeries.coeff_coe φ, if_pos hn, map_zero]
    · rw [PowerSeries.coeff_coe φ, if_neg (not_lt.2 hn), h]
  refine hfix _ fun n => ?_
  rw [PowerSeries.coeff_mk]
  split_ifs
  · by_cases hfin : (Function.support fun m : ℕ =>
        (AlgebraicTopology.eulerCharacteristic (nestedHilbertSpace f (n / 2) m) :
          LaurentPolynomial ℤ) * (-T 2) ^ m).Finite
    · erw [AddMonoidHom.map_finsum e.toAddMonoidHom hfin]
      exact finsum_congr fun m => by simp [hT]
    · rw [finsum_of_infinite_support hfin, map_zero]
  · rw [map_zero]

/-- **The reduced invariant with `q - q⁻¹` in the skein relation.** -/
theorem isHomflyPolynomial_negA_reducedSeries :
    Homfly.IsHomflyPolynomial
      (Units.mk (HahnSeries.C (T (-1))) (HahnSeries.C (T 1))
        (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
        (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp) :
          (LaurentSeries (LaurentPolynomial ℤ))ˣ)
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
      (fun n L => negA (Homfly.reducedSeries (n := n) L)) := by
  obtain ⟨h1, h2, h3, -⟩ := Homfly.polynomial_isHomflyPolynomial
  set ψ := negA.comp (LaurentPolynomial.eval₂ HahnSeries.C Homfly.qInvSubQ) with hψ
  have hP : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      negA (Homfly.reducedSeries L) = ψ (Homfly.polynomial L) := fun _ _ => rfl
  have hz : ψ (T 1) = -(HahnSeries.single 1 1 - HahnSeries.single (-1) 1) := by
    rw [hψ, RingHom.comp_apply, LaurentPolynomial.eval₂_T, zpow_one, negA_qInvSubQ]
    simp [Homfly.qInvSubQ]
  have hu : ψ ((Homfly.laurentV⁻¹).val) = -HahnSeries.C (T (-1)) := by
    show ψ (C (T (-1))) = _
    simp [hψ]
  have hu' : ψ ((Homfly.laurentV⁻¹)⁻¹).val = -HahnSeries.C (T 1) := by
    rw [inv_inv]
    show ψ (C (T 1)) = _
    simp [hψ]
  refine ⟨fun n K K' h => ?_, ?_, fun n m Kp Km K0 h => ?_, ?_⟩
  · simp only [hP, h1 n K K' h]
  · simp only [hP, h2, map_one]
  · have e := congrArg ψ (h3 n m Kp Km K0 h)
    simp only [map_sub, map_mul, hz, hu, hu', ← hP] at e
    rw [Units.inv_mk]
    linear_combination -e
  · have : IsUnit (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 :
        LaurentSeries (LaurentPolynomial ℤ)) := by
      refine (IsUnit.neg_iff _).1 ?_
      rw [neg_sub]
      exact Homfly.qInvSubQ.isUnit
    exact this.isRegular.left

/-- The identity for an invariant with `q - q⁻¹` in the skein relation, from the identity for the
series with `q⁻¹ - q`. -/
theorem homfly_identity_of_unreduced {f : convergentSeries}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
        LaurentSeries (LaurentPolynomial ℤ)}
    (hP : Homfly.IsHomflyPolynomial
      (Units.mk (HahnSeries.C (T (-1))) (HahnSeries.C (T 1))
        (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
        (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp))
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) P)
    {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : Homfly.unreducedSeries L = HahnSeries.single (1 - (milnorNumber f : ℤ))
      (T ((milnorNumber f : ℤ) - 1)) * nestedHilbertSeries f) :
    HahnSeries.C (T (-1) - T 1) * P n L =
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
        (HahnSeries.single (1 - (milnorNumber f : ℤ))
            (((((milnorNumber f : ℤ) - 1).negOnePow : ℤ) : LaurentPolynomial ℤ) *
              T ((milnorNumber f : ℤ) - 1)) *
          nestedHilbertSeries f) := by
  rw [hP.ext isHomflyPolynomial_negA_reducedSeries]
  have e := congrArg negA h
  have hC : negA (HahnSeries.C (T (-1) - T 1)) = -HahnSeries.C (T (-1) - T 1) := by
    simp
    ring
  rw [Homfly.unreducedSeries, map_mul, map_mul, map_mul, negA_nestedHilbertSeries, negA_single,
    eval₂_negVar_T, hC] at e
  have hinv : Homfly.qInvSubQ.val * negA (Homfly.qInvSubQ⁻¹).val = 1 := by
    calc Homfly.qInvSubQ.val * negA (Homfly.qInvSubQ⁻¹).val
        = negA Homfly.qInvSubQ.val * negA (Homfly.qInvSubQ⁻¹).val := by rw [negA_qInvSubQ]
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hq : (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 :
      LaurentSeries (LaurentPolynomial ℤ)) = -Homfly.qInvSubQ.val := by simp [Homfly.qInvSubQ]
  rw [← e, hq]
  linear_combination (-(HahnSeries.C (T (-1) - T 1) * negA (Homfly.reducedSeries L))) * hinv

end PlaneCurve

end
