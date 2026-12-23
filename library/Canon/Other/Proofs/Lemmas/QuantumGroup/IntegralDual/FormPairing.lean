import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.KernelTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.CanonicalSeries
import Canon.Other.Proofs.QuantumGroup.Bar

/-!
# Lusztig's form through the pairing of the positive half

The positive half at `q` is `f` with the same variable, the generators going to the generators.
Along this isomorphism Lusztig's form is, degree by degree, the pairing of the half against the
reversal, divided by the scalar of the degree of the quasi-R-matrix, up to a unit of `ℤ[q, q⁻¹]`.

## Main definitions

* `Canon.laurentUnits`: the units of `ℤ[q, q⁻¹]` among those of `ℚ(q)`.
* `Canon.RootDatum.TriangularModel.Pos.toHalf`: the map from the positive half to `f`.

## Main statements

* `Canon.NegativeHalf.exists_form_toHalf_eq`: the form through the pairing.
-/

noncomputable section

open Finsupp (single)

namespace Canon

/-- The units of `ℤ[q, q⁻¹]`, as a subgroup of those of `ℚ(q)`. -/
def laurentUnits : Subgroup (RatFunc ℚ)ˣ := integralLaurent.toSubmonoid.units

/-- A power of `q` is a unit of `ℤ[q, q⁻¹]`. -/
lemma qVar_zpow_mem_laurentUnits (n : ℤ) : qVar ^ n ∈ laurentUnits :=
  ⟨qVar_zpow_mem_integralLaurent n, show (((qVar ^ n)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
    integralLaurent by rw [← zpow_neg]; exact qVar_zpow_mem_integralLaurent _⟩

/-- A power of `q` with natural exponent is a unit of `ℤ[q, q⁻¹]`. -/
lemma qVar_pow_mem_laurentUnits (n : ℕ) : qVar ^ n ∈ laurentUnits := by
  simpa using qVar_zpow_mem_laurentUnits n

/-- The negative of a unit of `ℤ[q, q⁻¹]` is one. -/
lemma neg_mem_laurentUnits {u : (RatFunc ℚ)ˣ} (hu : u ∈ laurentUnits) : -u ∈ laurentUnits :=
  ⟨show ((-u : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralLaurent by
      rw [Units.val_neg]; exact neg_mem hu.1,
    show (((-u)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralLaurent by
      rw [inv_neg, Units.val_neg]; exact neg_mem hu.2⟩

/-- The values of units of `ℤ[q, q⁻¹]` lie in it. -/
lemma coe_mem_integralLaurent {u : (RatFunc ℚ)ˣ} (hu : u ∈ laurentUnits) :
    (u : RatFunc ℚ) ∈ integralLaurent := hu.1

variable {I : Type*} {D : CartanDatum I}

namespace RootDatum.TriangularModel.Pos

/-- The map from the positive half at `q` to `f` that fixes the generators. -/
def toHalf : Pos D qVar →ₐ[RatFunc ℚ] NegativeHalf D :=
  lift NegativeHalf.theta fun _ _ h => NegativeHalf.quantumSerre_theta h

@[simp] lemma toHalf_theta (i : I) : toHalf (theta D qVar i) = NegativeHalf.theta i :=
  lift_theta _ _ i

/-- The twist is symmetric for the pairing. -/
lemma pairing_twist {k : Type*} [Field k] {q : kˣ} {ν : I →₀ ℤ} (γ : I →₀ ℤ) {x : Pos D q}
    (hx : x ∈ degreePart D q ν) (z : Pos D q) :
    pairing D q x (twist D q γ z) = ((q ^ D.form γ ν : kˣ) : k) * pairing D q x z := by
  suffices h : pairing D q x ∘ₗ (twist D q γ).toLinearMap =
      ((q ^ D.form γ ν : kˣ) : k) • pairing D q x from LinearMap.congr_fun h z
  refine linearMap_ext_degree fun μ y hy => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
    twist_of_mem hy, map_smul]
  rcases eq_or_ne ν μ with rfl | h
  · rfl
  · simp [pairing_eq_zero_of_ne hx hy h]

end RootDatum.TriangularModel.Pos

namespace NegativeHalf

open RootDatum.TriangularModel (Pos)
open RootDatum.TriangularModel.Pos (toHalf)

/-- `toHalf` takes the twisted right derivation to `e'_i`. -/
lemma skewDerivation_toHalf (i : I) (x : Pos D qVar) :
    skewDerivation i (toHalf x) =
        toHalf (Pos.twist D qVar (-single i 1) (Pos.rightDeriv D qVar i x)) ∧
      twist i (toHalf x) = toHalf (Pos.twist D qVar (-single i 1) x) := by
  classical
  induction x using Pos.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta l =>
    refine ⟨?_, ?_⟩
    · by_cases h : l = i <;> simp [Pos.rightDeriv_theta, h]
    · simp [D.form_single]
  | mul a b ha hb =>
    refine ⟨?_, by simp [ha.2, hb.2]⟩
    rw [map_mul, skewDerivation_mul, ha.1, hb.1, ha.2, Pos.rightDeriv_mul, map_add, map_mul,
      map_mul, Pos.twist_twist, neg_add_cancel, Pos.twist_zero, map_add, map_mul, map_mul,
      add_comm]
  | add a b ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩

/-- In each degree Lusztig's form is the pairing against the reversal divided by the scalar of
the degree, up to a unit of `ℤ[q, q⁻¹]`. -/
theorem exists_form_toHalf_eq (β : I →₀ ℤ) : ∃ u ∈ laurentUnits,
    ∀ x ∈ Pos.degreePart D qVar β, ∀ y, form D (toHalf x) (toHalf y) =
      (u : RatFunc ℚ) * (D.degreeScalar qVar β)⁻¹ *
        Pos.pairing D qVar x (Pos.rev D qVar y) := by
  classical
  set u : (I →₀ ℤ) → (RatFunc ℚ)ˣ := fun β => β.prod fun i n => (-(qVar ^ D.d i)⁻¹) ^ n with hu
  refine ⟨u β, Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (neg_mem_laurentUnits
    (inv_mem (qVar_pow_mem_laurentUnits _))) _, fun x hx y => ?_⟩
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx =>
    obtain ⟨a, rfl, rfl⟩ := hx
    induction a generalizing y with
    | nil =>
      have e : ∀ z, augmentation D (toHalf z) = Pos.counit D qVar z := AlgHom.congr_fun
        (φ₁ := (augmentation D).comp toHalf) (φ₂ := Pos.counit D qVar)
        (Pos.hom_ext fun i => by simp)
      simp [form_one_left, Pos.pairing_one_left, CartanDatum.degreeScalar_zero, e, hu]
    | cons i a ih =>
      set X := (a.map (RootDatum.TriangularModel.theta D qVar)).prod
      set ν := Pos.wordDegree a
      have hX : X ∈ Pos.degreePart D qVar ν := Pos.word_mem_degreePart a
      rw [List.map_cons, List.prod_cons, map_mul, Pos.toHalf_theta, form_theta_mul,
        (skewDerivation_toHalf i y).1, ih, ← Pos.twist_rev, Pos.pairing_twist _ hX,
        Pos.pairing_theta_mul, Pos.rightDeriv, LinearMap.comp_apply, LinearMap.comp_apply,
        Pos.rev_rev, Pos.wordDegree_cons, add_comm (single i 1),
        CartanDatum.degreeScalar_add_single qVar_pow_ne_one]
      have hu' : u (ν + single i 1) = u ν * -(qVar ^ D.d i)⁻¹ := by
        simp only [hu]
        rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
          Finsupp.prod_single_index (zpow_zero _), zpow_one]
      have hne := QuantumGroup.qi_sub_inv_ne_zero D qVar_pow_ne_one i
      set p : RatFunc ℚ := ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hp
      have hp0 : p ≠ 0 := Units.ne_zero _
      have hden : (1 : RatFunc ℚ) - p ^ 2 ≠ 0 := fun e => hne (by
        rw [Units.val_inv_eq_inv_val, ← hp]
        field_simp
        linear_combination -e)
      have hw : formWeight D i * (p - p⁻¹) = -p⁻¹ := by
        rw [formWeight, ← hp]
        field_simp
        ring
      have hneg : ((qVar ^ D.form (-single i 1) ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          (((qVar ^ D.form (single i 1) ν : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ := by
        rw [← Units.val_inv_eq_inv_val, ← zpow_neg, map_neg, LinearMap.neg_apply]
      rw [Units.val_inv_eq_inv_val, ← hp] at hne
      have hw' : formWeight D i = -p⁻¹ * (p - p⁻¹)⁻¹ := by
        rw [← hw, mul_inv_cancel_right₀ hne]
      rw [hu', hneg, hw', Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, ← hp, mul_inv,
        mul_inv]
      ring
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb, mul_add]
  | smul c a _ ha => simp [ha, mul_left_comm]

end NegativeHalf

end Canon

end
