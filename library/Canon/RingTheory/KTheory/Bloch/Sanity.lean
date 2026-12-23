import Canon.RingTheory.KTheory.Bloch
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

universe u

open TensorProduct Additive AddCommGroup AddCommGroup.ExteriorSquare

namespace BlochSanity

theorem wedge_apply {A : Type*} [AddCommGroup A] (a b : A) :
    wedge a b = (QuotientAddGroup.mk (a ⊗ₜ[ℤ] b) : ExteriorSquare A) := rfl

theorem wedge_swap {A : Type*} [AddCommGroup A] (a b : A) : wedge a b = -wedge b a := by
  rw [eq_neg_iff_add_eq_zero, wedge_apply, wedge_apply, ← QuotientAddGroup.mk_add,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨a, b, rfl⟩

def mulPairing : ExteriorSquare (ZMod 2) →+ ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom AddMonoidHom.mul fun r a b => by
      simp only [AddMonoidHom.mul_apply, smul_mul_assoc, mul_smul_comm]) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, liftAddHom_tmul,
        AddMonoidHom.mul_apply]
      rw [mul_comm b, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem wedge_one_one_ne_zero_zmod_two : wedge (1 : ZMod 2) 1 ≠ 0 := by
  intro h
  have h0 := congrArg mulPairing h
  simp only [wedge_apply, mulPairing, QuotientAddGroup.lift_mk, liftAddHom_tmul,
    AddMonoidHom.mul_apply, mul_one, map_zero] at h0
  exact one_ne_zero h0

theorem milnorK2_symbol_one_sub_self {F : Type*} [Field F] (x : Fˣ) (h : (1 : F) - x ≠ 0) :
    MilnorK2.symbol (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x) = 0 := by
  show QuotientAddGroup.mk _ = _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem milnorK2_symbol_neg_self {F : Type*} [Field F] (x : Fˣ) :
    MilnorK2.symbol (ofMul (-x)) (ofMul x) = 0 := by
  by_cases hx : (x : F) = 1
  · rw [show x = 1 from Units.ext hx, ofMul_one, map_zero]
  have hxi : ((x⁻¹ : Fˣ) : F) ≠ 1 := by
    rw [Units.val_inv_eq_inv_val]; exact fun h => hx (inv_eq_one.mp h)
  have h1 : (1 : F) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h1i : (1 : F) - ((x⁻¹ : Fˣ) : F) ≠ 0 := sub_ne_zero.mpr hxi.symm
  have key : -x = Units.mk0 _ h1 * (Units.mk0 _ h1i)⁻¹ := by
    have hb : (1 : F) - (x : F)⁻¹ ≠ 0 := by rwa [← Units.val_inv_eq_inv_val]
    apply Units.ext
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    ring
  rw [key, ofMul_mul, ofMul_inv, map_add, map_neg, AddMonoidHom.add_apply,
    AddMonoidHom.neg_apply, milnorK2_symbol_one_sub_self x h1, zero_add, neg_eq_zero,
    show ofMul x = -ofMul x⁻¹ by rw [ofMul_inv, neg_neg], map_neg,
    milnorK2_symbol_one_sub_self x⁻¹ h1i, neg_zero]

theorem milnorK2_symbol_antisymm {F : Type*} [Field F] (x y : Fˣ) :
    MilnorK2.symbol (ofMul x) (ofMul y) = -MilnorK2.symbol (ofMul y) (ofMul x) := by
  have h₁ : MilnorK2.symbol (ofMul (-(x * y))) (ofMul x) =
      MilnorK2.symbol (ofMul y) (ofMul x) := by
    rw [← neg_mul, ofMul_mul, map_add, AddMonoidHom.add_apply, milnorK2_symbol_neg_self,
      zero_add]
  have h₂ : MilnorK2.symbol (ofMul (-(x * y))) (ofMul y) =
      MilnorK2.symbol (ofMul x) (ofMul y) := by
    rw [← mul_neg, ofMul_mul, map_add, AddMonoidHom.add_apply, milnorK2_symbol_neg_self,
      add_zero]
  have h := milnorK2_symbol_neg_self (x * y)
  rw [ofMul_mul x y, map_add, h₁, h₂, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

theorem milnorK2_symbol_self_one_sub {F : Type*} [Field F] (x : F) (h0 : x ≠ 0)
    (h1 : (1 : F) - x ≠ 0) :
    MilnorK2.symbol (ofMul (Units.mk0 x h0)) (ofMul (Units.mk0 (1 - x) h1)) = 0 := by
  rw [milnorK2_symbol_antisymm, neg_eq_zero]
  exact milnorK2_symbol_one_sub_self (Units.mk0 x h0) h1

def signBit : Additive ℚˣ →+ ZMod 2 :=
  AddMonoidHom.mk' (fun a => if ((toMul a : ℚˣ) : ℚ) < 0 then 1 else 0) fun a b => by
    have ha := (toMul a).ne_zero
    have hb := (toMul b).ne_zero
    simp only [toMul_add, Units.val_mul]
    rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
    · simp only [not_lt.2 (mul_pos_of_neg_of_neg ha hb).le, ↓reduceIte, ha, hb]; rfl
    · simp only [mul_neg_of_neg_of_pos ha hb, ↓reduceIte, ha, not_lt.2 hb.le, add_zero]
    · simp only [mul_neg_of_pos_of_neg ha hb, ↓reduceIte, not_lt.2 ha.le, hb, zero_add]
    · simp only [not_lt.2 (mul_pos ha hb).le, ↓reduceIte, not_lt.2 ha.le, not_lt.2 hb.le,
        add_zero]

def signPairing : MilnorK2 ℚ →+ ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (signBit a)).comp signBit)
        fun a b => by
          ext c
          simp only [map_add, AddMonoidHom.toMultiplicativeRight_apply_apply,
            AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, add_mul,
            ofAdd_add, toAdd_mul, toAdd_ofAdd, AddMonoidHom.add_apply])
      fun r a b => by
        simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.smul_apply,
          AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
          zsmul_eq_mul]) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨x, h, rfl⟩
    by_cases hx : (x : ℚ) < 0
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, liftAddHom_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, signBit,
        toMul_ofMul, Units.val_mk0, not_lt.2 (show (0 : ℚ) ≤ 1 - x by linarith), ↓reduceIte,
        zero_mul]
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, liftAddHom_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, signBit,
        toMul_ofMul, hx, ↓reduceIte, mul_zero]

theorem milnorK2_symbol_neg_one_ne_zero_rat :
    MilnorK2.symbol (ofMul (-1 : ℚˣ)) (ofMul (-1 : ℚˣ)) ≠ 0 := by
  intro h
  have h0 := congrArg signPairing h
  change signPairing (QuotientAddGroup.mk _) = _ at h0
  simp only [signPairing, QuotientAddGroup.lift_mk, TensorProduct.mk_apply, liftAddHom_tmul,
    AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
    signBit, toMul_ofMul, Units.val_neg, Units.val_one, Left.neg_neg_iff, zero_lt_one,
    ↓reduceIte, mul_one, map_zero] at h0
  exact one_ne_zero h0

section Tame

variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

theorem ordUnits_uniformizer (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1)) :
    v.ordUnits (ofMul π) = 1 := by
  simp [Valuation.ordUnits, hπ]

theorem ordUnits_unit (u : v.valuationSubring.unitGroup) : v.ordUnits (ofMul (u : Kˣ)) = 0 := by
  have hu := u.2
  rw [Valuation.mem_unitGroup_iff] at hu
  simp [Valuation.ordUnits, hu]

theorem tameSymbol_uniformizer_unit (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1))
    (u : v.valuationSubring.unitGroup) :
    v.tameSymbol (wedge (ofMul π) (ofMul (u : Kˣ))) =
      ofMul (v.valuationSubring.unitGroupToResidueFieldUnits u)⁻¹ := by
  simp only [Valuation.tameSymbol, Valuation.tameSymbolTensor, wedge_apply,
    QuotientAddGroup.lift_mk, liftAddHom_tmul, AddMonoidHom.mk'_apply]
  rw [← map_inv]
  congr 2
  apply Subtype.ext
  simp [Valuation.tameSymbolAux, ordUnits_uniformizer v π hπ, ordUnits_unit v u]

theorem tameSymbol_uniformizer_self (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1)) :
    v.tameSymbol (wedge (ofMul π) (ofMul π)) = ofMul (-1) := by
  simp only [Valuation.tameSymbol, Valuation.tameSymbolTensor, wedge_apply,
    QuotientAddGroup.lift_mk, liftAddHom_tmul, AddMonoidHom.mk'_apply]
  congr 1
  apply Units.ext
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, Units.val_neg, Units.val_one]
  refine (congrArg (Ideal.Quotient.mk _) (?_ : _ = (-1 : v.valuationSubring))).trans ?_
  · apply Subtype.ext
    simp [Valuation.tameSymbolAux, ordUnits_uniformizer v π hπ]
  · rw [map_neg, map_one]
    rfl

theorem tameSymbolK2_symbol (f g : Additive Kˣ) :
    v.tameSymbolK2 (MilnorK2.symbol f g) = v.tameSymbol (wedge f g) := rfl

theorem tameSymbolK2_uniformizer_unit (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1))
    (u : v.valuationSubring.unitGroup) :
    v.tameSymbolK2 (MilnorK2.symbol (ofMul π) (ofMul (u : Kˣ))) =
      ofMul (v.valuationSubring.unitGroupToResidueFieldUnits u)⁻¹ :=
  (tameSymbolK2_symbol v _ _).trans (tameSymbol_uniformizer_unit v π hπ u)

theorem tameSymbolTensor_uniformizer_self (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1)) :
    v.tameSymbolTensor (ofMul π ⊗ₜ ofMul π) = ofMul (-1) :=
  tameSymbol_uniformizer_self v π hπ

theorem tameSymbolTensor_steinberg (x : Kˣ) (h : (1 : K) - x ≠ 0) :
    v.tameSymbolTensor (ofMul (Units.mk0 (1 - (x : K)) h) ⊗ₜ ofMul x) = 0 := by
  have h0 : (QuotientAddGroup.mk (ofMul (Units.mk0 (1 - (x : K)) h) ⊗ₜ ofMul x) :
      MilnorK2 K) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, h, rfl⟩)
  calc v.tameSymbolTensor (ofMul (Units.mk0 (1 - (x : K)) h) ⊗ₜ ofMul x)
      = v.tameSymbolK2 (QuotientAddGroup.mk (ofMul (Units.mk0 (1 - (x : K)) h) ⊗ₜ ofMul x)) :=
        rfl
    _ = 0 := by rw [h0, map_zero]

theorem unsigned_inv_uniformizer (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1))
    (h : (1 : K) - ((π⁻¹ : Kˣ) : K) ≠ 0) :
    ((toMul (v.ordUnits (ofMul π⁻¹) • ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h) -
        v.ordUnits (ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h)) • ofMul π⁻¹) : Kˣ) : K) =
        ((π : K) - 1)⁻¹ ∧
      v (((toMul (v.ordUnits (ofMul π⁻¹) • ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h) -
        v.ordUnits (ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h)) • ofMul π⁻¹) : Kˣ) : K) + 1) <
        1 := by
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  have hx : v.ordUnits (ofMul π⁻¹) = -1 := by
    rw [ofMul_inv, map_neg, ordUnits_uniformizer v π hπ]
  have hlt : v (1 : K) < v ((π⁻¹ : Kˣ) : K) := by
    rw [map_one, Units.val_inv_eq_inv_val, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact zero_lt_one
  have hy : v.ordUnits (ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h)) = -1 := by
    rw [← hx]
    simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_mk0,
      v.map_sub_eq_of_lt_right hlt]
  have hπ1 : (π : K) - 1 ≠ 0 := by
    intro h1
    apply h
    rw [Units.val_inv_eq_inv_val, sub_eq_zero.1 h1, inv_one, sub_self]
  have hu : ((toMul (v.ordUnits (ofMul π⁻¹) • ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h) -
      v.ordUnits (ofMul (Units.mk0 (1 - ((π⁻¹ : Kˣ) : K)) h)) • ofMul π⁻¹) : Kˣ) : K) =
      ((π : K) - 1)⁻¹ := by
    rw [hx, hy]
    simp only [toMul_sub, toMul_zsmul, toMul_ofMul, Units.val_div_eq_div_val, zpow_neg_one,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    field_simp
  refine ⟨hu, ?_⟩
  have hπlt : v (π : K) < v 1 := by
    rw [hπ, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact neg_one_lt_zero
  have hv1 : v ((π : K) - 1) = 1 := by
    rw [v.map_sub_eq_of_lt_right hπlt, map_one]
  rw [hu, show ((π : K) - 1)⁻¹ + 1 = (π : K) / ((π : K) - 1) by field_simp; ring, map_div₀, hv1,
    div_one, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  exact neg_one_lt_zero

end Tame

theorem tameSymbolK2_three_two_ne_zero :
    (Rat.padicValuation 3).tameSymbolK2
      (MilnorK2.symbol (ofMul (Units.mk0 (3 : ℚ) (by norm_num)))
        (ofMul (Units.mk0 (2 : ℚ) (by norm_num)))) ≠ 0 := by
  have h2 : Rat.padicValuation 3 ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) = 1 := by
    have := Rat.padicValuation_cast 3 2
    simp only [Int.cast_ofNat] at this
    simp only [Units.val_mk0, this, Int.padicValuation_eq_one_iff]
    decide
  have hu : ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)) ∈
      (Rat.padicValuation 3).valuationSubring.unitGroup := by
    rw [Valuation.mem_unitGroup_iff]; exact h2
  rw [tameSymbolK2_uniformizer_unit _ _
    (by simpa only [Units.val_mk0, Nat.cast_ofNat] using Rat.padicValuation_self 3) ⟨_, hu⟩]
  intro h0
  have h := Additive.ofMul.injective (h0.trans ofMul_one.symm)
  rw [inv_eq_one] at h
  have h' := congrArg Units.val h
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, Units.val_one] at h'
  have h'' := Ideal.Quotient.eq.mp (h'.trans (map_one _).symm)
  rw [Valuation.mem_maximalIdeal_iff] at h''
  norm_num [ValuationSubring.coe_unitGroupMulEquiv_apply] at h''

theorem milnorK2_rat_nontrivial : ∃ w : MilnorK2 ℚ, w ≠ 0 :=
  ⟨MilnorK2.symbol (ofMul (Units.mk0 (3 : ℚ) (by norm_num)))
      (ofMul (Units.mk0 (2 : ℚ) (by norm_num))),
    fun h => tameSymbolK2_three_two_ne_zero (by rw [h, map_zero])⟩

section Scheme

open AlgebraicGeometry

theorem codimOneValuation_lt_one_iff (X : Scheme.{u}) [IsIntegral X] (z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] (r : X.presheaf.stalk z) :
    X.codimOneValuation z (algebraMap _ X.functionField r) < 1 ↔
      r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) :=
  (IsDiscreteValuationRing.maximalIdeal _).valuation_lt_one_iff_mem (K := X.functionField) r

theorem scheme_tameSymbol_apply (X : Scheme.{u}) [IsIntegral X]
    (hX : ∀ z : X, Order.coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))
    (w : ExteriorSquare (Additive X.functionFieldˣ)) (z : {z : X // Order.coheight z = 1}) :
    X.tameSymbol hX w z = (@Scheme.codimOneValuation X _ z.1 (hX z.1 z.2)).tameSymbol w := rfl

theorem codimOneValuation_eq_inv_ordHom (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) (hz : Order.coheight z = 1) [IsDiscreteValuationRing (X.presheaf.stalk z)]
    (f : X.functionField) : X.codimOneValuation z f = (X.ordHom z hz f)⁻¹ := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (X.presheaf.stalk z) f
  have key : ∀ r : X.presheaf.stalk z, X.codimOneValuation z (algebraMap _ _ r) =
      (X.ordHom z hz (algebraMap _ _ r))⁻¹ := fun r => by
    by_cases hr : r = 0
    · simp only [hr, map_zero, inv_zero]
    rw [Scheme.codimOneValuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDiscreteValuationRing.intValuation_maximalIdeal, Scheme.ordHom, Ring.ordFrac_eq_ord _ hr,
      Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hr), Ring.ord_eq_addVal]
  rw [map_div₀, map_div₀, key, key, inv_div_inv, inv_div]

theorem codimOneValuation_ordUnits_eq_ord (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (z : X) (hz : Order.coheight z = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] (f : X.functionFieldˣ) :
    (X.codimOneValuation z).ordUnits (ofMul f) = Scheme.ord (f : X.functionField) z := by
  rw [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul,
    codimOneValuation_eq_inv_ordHom X z hz, WithZero.log_inv, neg_neg,
    Scheme.ord_eq_ordHom_of_coheight_eq_one hz]
  generalize Scheme.ordHom z hz f = x
  cases x <;> rfl

end Scheme

theorem one_sub_inv_three_ne_zero :
    (1 : ℚ) - ((Units.mk0 (3 : ℚ) (by norm_num))⁻¹ : ℚˣ) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

theorem unsigned_inv_three_not_one :
    ¬ Rat.padicValuation 3 (((toMul ((Rat.padicValuation 3).ordUnits
        (ofMul (Units.mk0 (3 : ℚ) (by norm_num))⁻¹) •
        ofMul (Units.mk0 (1 - (((Units.mk0 (3 : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ))
          one_sub_inv_three_ne_zero) -
      (Rat.padicValuation 3).ordUnits
        (ofMul (Units.mk0 (1 - (((Units.mk0 (3 : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ))
          one_sub_inv_three_ne_zero)) •
        ofMul (Units.mk0 (3 : ℚ) (by norm_num))⁻¹) : ℚˣ) : ℚ) - 1) < 1 := by
  have h3 : Rat.padicValuation 3 ((Units.mk0 (3 : ℚ) (by norm_num) : ℚˣ) : ℚ) =
      WithZero.exp (-1) := by
    simpa only [Units.val_mk0, Nat.cast_ofNat] using Rat.padicValuation_self 3
  rw [(unsigned_inv_uniformizer _ _ h3 one_sub_inv_three_ne_zero).1, Units.val_mk0]
  have h2 : Rat.padicValuation 3 (2 : ℚ) = 1 := by
    have := Rat.padicValuation_cast 3 2
    simp only [Int.cast_ofNat] at this
    simp only [this, Int.padicValuation_eq_one_iff]
    decide
  rw [show ((3 : ℚ) - 1)⁻¹ - 1 = -(2 : ℚ)⁻¹ by norm_num, Valuation.map_neg, map_inv₀, h2,
    inv_one]
  exact lt_irrefl _

section DLog

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

theorem dlog_apply (f : Kˣ) :
    KaehlerDifferential.dlog k K (ofMul f) = (f : K)⁻¹ • KaehlerDifferential.D k K f := rfl

theorem dlog_algebraMap (c : kˣ) :
    KaehlerDifferential.dlog k K (ofMul (Units.map (algebraMap k K) c)) = 0 := by
  rw [dlog_apply]
  simp

theorem regulator_symbol (f g : Additive Kˣ) :
    MilnorK2.regulator k K (MilnorK2.symbol f g) = exteriorPower.ιMulti K 2
      ![KaehlerDifferential.dlog k K f, KaehlerDifferential.dlog k K g] := rfl

theorem regulator_symbol_algebraMap (c : kˣ) (g : Additive Kˣ) :
    MilnorK2.regulator k K (MilnorK2.symbol (ofMul (Units.map (algebraMap k K) c)) g) = 0 := by
  rw [regulator_symbol, dlog_algebraMap]
  exact (exteriorPower.ιMulti K 2).map_coord_zero 0 rfl

theorem liftKaehlerDifferential_dlog {M : Type*} [AddCommGroup M] [Module K M] [Module k M]
    [IsScalarTower k K M] (D' : Derivation k K M) (f : Kˣ) :
    D'.liftKaehlerDifferential (KaehlerDifferential.dlog k K (ofMul f)) = (f : K)⁻¹ • D' f := by
  show D'.liftKaehlerDifferential ((f : K)⁻¹ • KaehlerDifferential.D k K f) = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]

theorem regulator_symbol_eq_smul (f g : Kˣ) :
    MilnorK2.regulator k K (MilnorK2.symbol (ofMul f) (ofMul g)) =
      ((f : K) * g)⁻¹ • exteriorPower.ιMulti K 2
        ![KaehlerDifferential.D k K (f : K), KaehlerDifferential.D k K (g : K)] := by
  show exteriorPower.ιMulti K 2 ![(f : K)⁻¹ • KaehlerDifferential.D k K (f : K),
      (g : K)⁻¹ • KaehlerDifferential.D k K (g : K)] = _
  have e : ![(f : K)⁻¹ • KaehlerDifferential.D k K (f : K),
      (g : K)⁻¹ • KaehlerDifferential.D k K (g : K)] =
      fun i => ![(f : K)⁻¹, (g : K)⁻¹] i •
        ![KaehlerDifferential.D k K (f : K), KaehlerDifferential.D k K (g : K)] i := by
    ext i; fin_cases i <;> rfl
  rw [e, AlternatingMap.map_smul_univ, Fin.prod_univ_two, mul_inv]
  rfl

end DLog

section Bloch

variable {F : Type*} [Field F]

theorem det2_basis : BlochGroup.det2 (![1, 0] : Fin 2 → F) ![0, 1] = 1 := by
  simp [BlochGroup.det2]

theorem crossRatio_infty_zero_one (x : F) :
    BlochGroup.crossRatio (![1, 0] : Fin 2 → F) ![0, 1] ![1, 1] ![x, 1] = x := by
  simp [BlochGroup.crossRatio, BlochGroup.det2]

theorem freeSymbol_zero : BlochGroup.freeSymbol (0 : F) = 0 := by
  simp [BlochGroup.freeSymbol]

theorem freeSymbol_one : BlochGroup.freeSymbol (1 : F) = 0 := by
  simp [BlochGroup.freeSymbol]

theorem preDelta_freeSymbol (x : F) (h0 : x ≠ 0) (h1 : (1 : F) - x ≠ 0) :
    BlochGroup.preDelta (BlochGroup.freeSymbol x) =
      wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0)) := by
  have hx1 : x ≠ 1 := fun h => h1 (by rw [h, sub_self])
  rw [BlochGroup.freeSymbol, dif_pos ⟨h0, hx1⟩, BlochGroup.preDelta,
    Finsupp.liftAddHom_apply_single]
  simp only [zmultiplesHom_apply, one_smul]
  rw [dif_pos (by simpa using And.intro h0 h1)]
  rfl

theorem symbol_zero : BlochGroup.symbol (0 : F) = 0 := by
  simp [BlochGroup.symbol, freeSymbol_zero]

theorem symbol_one : BlochGroup.symbol (1 : F) = 0 := by
  simp [BlochGroup.symbol, freeSymbol_one]

theorem delta_symbol (x : F) (h0 : x ≠ 0) (h1 : (1 : F) - x ≠ 0) :
    BlochGroup.delta (BlochGroup.symbol x) =
      wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0)) ⊗ₜ[ℤ] (1 : ℚ) := by
  show ((TensorProduct.mk ℤ _ ℚ).flip 1) (BlochGroup.preDelta (BlochGroup.freeSymbol x)) = _
  rw [preDelta_freeSymbol x h0 h1]
  rfl

theorem ordUnits_padicValuation (p : ℕ) [Fact p.Prime] (u : ℚˣ) :
    (Rat.padicValuation p).ordUnits (ofMul u) = padicValRat p u := by
  simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul, Rat.padicValuation,
    Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Units.ne_zero, ↓reduceIte,
    WithZero.log_exp, neg_neg]

noncomputable def valPairingTensor : Additive ℚˣ ⊗[ℤ] Additive ℚˣ →+ ℤ :=
  TensorProduct.liftAddHom (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b =>
      (Rat.padicValuation 2).ordUnits a * (Rat.padicValuation 3).ordUnits b -
        (Rat.padicValuation 3).ordUnits a * (Rat.padicValuation 2).ordUnits b)
      fun b b' => by simp only [map_add]; ring)
    fun a a' => by
      ext b
      simp only [map_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        AddMonoidHom.toMultiplicativeRight_apply_apply, toAdd_ofAdd]
      ring)
    fun r a b => by
      simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.zsmul_apply, smul_eq_mul]

noncomputable def valPairing : ExteriorSquare (Additive ℚˣ) →+ ℤ :=
  QuotientAddGroup.lift _ valPairingTensor <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, valPairingTensor,
      liftAddHom_tmul, AddMonoidHom.mk'_apply]
    ring

noncomputable def valPairingRat : ExteriorSquare (Additive ℚˣ) ⊗[ℤ] ℚ →+ ℚ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun w => AddMonoidHom.mulLeft (valPairing w : ℚ)) fun w w' => by
      ext q
      simp only [map_add, Int.cast_add, AddMonoidHom.coe_mulLeft, AddMonoidHom.add_apply,
        add_mul])
    fun r w q => by
      simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.coe_mulLeft, zsmul_eq_mul,
        AddMonoidHom.zsmul_apply]
      ring

theorem delta_symbol_three_ne_zero : BlochGroup.delta (BlochGroup.symbol (3 : ℚ)) ≠ 0 := by
  intro h
  have h0 := congrArg valPairingRat h
  have hv : ∀ x y : Additive ℚˣ, valPairingRat (wedge x y ⊗ₜ[ℤ] (1 : ℚ)) =
      ((Rat.padicValuation 2).ordUnits x * (Rat.padicValuation 3).ordUnits y -
        (Rat.padicValuation 3).ordUnits x * (Rat.padicValuation 2).ordUnits y : ℤ) :=
    fun x y => by
      simp only [valPairingRat, liftAddHom_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.coe_mulLeft, mul_one]
      rfl
  rw [delta_symbol 3 (by norm_num) (by norm_num), map_zero, hv, ordUnits_padicValuation,
    ordUnits_padicValuation, ordUnits_padicValuation, ordUnits_padicValuation] at h0
  have e1 : padicValRat 2 ((Units.mk0 (1 - 3 : ℚ) (by norm_num) : ℚˣ) : ℚ) = 1 := by
    rw [Units.val_mk0, show (1 - 3 : ℚ) = -(2 : ℕ) by norm_num, padicValRat.neg,
      padicValRat.self one_lt_two]
  have e2 : padicValRat 3 ((Units.mk0 (3 : ℚ) (by norm_num) : ℚˣ) : ℚ) = 1 := by
    rw [Units.val_mk0, show (3 : ℚ) = (3 : ℕ) by norm_num, padicValRat.self (by norm_num)]
  have e3 : padicValRat 3 ((Units.mk0 (1 - 3 : ℚ) (by norm_num) : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_mk0, show (1 - 3 : ℚ) = -(2 : ℕ) by norm_num, padicValRat.neg,
      padicValRat.of_nat, Nat.cast_eq_zero]
    exact padicValNat.eq_zero_of_not_dvd (by decide)
  rw [e1, e2, e3] at h0
  norm_num at h0

/-- The exact differential sends `{x}₂` to the class of `(1 - x) ∧ x`. -/
theorem differential_symbol (x : F) (h0 : x ≠ 0) (h1 : (1 : F) - x ≠ 0) :
    BlochGroup.differential (BlochGroup.symbol x) = QuotientAddGroup.mk
      (wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0))) := by
  rw [← preDelta_freeSymbol x h0 h1]
  rfl

/-- The value of an antisymmetric biadditive map at the five-term relation of `∞`, `0`, `1`, `x`,
`a x`, the units involved being written additively. -/
theorem five_term_value {A B : Type*} [AddCommGroup A] [AddCommGroup B] (w : A →+ A →+ B)
    (hw : ∀ x y, w x y = -w y x) (m : A) (hm : m + m = 0) (a x c d e : A) :
    -w (e - (a + c)) (d - (a + c)) + w (x + e - c) (d - c) - w (m + e) a + w d (a + x) - w c x =
      w (m + a) a := by
  have h1 : w m a + w m a = 0 := by rw [← AddMonoidHom.add_apply, ← map_add, hm]; simp
  have h2 : w a a + w a a = 0 := by nth_rewrite 1 [hw]; exact neg_add_cancel _
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  rw [hw d a, hw c a, hw d x, hw c x, ← sub_eq_zero, ← neg_eq_zero]
  trans (w m a + w m a) + (w a a + w a a)
  · abel
  · rw [h1, h2, add_zero]

/-- What the map `{x} ↦ (1 - x) ∧ x` does to the five-term relation of the points `∞`, `0`, `1`,
`x`, `a x`: its value is `(-a) ∧ a`. -/
theorem preDelta_fiveTerm (x a : Fˣ) (hx : (x : F) ≠ 1) (ha : a ≠ 1) (hax : (a : F) * x ≠ 1) :
    ∃ r ∈ BlochGroup.fiveTermRelations F, BlochGroup.preDelta r = wedge (ofMul (-a)) (ofMul a) := by
  have x0 := x.ne_zero
  have a0 := a.ne_zero
  have a1 : (a : F) ≠ 1 := fun h => ha (Units.ext h)
  have c0 : (1 : F) - x ≠ 0 := sub_ne_zero.2 hx.symm
  have d0 : (1 : F) - a * x ≠ 0 := sub_ne_zero.2 hax.symm
  have e0 : (a : F) - 1 ≠ 0 := sub_ne_zero.2 a1
  let p : Fin 5 → Fin 2 → F := ![![1, 0], ![0, 1], ![1, 1], ![(x : F), 1], ![(a : F) * x, 1]]
  have hp : Pairwise fun i j => BlochGroup.det2 (p i) (p j) ≠ 0 := by
    have ha' : (a : F) * x - x ≠ 0 := by
      rw [← sub_one_mul]; exact mul_ne_zero e0 x0
    have ha'' : (x : F) - a * x ≠ 0 := by
      rw [← neg_sub]; exact neg_ne_zero.2 ha'
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [p, BlochGroup.det2, sub_ne_zero, hx, hx.symm, hax, hax.symm, ha', ha'']
  refine ⟨_, AddSubgroup.subset_closure ⟨p, hp, rfl⟩, ?_⟩
  have c1 : BlochGroup.crossRatio (p 1) (p 2) (p 3) (p 4) = (1 - a * x) / (a * (1 - x)) := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    field_simp
    ring
  have c2 : BlochGroup.crossRatio (p 0) (p 2) (p 3) (p 4) = (1 - a * x) / (1 - x) := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    field_simp
    ring
  have c3 : BlochGroup.crossRatio (p 0) (p 1) (p 3) (p 4) = a := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    field_simp
    ring
  have c4 : BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 4) = a * x := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    field_simp
    ring
  have c5 : BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 3) = x := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    field_simp
    ring
  rw [c1, c2, c3, c4, c5]
  have z1 : (1 - a * x) / (a * (1 - x)) ≠ (0 : F) := div_ne_zero d0 (mul_ne_zero a0 c0)
  have z2 : (1 - a * x) / (1 - x) ≠ (0 : F) := div_ne_zero d0 c0
  have y1 : 1 - (1 - a * x) / (a * (1 - x)) = ((a - 1) / (a * (1 - x)) : F) := by
    field_simp
    ring
  have y2 : 1 - (1 - a * x) / (1 - x) = (x * (a - 1) / (1 - x) : F) := by
    field_simp
    ring
  have w1 : 1 - (1 - a * x) / (a * (1 - x)) ≠ (0 : F) := by
    rw [y1]; exact div_ne_zero e0 (mul_ne_zero a0 c0)
  have w2 : 1 - (1 - a * x) / (1 - x) ≠ (0 : F) := by
    rw [y2]; exact div_ne_zero (mul_ne_zero x0 e0) c0
  simp only [map_add, map_sub, map_neg]
  rw [preDelta_freeSymbol _ z1 w1, preDelta_freeSymbol _ z2 w2,
    preDelta_freeSymbol (a : F) a0 (sub_ne_zero.2 a1.symm),
    preDelta_freeSymbol (a * x : F) (mul_ne_zero a0 x0) d0, preDelta_freeSymbol (x : F) x0 c0]
  obtain ⟨c, hc⟩ : ∃ c : Additive Fˣ, c = ofMul (Units.mk0 _ c0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Additive Fˣ, d = ofMul (Units.mk0 _ d0) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Additive Fˣ, e = ofMul (Units.mk0 _ e0) := ⟨_, rfl⟩
  have u1 : ofMul (Units.mk0 _ z1) = d - (ofMul a + c) := by
    rw [hc, hd]; exact Additive.toMul.injective (Units.ext (by simp))
  have u2 : ofMul (Units.mk0 _ w1) = e - (ofMul a + c) := by
    rw [hc, he]; exact Additive.toMul.injective (Units.ext (by simp [y1]))
  have u3 : ofMul (Units.mk0 _ z2) = d - c := by
    rw [hc, hd]; exact Additive.toMul.injective (Units.ext (by simp))
  have u4 : ofMul (Units.mk0 _ w2) = ofMul x + e - c := by
    rw [hc, he]; exact Additive.toMul.injective (Units.ext (by simp [y2]))
  have u5 : ofMul (Units.mk0 _ (sub_ne_zero.2 a1.symm)) = ofMul (-1) + e := by
    rw [he]; exact Additive.toMul.injective (Units.ext (by simp))
  have u6 : ofMul (Units.mk0 _ (mul_ne_zero a0 x0)) = ofMul a + ofMul x :=
    Additive.toMul.injective (Units.ext (by simp))
  rw [u1, u2, u3, u4, u5, u6, ← hc, ← hd, Units.mk0_val, Units.mk0_val, neg_eq_neg_one_mul a,
    ofMul_mul]
  exact five_term_value wedge wedge_swap _ (by rw [← ofMul_mul]; simp) _ _ _ _ _

open Classical in
/-- Over an infinite field the five-term relations are sent onto the group generated by the elements
`(-a) ∧ a`, so `BlochGroup.differential` divides out no more than its existence demands. -/
theorem map_preDelta_fiveTermRelations [Infinite F] :
    (BlochGroup.fiveTermRelations F).map BlochGroup.preDelta = BlochGroup.wedgeNegSelf F := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨r, hr, rfl⟩
    rw [← QuotientAddGroup.eq_zero_iff]
    change BlochGroup.differential (QuotientAddGroup.mk r) = 0
    rw [(QuotientAddGroup.eq_zero_iff r).2 hr, map_zero]
  · rintro _ ⟨a, rfl⟩
    by_cases ha : a = 1
    · rw [ha, ofMul_one, map_zero]
      exact zero_mem _
    · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, (a : F)⁻¹} : Finset F)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨r, hr, h⟩ := preDelta_fiveTerm (Units.mk0 x hx.1) a hx.2.1 ha fun h =>
        hx.2.2 (eq_inv_of_mul_eq_one_right h)
      exact ⟨r, hr, h⟩

/-- The homomorphism `a ∧ b ↦ f a * f b` given by a homomorphism `f` to `ℤ/2`. -/
def squarePairing {A : Type*} [AddCommGroup A] (f : A →+ ZMod 2) : ExteriorSquare A →+ ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (f a)).comp f) fun a b =>
        AddMonoidHom.ext fun c => by
          simp only [map_add, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
            add_mul, AddMonoidHom.add_apply])
      fun r a b => by
        simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.smul_apply,
          AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
          zsmul_eq_mul]) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, liftAddHom_tmul,
      AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply]
    rw [mul_comm, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The value of the pairing at a wedge. -/
theorem squarePairing_wedge {A : Type*} [AddCommGroup A] (f : A →+ ZMod 2) (a b : A) :
    squarePairing f (wedge a b) = f a * f b := rfl

/-- Over `ℚ` the exact differential does not vanish at `{-1}₂`: its value is the class of
`2 ∧ (-1)`. -/
theorem differential_symbol_neg_one_ne_zero :
    BlochGroup.differential (BlochGroup.symbol (-1 : ℚ)) ≠ 0 := by
  let v : Additive ℚˣ →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (Rat.padicValuation 2).ordUnits
  have hv : ∀ u : ℚˣ, v (ofMul u) = (padicValRat 2 (u : ℚ) : ZMod 2) := fun u =>
    congrArg (Int.cast : ℤ → ZMod 2) (ordUnits_padicValuation 2 u)
  have hv1 : v (ofMul (-1)) = 0 := by simp [hv]
  have hs1 : signBit (ofMul (-1)) = 1 := by simp [signBit]
  let P := squarePairing (v + signBit) + squarePairing signBit
  have hker : BlochGroup.wedgeNegSelf ℚ ≤ P.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.add_apply, squarePairing_wedge,
      squarePairing_wedge, neg_eq_neg_one_mul a, ofMul_mul, map_add, map_add,
      AddMonoidHom.add_apply, hv1, hs1]
    generalize (v + signBit) (ofMul a) = s
    generalize signBit (ofMul a) = t
    revert s t
    decide
  intro h
  rw [differential_symbol (-1 : ℚ) (by norm_num) (by norm_num), QuotientAddGroup.eq_zero_iff] at h
  have h0 := hker h
  have h2 : v (ofMul (Units.mk0 (1 - (-1) : ℚ) (by norm_num))) = 1 := by
    rw [hv, Units.val_mk0, show (1 - (-1) : ℚ) = (2 : ℕ) by norm_num, padicValRat.self one_lt_two]
    rfl
  have h3 : signBit (ofMul (Units.mk0 (1 - (-1) : ℚ) (by norm_num))) = 0 := by
    simp [signBit]
  have h4 : Units.mk0 (-1 : ℚ) (by norm_num) = -1 := Units.ext rfl
  rw [AddMonoidHom.mem_ker, AddMonoidHom.add_apply, squarePairing_wedge, squarePairing_wedge, h4,
    AddMonoidHom.add_apply, AddMonoidHom.add_apply, hv1, hs1, h2, h3] at h0
  exact absurd h0 (by decide)

/-- The rational differential forgets that value. -/
theorem delta_symbol_neg_one : BlochGroup.delta (BlochGroup.symbol (-1 : ℚ)) = 0 := by
  have h2 : (2 : ℤ) • BlochGroup.preDelta (BlochGroup.freeSymbol (-1 : ℚ)) = 0 := by
    have h : ofMul (-1 : ℚˣ) + ofMul (-1) = 0 := by rw [← ofMul_mul]; simp
    rw [preDelta_freeSymbol (-1 : ℚ) (by norm_num) (by norm_num),
      show Units.mk0 (-1 : ℚ) (by norm_num) = -1 from Units.ext rfl, two_smul, ← map_add, h,
      map_zero]
  change BlochGroup.preDelta (BlochGroup.freeSymbol (-1 : ℚ)) ⊗ₜ[ℤ] (1 : ℚ) = 0
  generalize BlochGroup.preDelta (BlochGroup.freeSymbol (-1 : ℚ)) = t at h2 ⊢
  rw [show (1 : ℚ) = (2 : ℤ) • (1 / 2 : ℚ) by norm_num, ← TensorProduct.smul_tmul, h2,
    TensorProduct.zero_tmul]

end Bloch

end BlochSanity

namespace KTheoryBlochFallback

theorem crossRatio_guard_holds_ne_fallback :
    BlochGroup.det2 (![1, 0] : Fin 2 → ℚ) ![2, 1] * BlochGroup.det2 ![0, 1] ![1, 1] ≠ 0 ∧
      BlochGroup.crossRatio (![1, 0] : Fin 2 → ℚ) ![0, 1] ![1, 1] ![2, 1] = 2 ∧
      BlochGroup.crossRatio (![1, 0] : Fin 2 → ℚ) ![0, 1] ![1, 1] ![2, 1] ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [BlochGroup.crossRatio, BlochGroup.det2]

end KTheoryBlochFallback

namespace BlochSanity

section Unsigned

variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

theorem tameSymbolAux_self (f : Additive Kˣ) :
    v.tameSymbolAux f f = (v.ordUnits f * v.ordUnits f) • ofMul (-1 : Kˣ) := by
  simp only [Valuation.tameSymbolAux, AddMonoidHom.mk'_apply, add_sub_cancel_right]

theorem unsigned_steinberg (x : Kˣ) (hx : (1 : K) - x ≠ 0) (h : v.ordUnits (ofMul x) = -1) :
    v.ordUnits (ofMul x) • ofMul (Units.mk0 _ hx) -
        v.ordUnits (ofMul (Units.mk0 _ hx)) • ofMul x =
      ofMul (-1 : Kˣ) + v.tameSymbolAux (ofMul (Units.mk0 _ hx)) (ofMul x) := by
  have hm : ofMul (-1 : Kˣ) + ofMul (-1) = 0 := by
    rw [← ofMul_mul]; simp only [mul_neg, mul_one, neg_neg, ofMul_one]
  have hne : v (x : K) ≠ 0 := by simp only [ne_eq, map_eq_zero, Units.ne_zero, not_false_eq_true]
  have hlog : WithZero.log (v (x : K)) = 1 := by
    simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul] at h
    omega
  have hlt : v (1 : K) < v (x : K) := by
    rw [map_one, ← WithZero.exp_log hne, hlog, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact zero_lt_one
  have hy : v.ordUnits (ofMul (Units.mk0 (1 - (x : K)) hx)) = -1 := by
    rw [← h]
    simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_mk0,
      v.map_sub_eq_of_lt_right hlt]
  simp only [Valuation.tameSymbolAux, AddMonoidHom.mk'_apply, h, hy]
  rw [← sub_eq_zero]
  have h2 : (2 : ℤ) • ofMul (-1 : Kˣ) = 0 := by rw [two_zsmul, hm]
  calc _ = -((2 : ℤ) • ofMul (-1 : Kˣ)) := by abel
    _ = 0 := by rw [h2, neg_zero]

theorem tameSymbolAux_steinberg_unsigned (x : Kˣ) (h : (1 : K) - x ≠ 0)
    (hx : v.ordUnits (ofMul x) = -1) :
    v.tameSymbolAux (ofMul (Units.mk0 (1 - (x : K)) h)) (ofMul x) =
      ofMul (-1 : Kˣ) + (ofMul x - ofMul (Units.mk0 (1 - (x : K)) h)) := by
  have hne : v (x : K) ≠ 0 := by simp only [ne_eq, map_eq_zero, Units.ne_zero, not_false_eq_true]
  have hlt : v (1 : K) < v (x : K) := by
    have hlog : WithZero.log (v (x : K)) = 1 := by
      simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul] at hx
      omega
    rw [map_one, ← WithZero.exp_log hne, hlog, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact zero_lt_one
  have hy : v.ordUnits (ofMul (Units.mk0 (1 - (x : K)) h)) = -1 := by
    rw [← hx]
    simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_mk0,
      v.map_sub_eq_of_lt_right hlt]
  simp only [Valuation.tameSymbolAux, AddMonoidHom.mk'_apply, hx, hy, Int.reduceMul, one_smul,
    neg_one_zsmul]
  abel

theorem unsigned_steinberg_uniformizer (π : Kˣ) (hπ : v.ordUnits (ofMul π) = 1)
    (h : (1 : K) - ((π⁻¹ : Kˣ) : K) ≠ 0) :
    v.ordUnits (ofMul π⁻¹) • ofMul (Units.mk0 _ h) -
        v.ordUnits (ofMul (Units.mk0 _ h)) • ofMul π⁻¹ - ofMul (-1 : Kˣ) ∈
      Subgroup.toAddSubgroup v.valuationSubring.principalUnitGroup := by
  have hv : v (π : K) = WithZero.exp (-1) := by
    have hne : v (π : K) ≠ 0 := by
      simp only [ne_eq, map_eq_zero, Units.ne_zero, not_false_eq_true]
    simp only [Valuation.ordUnits, AddMonoidHom.mk'_apply, toMul_ofMul] at hπ
    rw [← WithZero.exp_log hne, show WithZero.log (v (π : K)) = -1 by omega]
  obtain ⟨-, hu⟩ := unsigned_inv_uniformizer v π hv h
  rw [Additive.mem_toAddSubgroup]
  refine (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).1 ?_
  rw [toMul_sub, toMul_ofMul, Units.val_div_eq_div_val, Units.val_neg, Units.val_one, div_neg,
    div_one, ← neg_add', Valuation.map_neg]
  exact hu

theorem tameSymbolK2_uniformizer_self (π : Kˣ) (hπ : v (π : K) = WithZero.exp (-1)) :
    v.tameSymbolK2 (MilnorK2.symbol (ofMul π) (ofMul π)) = ofMul (-1) :=
  (tameSymbolK2_symbol v _ _).trans (tameSymbol_uniformizer_self v π hπ)

end Unsigned

theorem fiveTermRelations_map_preDelta_ne_bot :
    (BlochGroup.fiveTermRelations ℚ).map BlochGroup.preDelta ≠ ⊥ := by
  obtain ⟨P, hP⟩ : ∃ P : ExteriorSquare (Additive ℚˣ) →+ ZMod 2,
      ∀ (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0),
        P (wedge (ofMul (Units.mk0 a ha)) (ofMul (Units.mk0 b hb))) =
          ((padicValRat 2 a : ℤ) : ZMod 2) * ((padicValRat 2 b : ℤ) : ZMod 2) :=
    ⟨QuotientAddGroup.lift _ (TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft
            ((Int.castAddHom (ZMod 2)).comp (Rat.padicValuation 2).ordUnits a)).comp
            ((Int.castAddHom (ZMod 2)).comp (Rat.padicValuation 2).ordUnits))
          fun a b => AddMonoidHom.ext fun c => by
            simp only [map_add, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
              Function.comp_apply, add_mul, AddMonoidHom.add_apply])
        fun r a b => by
          simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.smul_apply,
            AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
            zsmul_eq_mul]) <| (AddSubgroup.closure_le _).2 <| by
        rintro _ ⟨a, b, rfl⟩
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, liftAddHom_tmul,
          AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
          Function.comp_apply]
        rw [mul_comm, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul],
      fun a b ha hb => by
        simp only [wedge_apply, QuotientAddGroup.lift_mk, liftAddHom_tmul,
          AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
          Function.comp_apply, ordUnits_padicValuation, Units.val_mk0, Int.coe_castAddHom]⟩
  let p : Fin 5 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1]]
  intro hbot
  have hp : Pairwise fun i j => BlochGroup.det2 (p i) (p j) ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [p, Matrix.cons_val, BlochGroup.det2]
  have hmem : _ ∈ (BlochGroup.fiveTermRelations ℚ).map BlochGroup.preDelta :=
    AddSubgroup.mem_map_of_mem BlochGroup.preDelta
      (show _ ∈ BlochGroup.fiveTermRelations ℚ from AddSubgroup.subset_closure ⟨p, hp, rfl⟩)
  rw [hbot, AddSubgroup.mem_bot] at hmem
  have h0 := congrArg P hmem
  have c1 : BlochGroup.crossRatio (p 1) (p 2) (p 3) (p 4) = 4 / 3 := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    norm_num
  have c2 : BlochGroup.crossRatio (p 0) (p 2) (p 3) (p 4) = 2 := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    norm_num
  have c3 : BlochGroup.crossRatio (p 0) (p 1) (p 3) (p 4) = 3 / 2 := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    norm_num
  have c4 : BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 4) = 3 := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    norm_num
  have c5 : BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 3) = 2 := by
    simp only [p, Matrix.cons_val, BlochGroup.crossRatio, BlochGroup.det2]
    norm_num
  rw [c1, c2, c3, c4, c5] at h0
  simp only [map_sub, map_add, map_neg, map_zero] at h0
  rw [preDelta_freeSymbol (4 / 3 : ℚ) (by norm_num) (by norm_num),
    preDelta_freeSymbol (2 : ℚ) (by norm_num) (by norm_num),
    preDelta_freeSymbol (3 / 2 : ℚ) (by norm_num) (by norm_num),
    preDelta_freeSymbol (3 : ℚ) (by norm_num) (by norm_num)] at h0
  simp only [hP] at h0
  have v1 : padicValRat 2 (1 - 4 / 3 : ℚ) = 0 := by
    rw [show (1 - 4 / 3 : ℚ) = -((3 : ℕ) : ℚ)⁻¹ by norm_num, padicValRat.neg, padicValRat.inv,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  have v2 : padicValRat 2 (1 - 3 / 2 : ℚ) = -1 := by
    rw [show (1 - 3 / 2 : ℚ) = -((2 : ℕ) : ℚ)⁻¹ by norm_num, padicValRat.neg, padicValRat.inv,
      padicValRat.self one_lt_two]
  have v3 : padicValRat 2 (3 / 2 : ℚ) = -1 := by
    rw [show (3 / 2 : ℚ) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.self one_lt_two,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  have v4 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  rw [v1, v2, v3, v4] at h0
  push_cast at h0
  have h1 : (1 : ZMod 2) = 0 := by linear_combination (-1 : ZMod 2) * h0
  exact one_ne_zero h1

theorem cokerPreDeltaEquiv {F : Type*} [Field F] :
    ∃ e : ExteriorSquare (Additive Fˣ) ⧸ (BlochGroup.preDelta (F := F)).range ≃+ MilnorK2 F,
      ∀ a b : Additive Fˣ, e (QuotientAddGroup.mk (wedge a b)) = MilnorK2.symbol a b := by
  let w : ExteriorSquare (Additive Fˣ) →+ MilnorK2 F :=
    QuotientAddGroup.lift _ (QuotientAddGroup.mk' _) <| (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add]
      have h := milnorK2_symbol_antisymm (toMul a) (toMul b)
      rw [ofMul_toMul, ofMul_toMul] at h
      change MilnorK2.symbol a b + MilnorK2.symbol b a = 0
      rw [h, neg_add_cancel]
  have hw : ∀ t, w (BlochGroup.preDelta t) = 0 := by
    intro t
    induction t using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single x n =>
      rw [BlochGroup.preDelta, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
      split_ifs with h
      · rw [map_zsmul, Units.mk0_val]
        change n • MilnorK2.symbol (ofMul (Units.mk0 _ h.2)) (ofMul (x : Fˣ)) = 0
        rw [milnorK2_symbol_one_sub_self _ h.2, zsmul_zero]
      · rw [zsmul_zero, map_zero]
  let f : ExteriorSquare (Additive Fˣ) ⧸ (BlochGroup.preDelta (F := F)).range →+ MilnorK2 F :=
    QuotientAddGroup.lift _ w <| by
      rintro _ ⟨t, rfl⟩
      exact hw t
  let g : MilnorK2 F →+ ExteriorSquare (Additive Fˣ) ⧸ (BlochGroup.preDelta (F := F)).range :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)) <|
      (AddSubgroup.closure_le _).2 <| by
        rintro _ ⟨x, h, rfl⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        change QuotientAddGroup.mk (wedge (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x)) = _
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨BlochGroup.freeSymbol (x : F), ?_⟩
        have e := preDelta_freeSymbol (x : F) x.ne_zero h
        rw [Units.mk0_val] at e
        exact e
  refine ⟨AddEquiv.mk' ⟨f, g, ?_, ?_⟩ (map_add f), fun a b => rfl⟩
  · intro c
    induction c using QuotientAddGroup.induction_on with | H c => ?_
    induction c using QuotientAddGroup.induction_on with | H c => ?_
    rfl
  · intro m
    induction m using QuotientAddGroup.induction_on with | H m => ?_
    rfl

end BlochSanity
