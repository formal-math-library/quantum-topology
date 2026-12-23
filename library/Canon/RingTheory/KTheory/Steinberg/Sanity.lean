import Canon.RingTheory.KTheory.Steinberg
import Canon.RingTheory.KTheory.Bloch
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open TensorProduct Additive AddCommGroup.ExteriorSquare

namespace SteinbergSanity

/-- `a ↦ [a < 0] ∈ ℤ/2` on `ℚ*`. -/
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

theorem signBit_neg_one : signBit (ofMul (-1 : ℚˣ)) = 1 := by
  simp only [signBit, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_neg, Units.val_one,
    Left.neg_neg_iff, zero_lt_one, ↓reduceIte]

/-- `x` and `1 - x` are never both negative. -/
theorem signBit_mul_steinberg (x : ℚˣ) (h : (1 : ℚ) - x ≠ 0) :
    signBit (ofMul (Units.mk0 (1 - (x : ℚ)) h)) * signBit (ofMul x) = 0 := by
  by_cases hx : (x : ℚ) < 0
  · simp only [signBit, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_mk0,
      not_lt.2 (show (0 : ℚ) ≤ 1 - x by linarith), ↓reduceIte, hx, mul_one]
  · simp only [signBit, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_mk0, sub_neg, hx,
      ↓reduceIte, mul_zero]

/-- The sign pairing `Λ²ℚ* → ℤ/2`, `a ∧ b ↦ [a < 0][b < 0]`. -/
def signPairing : ((Additive ℚˣ ⊗[ℤ] Additive ℚˣ) ⧸
    AddSubgroup.closure {t : Additive ℚˣ ⊗[ℤ] Additive ℚˣ | ∃ a b, t = a ⊗ₜ b + b ⊗ₜ a}) →+
      ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (signBit a)).comp signBit)
        fun a b => by
          ext c
          simp only [map_add, AddMonoidHom.toMultiplicativeRight_apply_apply,
            AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, add_mul,
            ofAdd_add, toAdd_mul, toAdd_ofAdd, AddMonoidHom.add_apply])
      fun r a b => by
        simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.smul_apply,
          AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, zsmul_eq_mul])
      <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, TensorProduct.liftAddHom_tmul,
      AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [mul_comm (signBit b), ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- `K₂(𝔽₃) = 0` in Matsumoto's presentation: the Steinberg relations exhaust `Λ²𝔽₃*`. -/
theorem steinbergRelations_zmod_three_eq_top : steinbergRelations (ZMod 3) = ⊤ := by
  have hu : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  have h2 : (1 : ZMod 3) - ((-1 : (ZMod 3)ˣ) : ZMod 3) ≠ 0 := by decide
  have hgen : (QuotientAddGroup.mk (ofMul (-1 : (ZMod 3)ˣ) ⊗ₜ[ℤ] ofMul (-1 : (ZMod 3)ˣ)) :
      (Additive (ZMod 3)ˣ ⊗[ℤ] Additive (ZMod 3)ˣ) ⧸ AddSubgroup.closure
        {t : Additive (ZMod 3)ˣ ⊗[ℤ] Additive (ZMod 3)ˣ | ∃ a b, t = a ⊗ₜ b + b ⊗ₜ a}) ∈
      steinbergRelations (ZMod 3) := by
    refine AddSubgroup.subset_closure ⟨-1, h2, ?_⟩
    congr 3
    exact Units.ext (by simp only [Units.val_mk0, Units.val_neg, Units.val_one]; decide)
  have hcases : ∀ a : Additive (ZMod 3)ˣ, a = 0 ∨ a = ofMul (-1) := fun a => by
    rcases hu (toMul a) with h | h
    · exact Or.inl (toMul_eq_one.1 h)
    · exact Or.inr h
  suffices hall : ∀ z, z ∈ steinbergRelations (ZMod 3) from eq_top_iff.2 fun z _ => hall z
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      rcases hcases a with rfl | rfl
      · rw [TensorProduct.zero_tmul]; exact zero_mem _
      rcases hcases b with rfl | rfl
      · rw [TensorProduct.tmul_zero]; exact zero_mem _
      exact hgen
    | add x y hx hy => rw [QuotientAddGroup.mk_add]; exact add_mem hx hy

/-- `{-1, -1} ≠ 0` in `K₂(ℚ)`: `(-1) ∧ (-1)` is not in the Steinberg relations of `ℚ`. -/
theorem neg_one_wedge_neg_one_not_mem_steinbergRelations_rat :
    (QuotientAddGroup.mk (ofMul (-1 : ℚˣ) ⊗ₜ[ℤ] ofMul (-1 : ℚˣ)) :
      (Additive ℚˣ ⊗[ℤ] Additive ℚˣ) ⧸ AddSubgroup.closure
        {t : Additive ℚˣ ⊗[ℤ] Additive ℚˣ | ∃ a b, t = a ⊗ₜ b + b ⊗ₜ a}) ∉
      steinbergRelations ℚ := by
  have hle : steinbergRelations ℚ ≤ signPairing.ker := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨x, h, rfl⟩
    simpa only [signPairing, SetLike.mem_coe, AddMonoidHom.mem_ker, QuotientAddGroup.lift_mk,
      liftAddHom_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
      Function.comp_apply, mul_eq_zero] using signBit_mul_steinberg x h
  intro hmem
  have h0 := hle hmem
  simp only [signPairing, AddMonoidHom.mem_ker, QuotientAddGroup.lift_mk, liftAddHom_tmul,
    AddMonoidHom.mk'_apply, signBit_neg_one, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
    Function.comp_apply, mul_one, one_ne_zero] at h0

/-- Degenerate case: `𝔽₂*` is trivial, so `Λ²𝔽₂* = 0` and the Steinberg relations of `𝔽₂` are
`⊥` (equally `⊤`). -/
theorem steinbergRelations_zmod_two_eq_bot : steinbergRelations (ZMod 2) = ⊥ := by
  have hu : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
  rw [eq_bot_iff]
  rintro z -
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      rw [show a = 0 from toMul_eq_one.1 (hu (toMul a)), TensorProduct.zero_tmul]
      exact zero_mem _
    | add x y hx hy => rw [QuotientAddGroup.mk_add]; exact add_mem hx hy

/-- `K₂(𝔽₃) = 0` through `MatsumotoK2`: Matsumoto's quotient for `𝔽₃` is a subsingleton. -/
theorem matsumotoK2_zmod_three_subsingleton : Subsingleton (MatsumotoK2 (ZMod 3)) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      rw [QuotientAddGroup.eq, steinbergRelations_zmod_three_eq_top]
      exact AddSubgroup.mem_top _

/-- `K₂(ℚ) ≠ 0` through `MatsumotoK2`: the class of `(-1) ∧ (-1)` is nonzero. -/
theorem matsumotoK2_rat_nontrivial : Nontrivial (MatsumotoK2 ℚ) := by
  refine ⟨⟨QuotientAddGroup.mk (QuotientAddGroup.mk (ofMul (-1 : ℚˣ) ⊗ₜ[ℤ] ofMul (-1 : ℚˣ))),
    0, ?_⟩⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  exact neg_one_wedge_neg_one_not_mem_steinbergRelations_rat

/-- The ambient group of `steinbergRelations` is `Λ²F*` of `Canon.RingTheory.KTheory.Bloch`,
`AddCommGroup.ExteriorSquare (Additive Fˣ)` (Cluster ensembles §6.2: `⊗²A` modulo
`a ⊗ b + b ⊗ a`), and its generators are the wedges `(1 - x) ∧ x` of `ExteriorSquare.wedge`. -/
theorem steinbergRelations_eq_closure_wedge (F : Type*) [Field F] :
    (steinbergRelations F : AddSubgroup (AddCommGroup.ExteriorSquare (Additive Fˣ))) =
      AddSubgroup.closure {t | ∃ (x : Fˣ) (h : (1 : F) - x ≠ 0),
        t = wedge (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x)} := rfl

/-- `MatsumotoK2 F` is `Λ²F* / ⟨(1 - x) ∧ x⟩` with `Λ²F*` the `ExteriorSquare` of `Bloch`. -/
theorem matsumotoK2_eq_exteriorSquare_quotient (F : Type*) [Field F] :
    MatsumotoK2 F = (AddCommGroup.ExteriorSquare (Additive Fˣ) ⧸ steinbergRelations F) := rfl

/-- The Steinberg relation `{1 - x, x} = 0` in `MilnorK2 F`. -/
theorem milnorK2_symbol_one_sub_self {F : Type*} [Field F] (x : Fˣ) (h : (1 : F) - x ≠ 0) :
    MilnorK2.symbol (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x) = 0 := by
  show QuotientAddGroup.mk _ = _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, h, rfl⟩

/-- `{-x, x} = 0` in `MilnorK2 F`, from the Steinberg relations of `x` and `x⁻¹`. -/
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
    AddMonoidHom.neg_apply, SteinbergSanity.milnorK2_symbol_one_sub_self x h1, zero_add,
    neg_eq_zero, show ofMul x = -ofMul x⁻¹ by rw [ofMul_inv, neg_neg], map_neg,
    SteinbergSanity.milnorK2_symbol_one_sub_self x⁻¹ h1i, neg_zero]

/-- Antisymmetry `{x, y} + {y, x} = 0` in `MilnorK2 F`. -/
theorem milnorK2_symbol_add_symbol_swap {F : Type*} [Field F] (x y : Fˣ) :
    MilnorK2.symbol (ofMul x) (ofMul y) + MilnorK2.symbol (ofMul y) (ofMul x) = 0 := by
  have h₁ : MilnorK2.symbol (ofMul (-(x * y))) (ofMul x) =
      MilnorK2.symbol (ofMul y) (ofMul x) := by
    rw [← neg_mul, ofMul_mul, map_add, AddMonoidHom.add_apply,
      SteinbergSanity.milnorK2_symbol_neg_self, zero_add]
  have h₂ : MilnorK2.symbol (ofMul (-(x * y))) (ofMul y) =
      MilnorK2.symbol (ofMul x) (ofMul y) := by
    rw [← mul_neg, ofMul_mul, map_add, AddMonoidHom.add_apply,
      SteinbergSanity.milnorK2_symbol_neg_self, add_zero]
  have h := SteinbergSanity.milnorK2_symbol_neg_self (x * y)
  rw [ofMul_mul x y, map_add, h₁, h₂, add_comm] at h
  exact h

/-- Every `a ⊗ b + b ⊗ a` lies in the subgroup of `F* ⊗ F*` generated by the elements
`(1 - x) ⊗ x`, so that the quotient by the latter factors through `Λ²F*`. -/
theorem symm_le_milnorRelations (F : Type*) [Field F] :
    AddSubgroup.closure {t : Additive Fˣ ⊗[ℤ] Additive Fˣ | ∃ a b, t = a ⊗ₜ b + b ⊗ₜ a} ≤
      AddSubgroup.closure {t : Additive Fˣ ⊗[ℤ] Additive Fˣ | ∃ (x : Fˣ) (h : (1 : F) - x ≠ 0),
        t = ofMul (Units.mk0 (1 - (x : F)) h) ⊗ₜ ofMul x} := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  have h := SteinbergSanity.milnorK2_symbol_add_symbol_swap (toMul a) (toMul b)
  rw [ofMul_toMul, ofMul_toMul] at h
  rw [SetLike.mem_coe, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add]
  exact h

/-- Matsumoto's presentation in the source's form: `MilnorK2 F ≃+ MatsumotoK2 F`, sending the
symbol `{a, b}` to the class of `a ∧ b` (Moduli spaces of local systems §14: `K₂(F)` is `Λ²F*`
modulo the Steinberg relations; Cluster ensembles §6.2, (91)). -/
theorem milnorK2_addEquiv_matsumotoK2 (F : Type*) [Field F] :
    ∃ e : MilnorK2 F ≃+ MatsumotoK2 F, ∀ a b : Fˣ,
      e (MilnorK2.symbol (ofMul a) (ofMul b)) =
        (QuotientAddGroup.mk (wedge (ofMul a) (ofMul b) :
          AddCommGroup.ExteriorSquare (Additive Fˣ)) : MatsumotoK2 F) := by
  have hmap : (AddSubgroup.closure {t : Additive Fˣ ⊗[ℤ] Additive Fˣ |
      ∃ (x : Fˣ) (h : (1 : F) - x ≠ 0), t = ofMul (Units.mk0 (1 - (x : F)) h) ⊗ₜ ofMul x}).map
        (QuotientAddGroup.mk' _) = steinbergRelations F := by
    rw [AddMonoidHom.map_closure]
    refine congrArg AddSubgroup.closure ?_
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, QuotientAddGroup.coe_mk']
    constructor
    · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩
      exact ⟨x, h, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨_, ⟨x, h, rfl⟩, rfl⟩
  exact ⟨(QuotientAddGroup.quotientQuotientEquivQuotient _ _
      (SteinbergSanity.symm_le_milnorRelations F)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hmap), fun a b => rfl⟩

/-- `{-1, -1} ≠ 0` in `K₂(ℚ)`, in Matsumoto's quotient itself: the class of `(-1) ∧ (-1)` in
`MatsumotoK2 ℚ` is not zero. Fails when the squares `a ∧ a` are added to, or put in place of, the
Steinberg relations. -/
theorem matsumotoK2_mk_neg_one_neg_one_rat_ne_zero :
    ∃ x : MatsumotoK2 ℚ,
      x = QuotientAddGroup.mk (QuotientAddGroup.mk (ofMul (-1 : ℚˣ) ⊗ₜ[ℤ] ofMul (-1 : ℚˣ))) ∧
        x ≠ 0 := by
  refine ⟨_, rfl, ?_⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  exact neg_one_wedge_neg_one_not_mem_steinbergRelations_rat

/-- The Steinberg relation in Matsumoto's quotient: the class of `(1 - x) ∧ x` in `MatsumotoK2 F`
is zero, for every `x ≠ 1` in `F*`. -/
theorem matsumotoK2_mk_one_sub_self {F : Type*} [Field F] (x : Fˣ) (h : (1 : F) - x ≠ 0)
    (y : MatsumotoK2 F) (hy : y = QuotientAddGroup.mk
      (QuotientAddGroup.mk (ofMul (Units.mk0 (1 - (x : F)) h) ⊗ₜ[ℤ] ofMul x))) :
    y = 0 := by
  rw [hy, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, h, rfl⟩

end SteinbergSanity
