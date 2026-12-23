/-
Tests for homomorphisms from the second `K`-group of a field onto its roots of unity.
-/
import Canon.Lemmas.MilnorK2.ComplexSymbol
import Canon.RingTheory.KTheory.Bloch.SurjectiveSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for surjective symbols

* The Hilbert symbol of the real numbers is one: `{a, b}` goes to `-1` if `a` and `b` are negative
  and to `1` otherwise. It is the only one.
* With finitely many roots of unity, all surjective symbols have the same kernel.
* The field with two elements has the trivial one.
* The complex numbers have none, although there are homomorphisms from `K₂(ℂ)` onto the roots of
  unity all of whose kernel is divisible in `K₂(ℂ)`.
-/

namespace SurjectiveSymbolSanity

open TensorProduct Additive MilnorK2

/-- With finitely many roots of unity, the kernel of a surjective symbol is determined. -/
theorem ker_le {F : Type*} [Field F] [Finite (CommGroup.torsion Fˣ)] (α β : SurjectiveSymbol F) :
    α.toHom.ker ≤ β.toHom.ker := fun w hw => by
  obtain ⟨w', -, rfl⟩ := α.ker_divisible w hw (Nat.card (CommGroup.torsion Fˣ)) Nat.card_pos
  rw [AddMonoidHom.mem_ker, map_nsmul]
  exact pow_card_eq_one' (x := toMul (β.toHom w'))

/-- The complex numbers have no surjective symbol. -/
theorem isEmpty_complex : IsEmpty (SurjectiveSymbol ℂ) := ⟨fun α => by
  have h1 : (-1 : ℂˣ) ∈ CommGroup.torsion ℂˣ := (CommGroup.mem_torsion _).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [neg_one_sq]⟩)
  obtain ⟨w, hw⟩ := α.surjective (ofMul ⟨-1, h1⟩)
  have h2 : 2 • w ∈ α.toHom.ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul, hw]
    exact Subtype.ext (neg_one_sq (R := ℂˣ))
  obtain ⟨w', hw', h⟩ := α.ker_divisible _ h2 2 two_pos
  obtain ⟨d, -, hd⟩ := exists_divide (F := ℂ) two_pos
  obtain rfl : w' = w := by rw [← hd w', h, hd]
  have : (-1 : ℂ) = 1 := congrArg (fun t : Additive (CommGroup.torsion ℂˣ) =>
    (((toMul t : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)) (hw.symm.trans hw')
  norm_num at this⟩

/-- The roots of unity of the real numbers are `1` and `-1`. -/
theorem real_eq_or (t : CommGroup.torsion ℝˣ) : ((t : ℝˣ) : ℝ) = 1 ∨ ((t : ℝˣ) : ℝ) = -1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 t.2)
  have h' : |((t : ℝˣ) : ℝ)| ^ n = 1 := by
    rw [← abs_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, abs_one]
  exact eq_or_eq_neg_of_abs_eq ((pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').1 h')

/-- The root of unity `-1`. -/
def negOne : CommGroup.torsion ℝˣ :=
  ⟨-1, (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩)⟩

/-- The sign of a real number: `0` for a positive and `1` for a negative number. -/
noncomputable def sign : Additive ℝˣ →+ ZMod 2 :=
  AddMonoidHom.mk' (fun a => if ((toMul a : ℝˣ) : ℝ) < 0 then 1 else 0) fun a b => by
    rcases lt_or_gt_of_ne (toMul a).ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne (toMul b).ne_zero with hb | hb
    · simp [ha, hb, (mul_pos_of_neg_of_neg ha hb).le.not_gt, CharTwo.add_self_eq_zero]
    · simp [ha, hb.le.not_gt, mul_neg_of_neg_of_pos ha hb]
    · simp [ha.le.not_gt, hb, mul_neg_of_pos_of_neg ha hb]
    · simp [ha.le.not_gt, hb.le.not_gt, (mul_pos ha hb).le.not_gt]

/-- The Hilbert symbol of the real numbers, written additively. -/
noncomputable def hilbert : MilnorK2 ℝ →+ ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (sign a)).comp sign)
      fun a b => by ext c; simp [add_mul]) fun m a b => by simp [mul_left_comm, mul_assoc]) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨x, h, rfl⟩
      by_cases hx : (x : ℝ) < 0
      · simp [sign, (show (0 : ℝ) ≤ 1 - x by linarith).not_gt]
      · simp [sign, hx]

/-- The Hilbert symbol of the real numbers with values in the roots of unity. -/
noncomputable def hilbertHom : MilnorK2 ℝ →+ Additive (CommGroup.torsion ℝˣ) :=
  (ZMod.lift 2 ⟨zmultiplesHom _ (ofMul negOne), Subtype.ext (neg_one_sq (R := ℝˣ))⟩).comp hilbert

/-- The values of the Hilbert symbol. -/
theorem hilbertHom_symbol (a b : ℝˣ) : hilbertHom (symbol (ofMul a) (ofMul b)) =
    if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then ofMul negOne else 0 := by
  have h : hilbertHom (symbol (ofMul a) (ofMul b)) = ZMod.lift 2 ⟨zmultiplesHom _ (ofMul negOne),
    Subtype.ext (neg_one_sq (R := ℝˣ))⟩ (sign (ofMul a) * sign (ofMul b)) := rfl
  rw [h]
  by_cases ha : (a : ℝ) < 0 <;> by_cases hb : (b : ℝ) < 0 <;> simp [sign, ha, hb]
  exact (ZMod.lift_coe 2 _ 1).trans (one_zsmul _)

/-- Every non-zero real number is an `n`-th power up to sign. -/
theorem exists_eq_pow_mul (a : ℝˣ) {n : ℕ} (hn : 0 < n) :
    ∃ (r : ℝˣ) (i : ℤ), a = r ^ n * (-1) ^ i := by
  have h : 0 < |(a : ℝ)| := abs_pos.2 a.ne_zero
  have hr : Units.mk0 (|(a : ℝ)| ^ (n⁻¹ : ℝ)) (Real.rpow_pos_of_pos h _).ne' ^ n =
      Units.mk0 |(a : ℝ)| h.ne' := Units.ext (Real.rpow_inv_natCast_pow h.le hn.ne')
  refine ⟨_, if (a : ℝ) < 0 then 1 else 0, Eq.trans ?_ (congrArg (· * _) hr.symm)⟩
  split_ifs with ha
  · exact Units.ext (by simp [abs_of_neg ha])
  · exact Units.ext (by simp [abs_of_nonneg (not_lt.1 ha)])

/-- `K₂(ℝ)` is divisible up to multiples of `{-1, -1}`. -/
theorem exists_eq_nsmul_add (w : MilnorK2 ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (d : MilnorK2 ℝ) (k : ℤ), w = n • d + k • symbol (ofMul (-1)) (ofMul (-1)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a b =>
    obtain ⟨r, i, ha⟩ := exists_eq_pow_mul (toMul a) hn
    obtain ⟨s, j, hb⟩ := exists_eq_pow_mul (toMul b) hn
    have ha' : a = n • ofMul r + i • ofMul (-1) := ha
    have hb' : b = n • ofMul s + j • ofMul (-1) := hb
    have h₁ : symbol a b = n • symbol (ofMul r) b + i • symbol (ofMul (-1)) b := by
      conv_lhs => rw [ha']
      simp
    have h₂ : symbol (ofMul (-1)) b = n • symbol (ofMul (-1)) (ofMul s) +
        j • symbol (ofMul (-1)) (ofMul (-1)) := by
      conv_lhs => rw [hb']
      simp
    refine ⟨symbol (ofMul r) b + i • symbol (ofMul (-1)) (ofMul s), i * j, h₁.trans ?_⟩
    rw [congrArg (i • ·) h₂, smul_add, smul_add, smul_smul, smul_comm i n, add_assoc]
  | add x y hx hy =>
    obtain ⟨d, k, hd⟩ := hx
    obtain ⟨e, l, he⟩ := hy
    exact ⟨d + e, k + l, by rw [QuotientAddGroup.mk_add, hd, he, smul_add, add_smul]; abel⟩

/-- **The real numbers.** The Hilbert symbol is surjective with divisible kernel. -/
noncomputable def real : SurjectiveSymbol ℝ where
  toHom := hilbertHom
  surjective t := by
    rcases real_eq_or (toMul t) with h | h
    · exact ⟨0, Subtype.ext (Units.ext h.symm)⟩
    · exact ⟨symbol (ofMul (-1)) (ofMul (-1)), (by simp [hilbertHom_symbol] :
        _ = ofMul negOne).trans (Subtype.ext (Units.ext h.symm))⟩
  ker_divisible w hw n hn := by
    have h₂ : ∀ t : Additive (CommGroup.torsion ℝˣ), 2 • t = 0 := fun t =>
      Subtype.ext (Units.ext (by
        show (((toMul t : CommGroup.torsion ℝˣ) : ℝˣ) : ℝ) ^ 2 = 1
        rcases real_eq_or (toMul t) with h | h <;> simp [h]))
    have hε : (2 : ℤ) • symbol (ofMul (-1 : ℝˣ)) (ofMul (-1)) = 0 := by
      rw [← map_zsmul, ← ofMul_zpow]
      simp
    obtain ⟨d, k, rfl⟩ := exists_eq_nsmul_add w (Nat.mul_pos hn two_pos)
    have hk : k • ofMul negOne = 0 := by
      have h : hilbertHom (symbol (ofMul (-1)) (ofMul (-1))) = ofMul negOne := by
        simp [hilbertHom_symbol]
      rw [AddMonoidHom.mem_ker, map_add, map_nsmul, map_zsmul, h, mul_smul, h₂, smul_zero,
        zero_add] at hw
      exact hw
    obtain ⟨m, rfl⟩ : Even k := by
      by_contra h
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 h
      rw [add_smul, mul_smul, one_smul, ofNat_zsmul, h₂, zero_add] at hk
      have : (-1 : ℝ) = 1 := congrArg (fun t : Additive (CommGroup.torsion ℝˣ) =>
        (((toMul t : CommGroup.torsion ℝˣ) : ℝˣ) : ℝ)) hk
      norm_num at this
    exact ⟨2 • d, by rw [AddMonoidHom.mem_ker, map_nsmul, h₂], by
      rw [← two_mul, mul_comm 2 m, mul_smul m, hε, smul_zero, add_zero, mul_smul]⟩

/-- Over the real numbers the Hilbert symbol is the only surjective symbol. -/
theorem toHom_eq_real (α : SurjectiveSymbol ℝ) : α.toHom = real.toHom := by
  have : Finite (CommGroup.torsion ℝˣ) :=
    Finite.of_injective (β := ({1, -1} : Set ℝ)) (fun t => ⟨((t : ℝˣ) : ℝ), real_eq_or t⟩)
      fun s t h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  have h1 : ∀ (β : SurjectiveSymbol ℝ) (w : MilnorK2 ℝ),
      (((toMul (β.toHom w) : CommGroup.torsion ℝˣ) : ℝˣ) : ℝ) = 1 ↔ w ∈ β.toHom.ker := fun β w =>
    ⟨fun h => Subtype.ext (Units.ext h), fun h => by rw [AddMonoidHom.mem_ker.1 h]; rfl⟩
  refine AddMonoidHom.ext fun w => Subtype.ext (Units.ext ?_)
  show (((toMul (α.toHom w) : CommGroup.torsion ℝˣ) : ℝˣ) : ℝ) =
    (((toMul (real.toHom w) : CommGroup.torsion ℝˣ) : ℝˣ) : ℝ)
  by_cases hw : w ∈ α.toHom.ker
  · rw [(h1 α w).2 hw, (h1 real w).2 (ker_le α real hw)]
  · rw [(real_eq_or _).resolve_left fun h => hw ((h1 α w).1 h),
      (real_eq_or _).resolve_left fun h => hw (ker_le real α ((h1 real w).1 h))]

/-- The field with two elements has the trivial surjective symbol. -/
def zmodTwo : SurjectiveSymbol (ZMod 2) where
  toHom := 0
  surjective t := ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
  ker_divisible w _ n _ := by
    have h : AddMonoidHom.id (MilnorK2 (ZMod 2)) = 0 := hom_ext fun a b => by
      rw [Subsingleton.elim a 0, map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
    exact ⟨0, rfl, (smul_zero n).trans (DFunLike.congr_fun h w).symm⟩

end SurjectiveSymbolSanity
