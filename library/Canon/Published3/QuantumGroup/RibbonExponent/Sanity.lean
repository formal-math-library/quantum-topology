import Canon.Published3.QuantumGroup.RibbonExponent
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.QuantumSl2.UhRibbon.Scalar
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeA2

/-!
# Tests of the exponent of the ribbon element

* The values for `sl₂`, for the vector representation of `sl₃` and for the trivial representation.
* For `sl₂` the ribbon element acts on the module of dimension `n + 1` by `q` to this power.
* The exponent in terms of the invariant form on weights, and the twist scalar of the library.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup PowerSeries

/-- Value. The exponent at the weight `0` is `0`. -/
theorem ribbonExponent_zero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) :
    ribbonExponent C 0 = 0 := by
  simp [ribbonExponent, CartanDatum.scaledWeightForm]

/-- Value. For `sl₂` the exponent is `-n (n + 2) / 4`. -/
theorem ribbonExponent_typeA_one (n : ℤ) :
    ribbonExponent (CartanDatum.typeA 1) (fun _ => n) = -(n * (n + 2)) / 4 := by
  rw [ribbonExponent, Verlinde.TypeA1.scaledWeightForm_eq, Verlinde.TypeA1.index_eq]
  simp [CartanDatum.rho]
  ring

/-- Value. For the vector representation of `sl₃` the exponent is `-4 / 3`. -/
theorem ribbonExponent_typeA_two : ribbonExponent (CartanDatum.typeA 2) ![1, 0] = -4 / 3 := by
  rw [ribbonExponent, Verlinde.TypeA2.scaledWeightForm_eq, Verlinde.TypeA2.index_eq]
  norm_num [CartanDatum.rho]

/-- Characterisation. For a simple Lie algebra the form is the one for which the short roots have
square length `2`. -/
theorem ribbonExponent_eq_weightForm {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (μ : I → ℤ) :
    ribbonExponent C μ = -C.weightForm μ (μ + 2 • C.rho) / 2 := by
  have h : ⨅ i, C.d i = 1 := by
    obtain ⟨-, -, i, hi⟩ := hC
    have : Nonempty I := ⟨i⟩
    exact le_antisymm (hi ▸ ciInf_le (OrderBot.bddBelow _) i) (le_ciInf fun j => C.d_pos j)
  rw [ribbonExponent, CartanDatum.weightForm, h]
  push_cast
  ring

/-- Link. With `q = exp h` the inverse of the twist scalar is `q` to this power. -/
theorem inv_twistScalar_eq_exp_ribbonExponent {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) {s : ℚ⟦X⟧ˣ}
    (hs : (s : ℚ⟦X⟧) = rescale (1 / (2 * C.index) : ℚ) (exp ℚ)) (μ : I → ℤ) :
    (((C.twistScalar s μ)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = rescale (ribbonExponent C μ) (exp ℚ) := by
  have hadd : ∀ a b : ℚ, rescale a (exp ℚ) * rescale b (exp ℚ) = rescale (a + b) (exp ℚ) :=
    exp_mul_exp_eq_exp_add
  have h : ∀ m : ℤ, ((s ^ m : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = rescale (m * (1 / (2 * C.index)) : ℚ) (exp ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, hs, hadd]
      push_cast
      ring_nf
    | pred m ih =>
      refine s.isUnit.mul_right_cancel ?_
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, hs, hadd]
      push_cast
      ring_nf
  rw [CartanDatum.twistScalar, ← zpow_neg, h, ribbonExponent]
  push_cast
  ring_nf

section SlTwo

open _root_.QuantumSl2 UhRibbon StructureMaps CartanSeries

/-- Property. The ribbon element of `U_h(sl₂)` acts on the module of dimension `n + 1` as `q` to
this power. -/
theorem rep_ribbonElement (S : HopfStructure) (n : ℕ) : rep n S.ribbonElement =
    rescale (ribbonExponent (CartanDatum.typeA 1) fun _ => n) (exp ℚ) • 1 := by
  have hr := rep_scalar (n := n) (ribbonElement_mem S).1 (commute_ribbonElement S)
  have hl : rep n S.ribbonElement (Fin.last n) (Fin.last n) = rep n S.ribbonElement 0 0 := by
    conv_lhs => rw [hr]
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hF : ∀ i, rep n (gen 0 .F : Uh) i (Fin.last n) = 0 := fun i => by
    rw [rep_gen, repGen, Matrix.of_apply, if_neg]
    have := i.2
    simp only [Fin.val_last]
    omega
  have hcol : ∀ (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ⟦X⟧) (b : Fin (n + 1)) (m : ℕ),
      (∀ l, B l b = 0) → (A * B ^ (m + 1)) b b = 0 := fun A B b m hB => by
    rw [pow_succ, ← mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hB, mul_zero]
  have hc : (-(C (-(n : ℚ)) * C (-(n : ℚ))) : ℚ⟦X⟧) =
      algebraMap ℚ⟦X⟧ ℚ⟦X⟧ (C (-(n : ℚ) ^ 2)) := by
    rw [← map_mul, ← map_neg, Algebra.algebraMap_self, RingHom.id_apply]
    ring_nf
  rw [hr, ← hl, ribbonElement_eq, rep_extreme (-(n : ℚ)) (Fin.last n) _
    (rescale (-(n : ℚ) / 2) (exp ℚ)) (by simp; ring)
      (by
        rw [pow_zero, pow_zero, one_mul, mul_one, K_eq_expElt, rep_expH, Matrix.diagonal_apply_eq]
        simp only [Fin.val_last]
        ring_nf)
      fun m => by
        rw [map_mul, map_pow _ (-(gen 0 .F * K 0)), map_neg, map_mul]
        refine hcol _ _ _ m fun l => ?_
        rw [Matrix.neg_apply, map_mul, K_eq_expElt, rep_expH, Matrix.mul_diagonal, hF, zero_mul,
          neg_zero], hc, expElt_const, Algebra.algebraMap_self, RingHom.id_apply,
    exp_mul_exp_eq_exp_add, ← Int.cast_natCast, ribbonExponent_typeA_one]
  push_cast
  ring_nf

end SlTwo

end Published3.QuantumGroup
