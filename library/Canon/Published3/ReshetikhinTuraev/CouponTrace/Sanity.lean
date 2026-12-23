/-
Tests for closed braids with coupons.
-/
import Canon.Published3.ReshetikhinTuraev.CouponTrace
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.ReshetikhinTuraev.Examples

/-!
# Tests for `Published3.ReshetikhinTuraev.couponTrace`

* The invariant of a coloured closed braid is the case of the projections of a direct sum.
* A circle with a coupon has the trace of the coupon as its value, and two unlinked circles have the
  product of the two traces.
* The closure of one positive crossing is a circle with both coupons and a positive kink.
* Coupons slide along the strands through the braid.
-/

namespace Published3.ReshetikhinTuraev

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat Braid _root_.ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The invariant of a closed braid whose components are coloured by members of a family `V` is the
value of the closed braid in the direct sum of the family, with the projections to the colours as
coupons. -/
theorem colouredTrace_eq_couponTrace [Preadditive C] {I : Type*} (V : I → C) [HasBiproduct V]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    braidClosureValue.colouredTrace θ V w col = couponTrace θ w fun a =>
      biproduct.π V (col (Component.mk w a)) ≫ biproduct.ι V (col (Component.mk w a)) := rfl

/-- The value of a closed braid does not change when each coupon is moved once along its strand,
from the lower end through the braid and around the closure. -/
theorem couponTrace_comp_strandPerm {X : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (f : Fin n → (X ⟶ X)) :
    couponTrace θ w (fun a => f (strandPerm w a)) = couponTrace θ w f := by
  rw [couponTrace, couponTrace, tensorPowMap_comp_rep_strandPerm w f, ribbonTrace_comm]

/-- The closure of the trivial braid on one strand is a circle.  With a coupon on it, its value is
the trace of the label. -/
theorem couponTrace_one {X : C} (f : X ⟶ X) :
    couponTrace θ (n := 1) [] (fun _ => f) = ribbonTrace θ f := by
  have h : (BraidRep.rep X 1 (Braid.BraidGroup.mk 1 (FreeGroup.mk []))).hom = 𝟙 _ := by
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  rw [couponTrace, h, Category.comp_id]
  show ribbonTrace θ (f ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [← ribbonTrace_conj θ (ρ_ X).symm f, Iso.symm_inv, Iso.symm_hom, tensorHom_id,
    ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two unlinked circles have the product of the traces of their labels as their value. -/
theorem couponTrace_two {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X : C} (f g : X ⟶ X) :
    couponTrace θ (n := 2) [] ![f, g] = ribbonTrace θ f ≫ ribbonTrace θ g := by
  have h : (BraidRep.rep X 2 (BraidGroup.mk 2 (FreeGroup.mk []))).hom = 𝟙 _ := by
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  rw [couponTrace, h]
  show ribbonTrace θ ((f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) ≫ 𝟙 (X ⊗ (X ⊗ 𝟙_ C))) = _
  rw [tensorHom_comp_eq_conj (𝟙 (X ⊗ (X ⊗ 𝟙_ C))) (𝟙 (X ⊗ X)) (by simp), ribbonTrace_conj,
    Category.comp_id, ribbonTrace_tensorHom hθ]

/-- The closure of one positive crossing is a circle with a positive kink and both coupons on it. -/
theorem couponTrace_σ {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X : C} (f g : X ⟶ X) :
    couponTrace θ (n := 2) [(0, true)] ![f, g] = ribbonTrace θ (f ≫ g ≫ θ.hom.app X) := by
  have h : (f ⊗ₘ g) ≫ (β_ X X).hom = f ▷ X ≫ (β_ X X).hom ≫ g ▷ X := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, BraidedCategory.braiding_naturality_right]
  show ribbonTrace θ ((f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) ≫
    (BraidRep.rep X 2 (BraidGroup.σ (n := 2) (0 : Fin 1))).hom) = _
  rw [tensorHom_comp_eq_conj _ _ (BraidRep.rep_two_σ_hom X), ribbonTrace_conj, h, ← Category.assoc,
    ribbonTrace_comm, ← comp_whiskerRight_assoc, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  have h1 : @Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) X X
      ((g ≫ f) ▷ X ≫ (β_ X X).hom) = (g ≫ f) ≫ θ.hom.app X := by
    let _ := twistedPairing θ X
    rw [Pivotal.rightPartialTrace_comp_left]
    exact congrArg ((g ≫ f) ≫ ·) (Pivotal.rightPartialTrace_braiding X Xᘁ (θ.app X))
  have h2 : θ.hom.app X ≫ g = g ≫ θ.hom.app X := (θ.hom.naturality g).symm
  rw [h1, Category.assoc, ribbonTrace_comm, Category.assoc, h2]

/-- In a category of graded lines, the line of degree `1` has the dimension `3` and the twist `6`.
The closure of one positive crossing with the coupons `2` and `5` has the value
`180 = 2 * 5 * 6 * 3`. -/
theorem endScalar_couponTrace_line :
    endScalar ℚ (couponTrace lineTwist (n := 2) [(0, true)]
      ![(2 : ℚ) • 𝟙 (TubaWenzl.line 1), (5 : ℚ) • 𝟙 (TubaWenzl.line 1)]) = 180 := by
  rw [couponTrace_σ isTwist_lineTwist, Pointed.endScalar_eq_scalar,
    Pointed.scalar_ribbonTrace (x := TubaWenzl.line 1), lineTwist]
  simp only [Pointed.scalar_comp, Pointed.scalar_smul, Pointed.scalar_id,
    Pointed.scalar_autOfUnits_hom_app]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit, TubaWenzl.powBicharacter]
  norm_num

end Published3.ReshetikhinTuraev
