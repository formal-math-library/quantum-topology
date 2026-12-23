/-
Tests of the endomorphism of a strand given by a loop around it.
-/
import Canon.CGP.ModifiedDim
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.ModifiedTrace.Sanity
import Canon.Published2.RibbonCategory.Encircle
import Canon.RelativeModular

/-!
# Tests for a strand encircled by a loop with a coupon

* In every ribbon category: a loop without a coupon is the open Hopf link, a loop around the unit
  object is the trace of its coupon, the loop slides along the strand, the coupon slides along the
  loop, and a loop coloured by a tensor product is two loops.
* In the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/4`, values as numbers modulo `5`.
* For the weight modules of the unrolled quantum group of `sl₂`, the value of the open Hopf link of
  two modules `V_α` and `V_β`.
-/

namespace Published2.RibbonCategory.EncircleSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace
  ModifiedTrace.Example

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A loop without a coupon is the circle coloured `W` around the strand `X`: the right partial
trace of the double braiding. -/
theorem encircle_id (θ : 𝟭 C ≅ 𝟭 C) (W X : C) :
    encircle θ (𝟙 W) X = RelativeModular.encircle θ W X := by
  rw [encircle, whiskerLeft_id, Category.id_comp, RelativeModular.encircle]

/-- A loop around the unit object is a free loop: the trace of its coupon. -/
theorem encircle_tensorUnit (θ : 𝟭 C ≅ 𝟭 C) {W : C} (f : W ⟶ W) :
    encircle θ f (𝟙_ C) = ribbonTrace θ f := by
  rw [encircle, ← rightPartialTrace_endomorphism]
  congr 1
  simp

/-- The loop slides along the strand: encircling is natural in the strand. -/
theorem encircle_naturality (θ : 𝟭 C ≅ 𝟭 C) {W X Y : C} (f : W ⟶ W) (g : X ⟶ Y) :
    g ≫ encircle θ f Y = encircle θ f X ≫ g := by
  have h := rightPartialTrace_natural θ W g (Y ◁ f ≫ (β_ Y W).hom ≫ (β_ W Y).hom) (𝟙 Y)
  have h' := rightPartialTrace_natural θ W (𝟙 X) (X ◁ f ≫ (β_ X W).hom ≫ (β_ W X).hom) g
  rw [Category.comp_id] at h
  rw [Category.id_comp] at h'
  rw [encircle, encircle, ← h, ← h']
  congr 1
  simpa using (whisker_exchange g f).symm

/-- A coupon slides along the loop: `f ≫ g` and `g ≫ f` give the same endomorphism. -/
theorem encircle_comp_comm (θ : 𝟭 C ≅ 𝟭 C) {W W' : C} (f : W ⟶ W') (g : W' ⟶ W) (X : C) :
    encircle θ (f ≫ g) X = encircle θ (g ≫ f) X := by
  rw [encircle, encircle, whiskerLeft_comp, Category.assoc, rightPartialTrace_cyclic]
  congr 1
  simp

/-- A loop coloured by the unit object is no loop, for a twist. -/
theorem encircle_id_tensorUnit {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X : C) :
    encircle θ (𝟙 (𝟙_ C)) X = 𝟙 X := by
  rw [encircle, rightPartialTrace_tensorUnit hθ]
  simp

/-- A loop coloured by a tensor product is two loops, each with its coupon, for a twist. -/
theorem encircle_tensorHom {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {Z W : C} (f : Z ⟶ Z) (g : W ⟶ W)
    (X : C) : encircle θ (f ⊗ₘ g) X = encircle θ f X ≫ encircle θ g X := by
  have h1 : rightPartialTrace θ W ((α_ X Z W).hom ≫
      (X ◁ (f ⊗ₘ g) ≫ (β_ X (Z ⊗ W)).hom ≫ (β_ (Z ⊗ W) X).hom) ≫ (α_ X Z W).inv) =
        (X ◁ f ≫ (β_ X Z).hom) ≫ Z ◁ encircle θ g X ≫ (β_ Z X).hom := by
    let _ := twistedPairing θ W
    have h2 : Z ◁ encircle θ g X = rightPartialTrace θ W ((α_ Z X W).hom ≫
        Z ◁ (X ◁ g ≫ (β_ X W).hom ≫ (β_ W X).hom) ≫ (α_ Z X W).inv) :=
      (Pivotal.rightPartialTrace_whiskerLeft W Wᘁ Z _).symm
    rw [h2, ← rightPartialTrace_natural]
    congr 1
    simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
      Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← associator_naturality_middle_assoc, associator_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  rw [encircle, rightPartialTrace_tensorObj hθ, h1]
  have h3 : (X ◁ f ≫ (β_ X Z).hom) ≫ Z ◁ encircle θ g X ≫ (β_ Z X).hom =
      𝟙 X ▷ Z ≫ (X ◁ f ≫ (β_ X Z).hom ≫ (β_ Z X).hom) ≫ encircle θ g X ▷ Z := by
    simp
  rw [h3, rightPartialTrace_natural, Category.id_comp, ← encircle]

end General

/-- In a pointed category, with braiding scalars `b` and automorphism scalars `t`, a loop of degree
`w` with the coupon of scalar `a` around a strand of degree `x` is `a b(x, w) b(w, x)` times the
scalar `t(w) b(w, -w)` of a free loop. -/
theorem scalar_encircle {G R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
    (t : G → Rˣ) {w : Pointed b} (f : w ⟶ w) (x : Pointed b) :
    scalar (encircle (autOfUnits t) f x) =
      scalar f * (b.toFun x.deg w.deg * b.toFun w.deg x.deg) *
        (t w.deg * b.toFun w.deg (-w.deg)) := by
  rw [encircle, scalar_rightPartialTrace]
  simp
  ring

/-- Values for the bicharacter `2 ^ (x y)` on `ℤ/4` modulo `5`: a loop of degree `1` around strands
of degrees `0`, `1`, `2`, `3` is `4`, `1`, `4`, `1`, a loop of degree `2` around a strand of degree
`1` is `1`, and the coupon `2` doubles the value. -/
theorem scalar_encircle_signTwist :
    scalar (encircle signTwist (𝟙 (ob 1)) (ob 0)) = 4 ∧
      scalar (encircle signTwist (𝟙 (ob 1)) (ob 1)) = 1 ∧
      scalar (encircle signTwist (𝟙 (ob 1)) (ob 2)) = 4 ∧
      scalar (encircle signTwist (𝟙 (ob 1)) (ob 3)) = 1 ∧
      scalar (encircle signTwist (𝟙 (ob 2)) (ob 1)) = 1 ∧
      scalar (encircle signTwist ((2 : ZMod 5) • 𝟙 (ob 1)) (ob 0)) = 3 := by
  decide

section Unrolled

open QuantumGroup.UnrolledSl2

/-- The value in the source of the open Hopf link with vertical strand `V_α` and closed component
`V_β`, for the weight modules of the unrolled quantum group of `sl₂` at `q = exp (π i / r)` and `α`
not an integer: `(-1) ^ (r - 1) r q ^ (α β) / d(α)`. -/
theorem modifiedDim_smul_encircle_typicalModule {r : ℕ} [NeZero r] {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (β : ℂ) :
    CGP.modifiedDim r α •
        encircle (WeightModuleB.twist r) (𝟙 (typicalModule r β)) (typicalModule r α) =
      ((-1) ^ (r - 1) * r * CGP.qPow r (α * β)) • 𝟙 (typicalModule r α) := by
  rw [encircle_id, RelativeModular.encircle,
    WeightModuleB.rightPartialTrace_monodromy_typicalModule _ CGP.ribbonSum_twist, smul_smul,
    CGP.modifiedDim_mul_sum_qPow hα]

end Unrolled

end Published2.RibbonCategory.EncircleSanity
