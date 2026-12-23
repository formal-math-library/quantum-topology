/-
The opposite of the category of finitely generated modules over the dual numbers, as a linear
monoidal category in which the tensor product is left exact and not right exact.
-/
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The opposite of the modules over the dual numbers

The tests of the dual tensor category need an additive, linear module functor that is not right
exact. In the category of finitely generated modules over the dual numbers `k[ε]`, tensoring with
the module `(ε)` is right exact and not left exact, so in the opposite category, with the same
tensor product, it is left exact and not right exact.

* `TensorCat.DualTensorCatSanity.DualNumberOp k`: the opposite category, with its structure of a
  `k`-linear monoidal category whose tensor product is bilinear on morphisms.
* `TensorCat.DualTensorCatSanity.DualNumberOp.eps k`: the module `(ε)` as an object of it.
* `preservesFiniteLimits_tensorRight_eps`, `not_preservesFiniteColimits_tensorRight_eps`:
  tensoring with it preserves finite limits and does not preserve finite colimits.
-/

namespace TensorCat.DualTensorCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

variable (k : Type u) [Field k]

/-- The opposite of the category of finitely generated modules over the dual numbers `k[ε]`. -/
def DualNumberOp : Type (u + 1) :=
  (FGModuleCat.{u} (DualNumber k))ᵒᵖ

namespace DualNumberOp

/-- The morphisms are those of the category of modules, reversed. -/
instance category : Category.{u} (DualNumberOp k) :=
  inferInstanceAs (Category (FGModuleCat.{u} (DualNumber k))ᵒᵖ)

/-- The sum of two morphisms is their sum as morphisms of modules. -/
instance preadditive : Preadditive (DualNumberOp k) :=
  inferInstanceAs (Preadditive (FGModuleCat.{u} (DualNumber k))ᵒᵖ)

/-- The tensor product, the unit object and the constraints are those of the modules, the
constraints with source and target exchanged. -/
instance monoidalCategory : MonoidalCategory (DualNumberOp k) :=
  inferInstanceAs (MonoidalCategory (FGModuleCat.{u} (DualNumber k))ᵒᵖ)

/-- The multiple of a morphism by a scalar of `k` is its multiple as a morphism of modules. -/
instance linear : Linear k (DualNumberOp k) where
  homModule X Y := Equiv.module k (opEquiv X Y)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul (R := k) _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp (R := k) _ _ _ r g.unop f.unop)

instance monoidalPreadditive : MonoidalPreadditive (DualNumberOp k) where
  whiskerLeft_zero := Quiver.Hom.unop_inj MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Quiver.Hom.unop_inj MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := Quiver.Hom.unop_inj (MonoidalPreadditive.whiskerLeft_add f.unop g.unop)
  add_whiskerRight f g := Quiver.Hom.unop_inj (MonoidalPreadditive.add_whiskerRight f.unop g.unop)

instance monoidalLinear : MonoidalLinear k (DualNumberOp k) :=
  have := fgModuleCat_monoidalLinear_of_commRing k (DualNumber k)
  { whiskerLeft_smul := fun X _ _ r f =>
      Quiver.Hom.unop_inj (MonoidalLinear.whiskerLeft_smul (unop X) r f.unop)
    smul_whiskerRight := fun r _ _ f X =>
      Quiver.Hom.unop_inj (MonoidalLinear.smul_whiskerRight r f.unop (unop X)) }

/-- The module `(ε)` over the dual numbers, as an object of the opposite category. -/
noncomputable def eps : DualNumberOp k :=
  op (epsObj k)

/-- Tensoring with `(ε)` in the opposite category preserves finite limits, because tensoring
with `(ε)` is right exact on modules. -/
theorem preservesFiniteLimits_tensorRight_eps : PreservesFiniteLimits (tensorRight (eps k)) := by
  have := isNoetherianRing_dualNumber k
  have h : PreservesFiniteColimits (tensorRight (epsObj k)) :=
    preservesFiniteColimits_tensorRight_fgModuleCat _
  exact preservesFiniteLimits_op (tensorRight (epsObj k))

/-- Tensoring with `(ε)` in the opposite category does not preserve finite colimits: it does not
preserve the epimorphism opposite to the inclusion `(ε) ⟶ k[ε]`. -/
theorem not_preservesFiniteColimits_tensorRight_eps :
    ¬ PreservesFiniteColimits (tensorRight (eps k)) := by
  intro h
  have := mono_epsIncl k
  have h1 : Epi ((tensorRight (eps k)).map (X := (op (𝟙_ (FGModuleCat.{u} (DualNumber k))) :
      DualNumberOp k)) (Y := eps k) (epsIncl k).op) := by
    have : Epi (C := DualNumberOp k) (X := op (𝟙_ (FGModuleCat.{u} (DualNumber k))))
        (Y := eps k) (epsIncl k).op := op_epi_of_mono (epsIncl k)
    exact Functor.map_epi _ _
  exact not_mono_epsIncl_whiskerRight k (@unop_mono_of_epi _ _ _ _ (epsIncl k ▷ epsObj k).op h1)

end DualNumberOp

end TensorCat.DualTensorCatSanity
