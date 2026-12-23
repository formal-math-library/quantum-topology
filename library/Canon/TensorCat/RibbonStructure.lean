import Canon.TensorCat.Ribbon

/-!
# Ribbon categories and their twists

A ribbon category is a braided monoidal category with duals together with a ribbon structure:
a twist `θ`, that is, a natural automorphism of the identity functor with
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, which is compatible with duals,
`(θ_X)^* = θ_{X^*}`.  The category with its braiding and duals is given by Mathlib's classes;
the ribbon structure is the structure `TensorCat.RibbonStructure C` defined here, whose
conditions are those of `TensorCat.IsRibbon`.

## Main definitions

* `TensorCat.RibbonStructure C`: a ribbon structure on the braided monoidal category `C` with
  duals; the pair of `C` and such a structure is a ribbon category.
* `TensorCat.RibbonStructure.twistAut r X`: the twist `θ_X` of the object `X` of the ribbon
  category given by `r`, as an automorphism of `X`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A ribbon structure on a braided monoidal category `C` with duals: a natural automorphism
`twist` of the identity functor, with components `θ_X : X ⟶ X`, which is a twist (a balancing
transformation), `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for the braiding `c`, and
commutes with duals, `(θ_X)^* = θ_{X^*}`.  A ribbon category is a braided monoidal category
with duals together with a ribbon structure on it.

Convention: the dual `X^*` of the source is Mathlib's right dual `Xᘁ`, with evaluation `Xᘁ ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Xᘁ`; only these duals are asked of `C`, the duals on the other side being supplied by the braiding.

See more: egno-tensor-categories p.233
See more: bdsv-modular-categories-bordism p.18
See more: egno-tensor-categories p.233 -/
structure RibbonStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] where
  /-- The twist: a natural automorphism of the identity functor. -/
  twist : 𝟭 C ≅ 𝟭 C
  /-- The twist is a balancing transformation that commutes with duals. -/
  isRibbon : IsRibbon twist

/-- The twist of a ribbon category, given by the ribbon structure `r` on `C`: the family of
the automorphisms `θ_X` of the objects `X` of `C`, the components of the natural automorphism
`r.twist` of the identity functor.

See more: muger-structure-modular-categories p.4
See more: egno-tensor-categories p.233
See more: muger-structure-modular-categories p.4 -/
def RibbonStructure.twistAut {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (r : RibbonStructure C) (X : C) : Aut X :=
  r.twist.app X

end TensorCat
