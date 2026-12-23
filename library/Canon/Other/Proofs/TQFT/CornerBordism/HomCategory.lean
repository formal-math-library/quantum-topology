import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalAssoc
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of bordisms between two closed manifolds

Bordisms with corners up to diffeomorphism relative to the boundary are the morphisms of a
category of bordisms from `X` to `Y`, composed by gluing top to bottom.

## Main definitions

* `Canon.Bordism.category`, with `Canon.CornerBordism.homMk`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The bordisms from `X` to `Y` as a category: a morphism is a class of bordisms with corners up
to diffeomorphisms relative to the boundary, the composite is got by gluing top to bottom and the
identity is the cylinder over the bordism.

-/
instance Bordism.category : Category.{1} (Bordism X Y) where
  Hom W W' := Quotient (CornerBordism.setoid W W')
  id W := ⟦CornerBordism.refl W⟧
  comp f g := Quotient.map₂ CornerBordism.vcomp
    (fun _ _ h _ _ h' ↦ CornerBordism.vcomp_congr h h') f g
  id_comp f := Quotient.inductionOn f fun M ↦ Quotient.sound (CornerBordism.refl_vcomp M)
  comp_id f := Quotient.inductionOn f fun M ↦ Quotient.sound (CornerBordism.vcomp_refl M)
  assoc f g h := Quotient.inductionOn₃ f g h fun M N P ↦
    Quotient.sound (CornerBordism.vcomp_assoc M N P)

namespace CornerBordism

variable {W W' W'' : Bordism X Y}

/-- The morphism that a bordism with corners represents: its class.
-/
def homMk (M : CornerBordism W W') : W ⟶ W' :=
  Quotient.mk _ M

theorem homMk_surjective : Function.Surjective (homMk (W := W) (W' := W')) :=
  Quotient.mk_surjective

theorem homMk_vcomp (M : CornerBordism W W') (N : CornerBordism W' W'') :
    homMk (M.vcomp N) = homMk M ≫ homMk N :=
  rfl

theorem homMk_refl (W : Bordism X Y) : homMk (refl W) = 𝟙 W :=
  rfl

end CornerBordism

end Canon
