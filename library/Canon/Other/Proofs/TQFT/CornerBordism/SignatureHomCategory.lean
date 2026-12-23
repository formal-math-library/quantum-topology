import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCongr
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of surfaces with componentwise signature structure between two one-manifolds

Three-manifolds with componentwise signature structure, up to diffeomorphism relative to the
boundary, are the morphisms of a category of surfaces from `X` to `Y`, composed by gluing top to
bottom with Wall's correction.

## Main definitions

* `Canon.SignatureBordism.category`, with `Canon.SignatureCornerBordism.homMk`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {X Y : ClosedOrientedManifold 1}

/-- The surfaces with componentwise signature structure from `X` to `Y` as a category: a morphism
is a class of three-manifolds with an integer on each component, up to diffeomorphisms relative to
the boundary that preserve the integers; the composite is glued top to bottom, and the identity is
the cylinder with all integers zero. These are the hom categories of `Bord^csig`, in which every
component is bounded separately. -/
instance SignatureBordism.category : Category.{1} (SignatureBordism X Y) where
  Hom A B := Quotient (SignatureCornerBordism.setoid A B)
  id A := ⟦SignatureCornerBordism.idCylinder A⟧
  comp f g := Quotient.map₂ SignatureCornerBordism.vcomp
    (fun _ _ h _ _ h' ↦ SignatureCornerBordism.vcomp_congr h h') f g
  id_comp f := Quotient.inductionOn f fun M ↦
    Quotient.sound (SignatureCornerBordism.idCylinder_vcomp M).symm
  comp_id f := Quotient.inductionOn f fun M ↦
    Quotient.sound (SignatureCornerBordism.vcomp_idCylinder M).symm
  assoc f g h := Quotient.inductionOn₃ f g h fun M N P ↦
    Quotient.sound (SignatureCornerBordism.vcomp_assoc M N P)

namespace SignatureCornerBordism

variable {A B C : SignatureBordism X Y}

/-- The morphism that a three-manifold with componentwise signature structure represents: its
class. -/
def homMk (M : SignatureCornerBordism A B) : A ⟶ B :=
  Quotient.mk _ M

theorem homMk_surjective : Function.Surjective (homMk (A := A) (B := B)) :=
  Quotient.mk_surjective

theorem homMk_eq_iff {M M' : SignatureCornerBordism A B} :
    homMk M = homMk M' ↔ IsEquivalent M M' :=
  Quotient.eq

theorem homMk_vcomp (M : SignatureCornerBordism A B) (N : SignatureCornerBordism B C) :
    homMk (M.vcomp N) = homMk M ≫ homMk N :=
  rfl

theorem homMk_idCylinder (A : SignatureBordism X Y) : homMk (idCylinder A) = 𝟙 A :=
  rfl

end SignatureCornerBordism

end Canon

end
