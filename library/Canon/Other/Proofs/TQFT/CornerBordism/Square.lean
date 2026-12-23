import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderLeft
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderRight
import Canon.Other.Proofs.TQFT.CornerBordism.Bicategory

/-!
# Squares of bordisms from diffeomorphisms

A diffeomorphism of bordisms over diffeomorphisms of their ends gives a square of 1-morphisms of
the bordism bicategory whose vertical sides are cylinders of those diffeomorphisms. The structure
squares of disjoint union are of this kind.

## Main definitions

* `Canon.Bordism.Iso.sourceShiftIso α hα g`, `Canon.Bordism.Iso.squareIso Φ`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism.Iso

variable {d : ℕ} {X X' Y Y' : ClosedOrientedManifold d}

/-- A bordism after the cylinder of a diffeomorphism is isomorphic to the bordism with its
source reparametrised along the diffeomorphism, by a canonical 2-morphism. -/
def sourceShiftIso (α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hα : IsOrientationPreserving X.orientation Y.orientation α) (g : Bordism Y Y') :
    (Bordism.cylinder α hα).comp g ≅ g.precomp α hα :=
  (cylinderShift α hα g).toCategoryIso.symm ≪≫ Bordism.leftUnitorIso (g.precomp α hα)

/-- The square of a diffeomorphism `Φ` from `f` with its target moved along `β` to `g` with its
source moved along `α`: `f` then the cylinder of `β` is the cylinder of `α` then `g`.

-/
def squareIso {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hα : IsOrientationPreserving X.orientation Y.orientation α}
    {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
    {f : Bordism X X'} {g : Bordism Y Y'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) :
    f.comp (Bordism.cylinder β hβ) ≅ (Bordism.cylinder α hα).comp g :=
  ((compCylinder f β hβ).trans Φ).toCategoryIso ≪≫ (sourceShiftIso α hα g).symm

end Canon.Bordism.Iso
