/-
Morphisms of the bordism category which are induced by diffeomorphisms.
-/
import Canon.Bordism.Category
import Canon.Published2.Bordism.Cylinder

/-!
# Cobordisms induced by diffeomorphisms

Orientation-preserving diffeomorphisms of closed manifolds induce morphisms of the bordism
category, by their mapping cylinders.  These are the morphisms that do nothing but identify two
manifolds: the identities, the symmetry, and all that comes from mapping classes.

## Main definition

* `Published2.Bordism.IsCylinderOfDiffeo F`: the morphism `F` is induced by a diffeomorphism.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory

namespace Published2.Bordism

/-- The morphism `F` from `M` to `N` of the oriented bordism category is **induced by a
diffeomorphism**: it is the class of the mapping cylinder of an orientation-preserving
diffeomorphism from `M` onto `N`.

See more: kock-frobenius-algebras-2d-tqft-notes p.11 -/
def IsCylinderOfDiffeo {m : ℕ} {M N : ClosedOrientedManifold m} (F : M ⟶ N) : Prop :=
  ∃ (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f),
    BordismB.Hom.mk (mappingCylinder f hf) = F

end Published2.Bordism
