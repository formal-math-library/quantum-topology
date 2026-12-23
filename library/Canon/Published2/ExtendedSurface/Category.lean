/-
The category of extended surfaces and weighted classes of bordisms.
-/
import Canon.Lemmas.Links2.ExtendedSurface.MappingCylinder

/-!
# The category of extended surfaces

The extended surfaces are the objects of a category in which a morphism is a class of
three-dimensional bordisms with an integer: Walker's form of the bordism category of dimension
three, on which the theories of Witten, Reshetikhin and Turaev are functors.

## Main definitions

* `Published2.ExtendedSurface.category`: the category.
* `Published2.ExtendedSurface.isoOfDiffeo f h`: the isomorphism of the category that is given by an
  isomorphism of extended surfaces.
* `Published2.ExtendedSurface.forget`: the functor to the bordism category that drops the
  Lagrangian subspaces and the weights.

## Implementation notes

The category is a definition and not an instance, since `BordismB.ExtendedSurface` is a type of
the library.  Use `attribute [local instance] Published2.ExtendedSurface.category`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory

noncomputable section

namespace Published2.ExtendedSurface

/-- The **category of extended surfaces**.  An object is a closed oriented surface with a
Lagrangian subspace of its first real cohomology, and a morphism from `S` to `T` is a class of
oriented bordisms from the surface of `S` to the surface of `T` with an integer, its weight.
Morphisms are composed by gluing; the weight of the composite is the sum of the two weights minus
the Maslov index of the three Lagrangian subspaces that meet in the middle surface.  The identity
is the class of the cylinder, with the weight zero.

See more: schommer-pries-invertible-tft p.61
See more: bcgp-non-semisimple-tqft p.13
Convention: no marked points, no ribbon graphs and no cohomology classes; the correction of the weights has the sign of the second source. -/
@[instance_reducible]
def category : Category ExtendedSurface where
  Hom := Hom
  id S := Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
  comp := Hom.comp
  id_comp {S T} f := by
    rw [← of_mappingCylinder_refl, of_mappingCylinder_comp _ (isIsomorphism_refl S),
      BordismB.Hom.ofDiffeo_refl, BordismB.Hom.id_comp]
  comp_id {S T} f := by
    rw [← of_mappingCylinder_refl, comp_of_mappingCylinder _ _ (isIsomorphism_refl T),
      BordismB.Hom.ofDiffeo_refl, BordismB.Hom.comp_id]
  assoc f g h := by
    refine Hom.ext (BordismB.Hom.comp_assoc _ _ _) ?_
    have := gluingDefect_comp f g h
    simp only [Hom.comp] at this ⊢
    linarith

attribute [local instance] category

/-- The **isomorphism of the category of extended surfaces** that is given by a diffeomorphism `f`
from the surface of `S` onto the surface of `T` which preserves the orientations and the Lagrangian
subspaces: the class of the mapping cylinder of `f`, with the weight zero.

See more: bcgp-non-semisimple-tqft p.13
See more: ffrs-tft-construction-rcft p.10 -/
def isoOfDiffeo {S T : ExtendedSurface} (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (h : IsIsomorphism S T f.toHomeomorph) : S ≅ T where
  hom := Hom.of (ExtendedBordismB.mappingCylinder f h.preserves_coe)
  inv := Hom.of (ExtendedBordismB.mappingCylinder f.symm h.symm.preserves_coe)
  hom_inv_id := by
    refine (of_mappingCylinder_comp_of_mappingCylinder f h f.symm h.symm).trans ?_
    refine Eq.trans ?_ (of_mappingCylinder_refl S)
    congr 2
    exact Diffeomorph.ext f.symm_apply_apply
  inv_hom_id := by
    refine (of_mappingCylinder_comp_of_mappingCylinder f.symm h.symm f h).trans ?_
    refine Eq.trans ?_ (of_mappingCylinder_refl T)
    congr 2
    exact Diffeomorph.ext f.apply_symm_apply

/-- The **forgetful functor** from the category of extended surfaces to the oriented bordism
category, which drops the Lagrangian subspaces and the weights.

See more: schommer-pries-invertible-tft p.60 -/
def forget : ExtendedSurface ⥤ ClosedOrientedManifold 2 where
  obj S := S.surface
  map f := f.bordism

end Published2.ExtendedSurface

end
