/-
The symmetric monoidal structure of the category of extended surfaces.
-/
import Canon.Lemmas.Links2.ExtendedSurface.Monoidal
import Canon.Published2.ExtendedSurface.Category

/-!
# The symmetric monoidal structure of the category of extended surfaces

The tensor product of extended surfaces is the disjoint union, with the direct sum of the
Lagrangian subspaces.  The weights of morphisms add up, with no correction.

## Main definitions

* `Published2.ExtendedSurface.monoidalCategory`: the monoidal structure.
* `Published2.ExtendedSurface.symmetricCategory`: its symmetry, the exchange of the two sides of a
  disjoint union.
* `Published2.ExtendedSurface.weightEnd`: the integers as endomorphisms of the empty extended
  surface.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.ExtendedSurface

attribute [local instance] category

/-- The **monoidal structure of the category of extended surfaces**: the tensor product of two
extended surfaces is their disjoint union, with the direct sum of the Lagrangian subspaces; the
tensor product of two morphisms is their disjoint union, with the sum of the weights; the unit is
the empty extended surface.  The associativity and unit isomorphisms are given by the canonical
diffeomorphisms of disjoint unions.

See more: bcgp-non-semisimple-tqft p.13
See more: bcgp-non-semisimple-tqft p.14
Convention: not strict; the associativity and unit isomorphisms are the mapping cylinders of the canonical diffeomorphisms. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory ExtendedSurface where
  tensorObj S T := S.sum T
  whiskerLeft S _ _ f := Hom.tensor (𝟙 S) f
  whiskerRight f S := Hom.tensor f (𝟙 S)
  tensorHom f g := Hom.tensor f g
  tensorUnit := ExtendedSurface.empty
  associator S T U := isoOfDiffeo (sumAssoc S.surface T.surface U.surface)
    (isIsomorphism_sumAssoc S T U)
  leftUnitor S := isoOfDiffeo (emptySum S.surface) (isIsomorphism_emptySum S)
  rightUnitor S := isoOfDiffeo (sumEmpty S.surface) (isIsomorphism_sumEmpty S)
  tensorHom_def f g :=
    ((tensor_comp_tensor f (idHom _) (idHom _) g).trans
      (congrArg₂ Hom.tensor (Category.comp_id f) (Category.id_comp g))).symm
  id_tensorHom_id := idHom_tensor_idHom
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := idHom_tensor_idHom
  id_whiskerRight := idHom_tensor_idHom
  associator_naturality := tensor_comp_assocHom
  leftUnitor_naturality := tensor_comp_emptySumHom
  rightUnitor_naturality := tensor_comp_sumEmptyHom
  pentagon := pentagon
  triangle := triangle

attribute [local instance] monoidalCategory

/-- The **symmetry of the category of extended surfaces**: the isomorphism `S ⊔ T ≅ T ⊔ S` given
by the diffeomorphism that exchanges the two sides of the disjoint union.

See more: bcgp-non-semisimple-tqft p.14 -/
@[instance_reducible]
def symmetricCategory : SymmetricCategory ExtendedSurface where
  braiding S T := isoOfDiffeo (sumComm S.surface T.surface) (isIsomorphism_sumComm S T)
  braiding_naturality_right S _ _ f := tensor_comp_commHom (idHom S) f
  braiding_naturality_left f S := tensor_comp_commHom f (idHom S)
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse
  symmetry := commHom_comp_commHom

/-- The **integers as endomorphisms of the unit**: the integer `n` is the class of the cylinder over
the empty surface, the empty bordism, with the weight `n`.  Through the disjoint union the integers
act on all morphisms of extended surfaces, and change only the weights.

See more: schommer-pries-invertible-tft p.61 -/
def weightEnd : Multiplicative ℤ →* End (𝟙_ ExtendedSurface) where
  toFun n := (⟨BordismB.Hom.id _, n.toAdd⟩ : Hom ExtendedSurface.empty ExtendedSurface.empty)
  map_one' := rfl
  map_mul' a b := weighted_mul a.toAdd b.toAdd

end Published2.ExtendedSurface

end
