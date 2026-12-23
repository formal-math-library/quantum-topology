import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Invertible arrows and maps of simplicial spaces

A map of simplicial spaces takes invertible arrows to invertible arrows, so the space of invertible
arrows is a functor. The identity arrows are a natural map to it from the space of objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2

/-- The space `X_hoequiv` of invertible arrows of a simplicial space `X`, as a functor of `X`: a map
`X ⟶ Y` takes an invertible arrow of `X` to its image in `Y₁`.

See more: rezk-model-homotopy-theory p.14 -/
noncomputable def invSpaceFunctor : SimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj X := invSpace X
  map {X Y} f := SSet.Subcomplex.lift ((invSpace X).ι ≫ f.app (op ⦋1⦌)) (by
    rintro n _ ⟨e, rfl⟩ i
    have h := (e.2 i).map f
    rwa [NatTrans.naturality_apply] at h)
  map_id X := rfl
  map_comp f g := rfl

/-- The natural map `s₀ : X₀ ⟶ X_hoequiv` from the space of objects of a simplicial space `X` to its
space of invertible arrows, which takes an object to its identity arrow. A Segal space `X` is
complete when this map is a weak equivalence.

See more: rezk-model-homotopy-theory p.14 -/
noncomputable def identityArrows :
    (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) ⟶ invSpaceFunctor where
  app X := toInvSpace X
  naturality _ _ f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app (f.naturality (SimplexCategory.σ 0).op) n) x).symm)

end Published2
