import Mathlib.Topology.Category.TopCat.Basic

/-!
# Maps of diagrams of topological spaces

For a category `I`, an `I`-shaped diagram of spaces is a functor `I ⥤ TopCat`. A map between two
such diagrams consists of one continuous map for each object of `I`, and these maps commute
strictly with the maps of the two diagrams. These are the natural transformations, and they are
the morphisms of the functor category `I ⥤ TopCat`.

## Main definitions

* `TopCat.DiagramMap X Y`: the maps of diagrams from `X` to `Y`.
-/

open CategoryTheory

universe w v u

namespace TopCat

variable {I : Type u} [Category.{v} I]

/-- A map of diagrams `X → Y` between two `I`-shaped diagrams of topological spaces, that is a
natural transformation: a continuous map `app i : X i → Y i` for each object `i` of `I`, such
that `Y α ∘ app i = app j ∘ X α` for each morphism `α : i ⟶ j` of `I`. The squares commute on
the nose, not merely up to homotopy.

See more: dugger-hocolim-primer p.35
See more: dugger-hocolim-primer p.36 -/
structure DiagramMap (X Y : I ⥤ TopCat.{w}) where
  /-- The component at the object `i`, a continuous map. -/
  app : ∀ i : I, C(X.obj i, Y.obj i)
  /-- The components commute with the maps of the two diagrams. -/
  naturality : ∀ ⦃i j : I⦄ (α : i ⟶ j),
    (Y.map α).hom.comp (app i) = (app j).comp (X.map α).hom

end TopCat
