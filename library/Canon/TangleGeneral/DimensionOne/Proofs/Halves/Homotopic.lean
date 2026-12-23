import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# Readings of homotopic attaching maps

A homotopy of maps of diagrams gives one of their restrictions between mapping spaces.  So what
reads one attaching map up to homotopy reads every homotopic one, for instance the attaching map
of the paths of births once it reads that of the zigzags.

## Main results

* `TangleGeneral.DimensionOne.isHomotopic_precomp_of_homotopy`: what is homotopic to restriction
  along one end of a homotopy is homotopic to restriction along the other.
-/

open CategoryTheory MonoidalCategory Simplicial
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {R W : J ⥤ SSet.{0}}

/-- **What reads one end of a homotopy of attaching maps reads the other.** -/
theorem isHomotopic_precomp_of_homotopy {Z : J ⥤ SSet.{0}} {f g : R ⟶ W}
    {u : mapSpace W Z ⟶ mapSpace R Z} (hu : Canon.IsHomotopic u (mapSpace.precomp f Z))
    (H : R ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ W) (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = f.app j)
    (h₁ : ∀ j, SSet.ι₁ ≫ H.app j = g.app j) :
    Canon.IsHomotopic u (mapSpace.precomp g Z) :=
  hu.trans (.of_homotopy _ (Canon.mapSpace.ι₀_precompHomotopy h₀ Z)
    (Canon.mapSpace.ι₁_precompHomotopy h₁ Z))

end TangleGeneral.DimensionOne
