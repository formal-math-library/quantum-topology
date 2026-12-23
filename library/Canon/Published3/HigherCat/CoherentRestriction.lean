/-
Restriction of homotopy coherent natural transformations along a functor.
-/
import Canon.HigherCat.CoherentNat

/-!
# Restriction of homotopy coherent natural transformations

A homotopy coherent natural transformation between diagrams `F G : D ⥤ SSet` assigns a map to every
chain of composable arrows of `D`.  A functor `P : C ⥤ D` sends chains of arrows of `C` to chains of
arrows of `D`, so it restricts the transformation to one between the diagrams `P ⋙ F` and `P ⋙ G`.

## Main definitions

* `Published3.restrictCoherentFamily P φ`: the restriction of a family of maps.
* `Published3.restrictCoherentNat P F G`: the map of simplicial sets of transformations.
-/

universe u

open CategoryTheory HigherCat

namespace Published3

variable {C D : Type} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- The restriction of a homotopy coherent natural transformation along a functor `P : C ⥤ D`, for
a family `φ` of maps with any parameters: at a chain of arrows of `C` it is the map that `φ` has at
the image of the chain under `P`.

See more: dugger-hocolim-primer p.27
Convention: for families of maps from any diagram `F`; the source takes the point in its place. -/
def restrictCoherentFamily {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (φ : CoherentFamily F G K) :
    CoherentFamily (P ⋙ F) (P ⋙ G) K :=
  fun n σ => φ n ((P.mapComposableArrows n).obj σ)

theorem restrictCoherentFamily_isCoherent {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (restrictCoherentFamily P φ).IsCoherent :=
  fun k n θ σ => h k n θ ((P.mapComposableArrows n).obj σ)

/-- The restriction along a functor `P : C ⥤ D` as a map of simplicial sets, from the homotopy
coherent natural transformations between the diagrams `F` and `G` on `D` to those between the
diagrams `P ⋙ F` and `P ⋙ G` on `C`.  When `F` is constant at the point, these are the homotopy
limits of `G` and of `P ⋙ G`.

See more: dugger-hocolim-primer p.27
Convention: for transformations from any diagram `F`; the source takes the point in its place. -/
def restrictCoherentNat (F G : D ⥤ SSet.{u}) :
    coherentNat F G ⟶ coherentNat (P ⋙ F) (P ⋙ G) where
  app _ := ↾fun φ => ⟨restrictCoherentFamily P φ.1, restrictCoherentFamily_isCoherent P φ.2⟩

end Published3
