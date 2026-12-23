import Canon.Sutured.Basic

/-!
# Decorated sutured manifolds

Decomposing a sutured manifold along a surface some of whose boundary curves bound discs in the
boundary produces sutures that have to be told apart from the others.  A decorated sutured manifold
remembers them.

## Main definition

* `Published2.SuturedManifold.DecoratedSuturedManifold o`: a decorated sutured manifold.
-/

open scoped Manifold ContDiff

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- A **decorated sutured manifold**: a sutured manifold some of whose sutures are distinguished.
These are called the `u`-sutures.

See more: lackenby-certification-knottedness p.9
Convention: any set of sutures may be distinguished, also none or all; sutured manifolds are taken in Gabai's sense, with annuli whose core curves are the sutures. -/
structure DecoratedSuturedManifold (o : Manifold.Orientation (𝓡∂ 3) M) extends
    Sutured.SuturedManifold o where
  /-- The `u`-sutures, given by the numbers of their annuli. -/
  uSutures : Set (Fin numAnnuli)

end Published2.SuturedManifold
