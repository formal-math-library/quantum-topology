import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Isotopies of embeddings

An isotopy of embeddings of a manifold `M` in a manifold `N` is a smooth family of smooth
embeddings `M → N`, with a time that runs from `0` to `1`. For open subsets of a manifold, which
are manifolds, it is a family of embeddings of one open subset in another.

## Main definitions

* `Published.Geometry.IsEmbeddingIsotopy`: isotopies of embeddings.
* `Published.Geometry.IsOrientedEmbeddingIsotopy`: isotopies of embeddings that preserve given
  orientations.
-/

open Manifold
open scoped ContDiff

namespace Published.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The map `σ : M × [0, 1] → N` is an isotopy of embeddings of the manifold `M` in the manifold
`N`: it is smooth, and at every time `t` the map `x ↦ σ (x, t)` is a smooth embedding. It joins the
embedding at the time `0` to the embedding at the time `1`.

See more: cooke-excision-skein-categories p.9
See more: cooke-excision-skein-categories p.9 -/
structure IsEmbeddingIsotopy (σ : M × unitInterval → N) : Prop where
  /-- The map is smooth in the point and the time together. -/
  contMDiff : ContMDiff (I.prod (𝓡∂ 1)) J ∞ σ
  /-- At every time it is a smooth embedding. -/
  isSmoothEmbedding (t : unitInterval) : IsSmoothEmbedding I J ∞ fun x => σ (x, t)

variable {I J}

/-- The map `σ : M × [0, 1] → N` is an isotopy of oriented embeddings of the oriented manifold `M`
in the oriented manifold `N` of the same dimension: an isotopy of embeddings that preserve the
orientation.

See more: cooke-excision-skein-categories p.22
Convention: the family is smooth in the time too, where the source has paths in the space of smooth embeddings. -/
structure IsOrientedEmbeddingIsotopy [IsManifold I 1 M] [IsManifold J 1 N] (o : Orientation I M)
    (o' : Orientation J N) (σ : M × unitInterval → N) : Prop extends
    IsEmbeddingIsotopy I J σ where
  /-- At every time the embedding preserves the orientation. -/
  preserves (t : unitInterval) : o.Preserves o' fun x => σ (x, t)

end Published.Geometry
