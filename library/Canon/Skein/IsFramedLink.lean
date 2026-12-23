/-
The subsets of a manifold that are framed links.
-/
import Canon.Skein.FramedLink

/-!
# Framed links as subsets of a manifold

A framed link in a three-manifold `M` is a disjoint union of finitely many annuli embedded in
the interior of `M`; no orientation belongs to it.  The type `Skein.FramedLink I M` bundles such
a subset of `M` with the fact that it is one.  This file names the property itself, for subsets
of a Hausdorff smooth manifold `M` that are given in another way: by equations, as the image of
a map, as the neighbourhood of a curve in a surface.

## Main definition

* `Skein.IsFramedLink I K`: the subset `K` of the manifold `M` is a framed link in `M`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `K` of the Hausdorff smooth manifold `M` is a **framed link** in `M`: it is the
set of points of a framed link of `M` (`Skein.FramedLink`).  So `K` is the union of `n ≥ 0`
pairwise disjoint closed annuli, each a smoothly embedded copy of the product of a circle and a
closed interval, and all of them inside the interior of `M`.  Each annulus is given by an
injective immersion of the compact annulus; as `M` is Hausdorff, this is an embedding.  Neither
the annuli nor their core circles carry an orientation, and the annuli are not numbered.  For
`n = 0` the subset is empty: this is the empty framed link.

See more: przytycki-sikora p.3
See more: bullock-characters p.2
Convention: `M` is a Hausdorff smooth manifold, so the annuli, injective immersions of compact annuli, are embedded; a framed link is its unoriented image, not a parametrisation; smooth stands for piecewise-linear; any dimension, model and boundary are allowed, the source's case being an oriented 3-manifold. -/
def IsFramedLink [T2Space M] [IsManifold I ∞ M] (K : Set M) : Prop :=
  ∃ L : FramedLink I M, (L : Set M) = K

end Skein
