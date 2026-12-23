/-
Surgery of a surface in a three-manifold along a disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Surgery of a surface along a disc

Let `S` be a surface in a three-manifold `M` and `D` a disc in `M` that meets `S` in its rim.  A
thickened disc is a product neighbourhood `D × [-1, 1]` of `D` that meets `S` in `∂D × [-1, 1]`.
Surgery along `D`, which is called compression when `D` is a compressing disc, replaces this
annulus by the two discs `D × {-1}` and `D × {1}`.  So it cuts `S` along the curve `∂D` and closes
the two ends by discs.

The neighbourhood is recorded by a chart `Φ` of `M` with values in `ℂ × ℝ`, in which `D` is the
closed unit disc at height `0`.

## Main definitions

* `Published2.Compression.IsThickenedDisc S Φ`: the chart `Φ` thickens a disc with rim in `S`.
* `Published2.Compression.surgery S Φ`: the surface that surgery along this disc gives.
-/

open Metric Set

namespace Published2.Compression

variable {M : Type*} [TopologicalSpace M]

/-- The chart `Φ` of the three-manifold `M` shows a **thickened disc** for the surface `S`: its
image contains the solid cylinder `D × [-1, 1]` over the closed unit disc `D`, and the surface is
the set of points of the chart that lie over the unit circle.  So the disc `D × {0}` meets `S` in
its rim, and its thickening meets `S` in the annulus `∂D × [-1, 1]`.

See more: purcell-hyperbolic-knot-theory p.162
Convention: the thickened disc comes with a chart of `M` a little larger than it, which places it in the interior of `M` and is what a tubular neighbourhood of the disc gives; all is topological, and neither `S` nor `M` is restricted otherwise. -/
structure IsThickenedDisc (S : Set M) (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) : Prop where
  /-- The image of the chart contains the solid cylinder. -/
  cylinder_subset : closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ Φ.target
  /-- In the chart the surface is the set of points over the unit circle. -/
  mem_iff : ∀ x ∈ Φ.source, x ∈ S ↔ ‖(Φ x).1‖ = 1

/-- The surface that results from **surgery** of the surface `S` along the disc thickened by the
chart `Φ`: the open annulus `∂D × (-1, 1)` is removed from `S`, and the two parallel discs
`D × {-1}` and `D × {1}` are attached.

See more: purcell-hyperbolic-knot-theory p.162
Convention: the corners along the rims of the two discs are not smoothed, so the result is a topological surface; for a chart that shows no thickened disc for `S` the same expression serves as a default value. -/
def surgery (S : Set M) (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) : Set M :=
  S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∪
    Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ {-1, 1})

end Published2.Compression
