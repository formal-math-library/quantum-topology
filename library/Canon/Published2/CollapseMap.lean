/-
The collapse map of a framed submanifold, and the map to the circle that is dual to a bicollared
hypersurface.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Collapse maps

A product neighbourhood `V × ℝⁿ` of a submanifold `V` of `M` gives a map from `M` to the sphere
`ℝⁿ ∪ {∞}`: it projects the neighbourhood to `ℝⁿ` and sends the rest of `M` to `∞`.  This is the
Pontryagin–Thom construction.  For a hypersurface with a bicollar the target is a circle, and the
map is the dual of the hypersurface: along a loop in `M` it turns as often as the loop crosses the
hypersurface, counted with signs.

## Main definitions

* `Published2.CollapseMap.framed φ`: the collapse map `M → ℝⁿ ∪ {∞}` of the product neighbourhood
  `φ : V × ℝⁿ → M`.
* `Published2.CollapseMap.dual B`: the map from `M` to the circle that is dual to a hypersurface
  with the bicollar `B`.
-/

open Set Real

noncomputable section

namespace Published2.CollapseMap

/-- The *collapse map* of a framed submanifold.  The framing is an embedding `φ` of `V × E` in
`M`, where `E` is the space `ℝⁿ`; the submanifold is `φ (V × {0})`.  The collapse map sends the
point `φ (p, v)` to `v`, and every point outside the image of `φ` to the point `∞` of the one-point
compactification of `E`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.209.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §115.1, Definition p.2726; Freed, Bordism:
old and new; Miller, Lectures on Algebraic Topology
Convention: if `φ` is not injective, a point with several preimages goes to the second coordinate of one of them. -/
def framed {V E M : Type*} (φ : V × E → M) : M → OnePoint E :=
  Function.extend φ (fun p => (p.2 : OnePoint E)) fun _ => OnePoint.infty

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]

/-- The map from `M` to the circle that is *dual* to a hypersurface, for example to a two-sided
curve in a surface.  The hypersurface is the image of `f : F → M`, and `B` is a bicollar of it, an
open embedding of `F × ℝ` in `M` that is `f` on `F × {0}`.  Across the band `F × [-1, 1]` the map
winds once around the circle: it sends the point `B (x, t)` to `-exp (iπt)`.  Every point outside
the band goes to `1`.  The map is continuous if the band is a closed subset of `M`, for example if
`F` is compact and `M` is Hausdorff.

See more: standard textbooks -/
def dual {f : C(F, M)} (B : f.Bicollar) : M → Circle :=
  Function.extend B.toFun (fun p => -Circle.exp (π * max (-1) (min p.2 1))) 1

end Published2.CollapseMap
