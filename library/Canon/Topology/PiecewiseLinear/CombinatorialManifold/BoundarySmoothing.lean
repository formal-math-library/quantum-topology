/-
Smooth oriented manifolds that smooth the oriented boundary of a combinatorial manifold.
-/
import Canon.Manifold.Orientation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smoothings of an oriented boundary

A homeomorphism of the boundary of an oriented combinatorial manifold `W` with a smooth manifold
is a smoothing when it is piecewise smooth and has derivatives of full rank on the simplices; it
is oriented when it carries the orientation of the boundary, outward normal first, to the one
given on the manifold.

## Main definitions

* `Geometry.SimplicialComplex.Orientation.IsBoundarySmoothing`: oriented smoothings of `∂W`.
-/

noncomputable section

namespace Geometry.SimplicialComplex.Orientation

open Set Module
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {W : SimplicialComplex ℝ E} {n : ℕ}

/-- The homeomorphism `h` is an orientation-preserving piecewise smooth smoothing of the boundary
of `(W, oW)` by `(M, o)`: whenever `a, u` lists an `(n + 1)`-simplex with `u` in the boundary, near
each point of the simplex `u` the map read in a chart extends smoothly, and its derivative takes
the edge vectors `u (i + 1) - u 0` to a basis of the tangent space, positive exactly when `a, u` is
a positive listing.

Convention: `∂W` has the orientation of the outward normal first, in which `u` is positive when `a, u` is; this includes dimension zero, where it is a sign at each point. `M` has dimension `n`.

See more: standard textbooks -/
def IsBoundarySmoothing (oW : W.Orientation (n + 1)) (h : (W.boundary (n + 1)).space ≃ₜ M)
    (o : Manifold.Orientation I M) : Prop :=
  ∃ hn : finrank ℝ G = n, ∀ (a : E) (u : Fin (n + 1) → E),
    (W.boundary (n + 1)).IsOrderedFace u → W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) →
      ∀ x : (W.boundary (n + 1)).space, (x : E) ∈ convexHull ℝ (range u) →
        ∃ g : E → G, ∃ U ∈ 𝓝 (x : E), ContDiffOn ℝ ∞ g U ∧
          (∀ y : (W.boundary (n + 1)).space, (y : E) ∈ U ∩ convexHull ℝ (range u) →
            h y ∈ (extChartAt I (h x)).source ∧ g y = extChartAt I (h x) (h y)) ∧
          ∃ b : Basis (Fin (finrank ℝ G)) ℝ (TangentSpace I (h x)),
            (∀ i, b i = fderiv ℝ g x (u (Fin.cast hn i).succ - u 0)) ∧
              b.orientation = if oW.toFun (Fin.cons a u : Fin (n + 2) → E) = 1 then o.toFun (h x)
                else -o.toFun (h x)

end Geometry.SimplicialComplex.Orientation
