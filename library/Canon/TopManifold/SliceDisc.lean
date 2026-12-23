/-
Slice discs in topological 4-manifolds, after Friedl–Nagel–Orson–Powell, Chapter 15.
-/
import Canon.TopManifold.Submanifold

/-!
# Slice discs and topologically slice knots

Let `X` be a `4`-manifold, in the topological category, and `K` a subset of `X` (in the
applications, a knot in the boundary `3`-manifold of `X`).

## Main definitions

* `TopManifold.IsSliceDisc D K`: `D` is a slice disc in `X` with boundary `K`.
* `TopManifold.IsTopologicallySlice K`: `K` bounds a slice disc in `X`.
-/

open Set

namespace TopManifold

variable {X : Type*} [TopologicalSpace X]

/-- `D` is a slice disc in the `4`-manifold `X` bounded by `K`: a proper `2`-dimensional
submanifold of `X` that is homeomorphic to the closed unit disc of `ℝ²`, by a homeomorphism
carrying the unit circle onto `K`.

See more: fnop-foundations-four-manifolds p.123 -/
def IsSliceDisc (D K : Set X) : Prop :=
  IsProperSubmanifold 4 2 D ∧
    ∃ h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D,
      (fun p => ((h p : D) : X)) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = K

/-- `K` is topologically slice in the `4`-manifold `X`: it bounds a slice disc in `X`.

See more: fnop-foundations-four-manifolds p.123; beke-hayden-tour-dimension-four p.20 -/
def IsTopologicallySlice (K : Set X) : Prop :=
  ∃ D : Set X, IsSliceDisc D K

end TopManifold
