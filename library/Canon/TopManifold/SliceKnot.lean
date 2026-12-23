import Canon.TopManifold.Submanifold

/-!
# Topologically slice knots in the `3`-sphere

The unit sphere `S³` of `ℝ⁴` is the boundary of the closed unit ball `B⁴`. A knot in `S³` is
topologically slice when it bounds a locally flat disc in `B⁴`.

## Main definitions

* `TopManifold.IsTopologicallySliceKnot K`: the subset `K` of `S³` is topologically slice in
  `B⁴`: a proper `2`-dimensional submanifold of `B⁴` is the image of the closed unit disc under a
  homeomorphism that carries the unit circle onto `K`.

The tests show that this is `TopManifold.IsTopologicallySlice`, the notion for subsets of an
arbitrary `4`-manifold, applied to `B⁴` and to `K` carried into `B⁴`.
-/

open Set Metric

namespace TopManifold

/-- A knot `K` in the unit sphere `S³` of `ℝ⁴`, given as a subset of the sphere, is
**topologically slice** if the closed unit ball `B⁴` contains a disc bounded by `K`: a subset `D`
of `B⁴` that is a proper `2`-dimensional submanifold, so closed and locally flat, with charts of
`B⁴` that carry `D` to the plane of the first two coordinates of `ℝ⁴` or, at the points of `D` on
the sphere, of the closed half-space, together with a homeomorphism from the closed unit disc of
`ℝ²` onto `D` that carries the unit circle onto `K`.

Convention: `K` may be any subset of the sphere; no knot is asked for beforehand. A subset that
is topologically slice is the image of a locally flat knot, and a proper submanifold meets the
sphere exactly in its boundary, so the disc meets `S³` in `K`.

See more: beke-hayden-tour-dimension-four p.20
See more: fnop-foundations-four-manifolds p.123 -/
def IsTopologicallySliceKnot (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsProperSubmanifold 4 2 D ∧
      ∃ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D,
        (fun p => ((h p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
            {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
          ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))

end TopManifold
