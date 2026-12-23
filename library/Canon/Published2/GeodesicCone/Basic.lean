/-
Straight simplices as iterated geodesic cones.
-/
import Canon.Lemmas.Links2.GeodesicCone.Join

/-!
# Straight simplices

In hyperbolic space, and in every simply connected complete manifold of nonpositive curvature, any
two points are joined by a unique geodesic, which depends continuously on its end points. Coning
along these geodesics makes a singular simplex out of every finite sequence of points.

The geodesics from a point `p` form a contraction of the space: a homotopy from the constant map
with value `p` to the identity. This is all that the construction needs.

## Main definitions

* `Published2.GeodesicCone.straightSimplex γ x`: the straight simplex with the vertices `x`.
-/

namespace Published2.GeodesicCone

/-- The *straight simplex* with the vertices `x₀, …, xₙ` in a space with chosen paths from every
point `p` to all points, which depend continuously on the end point: the contractions `γ p`. In
hyperbolic space these are the geodesics, at constant speed. A straight `0`-simplex is a point. On
the segment from the first vertex to a point `z` of the opposite face the straight simplex is the
path from `x₀` to the image of `z` under the straight simplex with the vertices `x₁, …, xₙ`.

See more: Frigerio, Bounded Cohomology of Discrete Groups, section 8.4
Convention: the source has the geodesics of a simply connected complete manifold of nonpositive curvature and the last vertex as the apex; here any contractions of a space may take their place, and the apex is the first vertex. -/
noncomputable def straightSimplex {X : Type*} [TopologicalSpace X]
    (γ : ∀ p : X, (ContinuousMap.const X p).Homotopy (.id X)) :
    ∀ {n : ℕ}, (Fin (n + 1) → X) → C(stdSimplex ℝ (Fin (n + 1)), X)
  | 0, x => .const _ (x 0)
  | _ + 1, x => isQuotientMap_join.lift
      ((γ (x 0)).toContinuousMap.comp (.prodMap (.id _) (straightSimplex γ (Fin.tail x))))
      (factorsThrough_join _ _)

end Published2.GeodesicCone
