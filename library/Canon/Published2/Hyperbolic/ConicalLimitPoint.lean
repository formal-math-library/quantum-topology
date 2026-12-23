/-
Conical limit points of a group of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.LimitSet

/-!
# Conical limit points

A limit point of a group of isometries of hyperbolic 3-space is conical, or radial, when the orbit
of a point approaches it inside a cone, that is, within a bounded hyperbolic distance of a geodesic
ray.

## Main definitions

* `Published2.Hyperbolic.IsConicalLimitPointWith Γ C p`: the orbit comes within distance `C` of a
  ray to `p` arbitrarily far out.
* `Published2.Hyperbolic.IsConicalLimitPoint Γ p`: this holds for some `C`.
-/

open Filter Hyperbolic
open scoped NNReal

noncomputable section

namespace Published2.Hyperbolic

/-- The point `p` of the sphere at infinity `ℂ ∪ {∞}` is a *conical limit point with constant* `C`
of the group `Γ` of isometries of hyperbolic 3-space: there is a geodesic ray ending at `p` with
points arbitrarily far out that have a point of the `Γ`-orbit of `(0, 1)` within distance `C`.

See more: Anderson, Falk and Tukia, Conformal measures associated to ends of hyperbolic n-manifolds,
arXiv:math/0409582, Section 2 (after Beardon and Maskit, 1974); Kapovich, Benakli, Boundaries of
hyperbolic groups, arXiv:math/0202286
Convention: the ray is parametrised by arc length; `Γ` need not be discrete; the least possible `C` depends on the base point `(0, 1)`, the existence of a `C` does not. -/
def IsConicalLimitPointWith (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (C : ℝ)
    (p : OnePoint ℂ) : Prop :=
  ∃ ray : ℝ≥0 → UpperHalfSpace, Isometry ray ∧ Tendsto ray atTop (idealNhds p) ∧
    ∃ᶠ s in atTop, ∃ γ ∈ Γ, dist (ray s) (γ (UpperHalfSpace.mk 0 1 one_pos)) ≤ C

/-- The point `p` of the sphere at infinity is a *conical limit point*, also called a radial limit
point or a point of approximation, of the group `Γ` of isometries of hyperbolic 3-space: arbitrarily
far out on a geodesic ray ending at `p` there are points within a bounded distance of an orbit
of `Γ`.

See more: Anderson, Falk and Tukia, Conformal measures associated to ends of hyperbolic n-manifolds,
arXiv:math/0409582, Section 2 (after Beardon and Maskit, 1974); Kapovich, Benakli, Boundaries of
hyperbolic groups, arXiv:math/0202286 -/
def IsConicalLimitPoint (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (p : OnePoint ℂ) : Prop :=
  ∃ C : ℝ, IsConicalLimitPointWith Γ C p

end Published2.Hyperbolic

end
