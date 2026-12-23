import Canon.FundamentalGroup.FreeLoop
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Geometric bases of the fundamental group of a punctured plane

The fundamental group of the plane without `n` points is free of rank `n`. Among its bases there are
those that consist of one loop round each of the points, and in which the loops are arranged so that
their product is a loop round all the points.

## Main definitions

* `Published2.PuncturedPlane.IsGeometricBasis c g`: the elements `g 0, …, g (n - 1)` of the
  fundamental group of the plane without the points `c 0, …, c (n - 1)` are a geometric basis.
-/

namespace Published2.PuncturedPlane

open FundamentalGroup Metric

/-- Let the points of the set `V` of the complex plane, the punctures, be numbered
`c 0, …, c (n - 1)`. The elements `g 0, …, g (n - 1)` of the fundamental group of the plane without
`V` form a **geometric basis** if

* the group is free on them;
* `g i` is freely homotopic to a small circle about `c i`, run counterclockwise;
* the product `g 0 * ⋯ * g (n - 1)` is freely homotopic to a circle that encloses all punctures, run
  counterclockwise.

Seen on the sphere, the inverse of the product is a loop round the point at infinity.

See more: standard textbooks
Convention: the base point may be any point of the plane without `V`; the product is that of Mathlib, in which the last factor is run first. -/
structure IsGeometricBasis {V : Set ℂ} {n : ℕ} (c : Fin n ≃ V) {b : ↥Vᶜ}
    (g : Fin n → FundamentalGroup ↥Vᶜ b) : Prop where
  /-- The group is free on the elements. -/
  bijective_lift : Function.Bijective (FreeGroup.lift g)
  /-- The element `g i` represents a circle about `c i`, the radius `r` of which is positive because
  the circle lies in the plane without `V`. -/
  representsLoop (i : Fin n) : ∃ (r : ℝ) (γ : C(Circle, ↥Vᶜ)),
    closedBall (c i : ℂ) r ∩ V = {(c i : ℂ)} ∧ (∀ z, (γ z : ℂ) = c i + r * z) ∧ RepresentsLoop (g i) γ
  /-- The product represents a circle that encloses all punctures. -/
  representsLoop_prod : ∃ (r : ℝ) (γ : C(Circle, ↥Vᶜ)),
    V ⊆ ball 0 r ∧ (∀ z, (γ z : ℂ) = r * z) ∧ RepresentsLoop (List.ofFn g).prod γ

end Published2.PuncturedPlane
