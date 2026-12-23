/-
Circle domains of the Riemann sphere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Circle domains

Koebe asked whether every domain of the Riemann sphere is conformally equivalent to one that is
bounded by circles and points.  He proved it for the domains with finitely many boundary components.

## Main definitions

* `Published2.CircleDomain.IsCircle`: the circles of the Riemann sphere.
* `Published2.CircleDomain.IsCircleDomain`: the domains bounded by circles and points.
-/

open Metric OnePoint

namespace Published2.CircleDomain

/-- The subset `C` is a *circle* of the Riemann sphere `ℂ ∪ {∞}`: it is a circle of the plane, or it
consists of a line of the plane and the point `∞`.

See more: standard textbooks -/
def IsCircle (C : Set (OnePoint ℂ)) : Prop :=
  (∃ (c : ℂ) (r : ℝ), 0 < r ∧ C = (↑) '' sphere c r) ∨
    ∃ a b : ℂ, a ≠ b ∧ C = insert ∞ ((↑) '' (line[ℝ, a, b] : Set ℂ))

/-- The subset `U` of the Riemann sphere `ℂ ∪ {∞}` is a *circle domain*: it is open, connected and
not empty, and each connected component of its boundary is a circle or a point.

See more: Z.-X. He and O. Schramm, Fixed points, Koebe uniformization and circle packings, Introduction -/
def IsCircleDomain (U : Set (OnePoint ℂ)) : Prop :=
  IsOpen U ∧ IsConnected U ∧ ∀ x ∈ frontier U,
    IsCircle (connectedComponentIn (frontier U) x) ∨ connectedComponentIn (frontier U) x = {x}

end Published2.CircleDomain
