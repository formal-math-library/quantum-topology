/-
Piecewise-linear charts of subsets of a vector space, and the subsets which are piecewise-linear
manifolds with boundary.
-/
import Canon.StatementNotions.PLHomeo

/-!
# Subsets that are piecewise-linear manifolds

A subset of a real normed space is a piecewise-linear manifold with boundary if it is near each of
its points piecewise linearly homeomorphic to the closed half-space.

## Main definitions

* `Published2.PiecewiseLinear.Chart n P`: the piecewise-linear charts of the subset `P`.
* `Published2.PiecewiseLinear.IsManifold n P`: the subset `P` is a piecewise-linear `n`-manifold.
* `Published2.PiecewiseLinear.boundary n P`: the boundary points of `P`.
-/

namespace Published2.PiecewiseLinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A **piecewise-linear chart** of the subset `P` of a real normed space, in dimension `n`: a
piecewise-linear homeomorphism from a relatively open part of `P` onto a relatively open part of the
closed half-space of `ℝⁿ`, where the first coordinate is not negative.  The half-space of the point
`ℝ⁰` is this point.

See more: standard textbooks -/
structure Chart (n : ℕ) (P : Set V) where
  /-- An open set of the ambient space.  The chart is defined on the part of `P` in it. -/
  source : Set V
  isOpen_source : IsOpen source
  /-- An open set of `ℝⁿ`.  The chart is onto the part of the half-space in it. -/
  target : Set (Fin n → ℝ)
  isOpen_target : IsOpen target
  /-- The piecewise-linear homeomorphism. -/
  toPLHomeo : PLBlob.PLHomeo (P ∩ source) ({y | ∀ i : Fin n, i.val = 0 → 0 ≤ y i} ∩ target)

/-- The subset `P` of a real normed space is a **piecewise-linear `n`-manifold**, possibly with
boundary: each of its points lies in the domain of a piecewise-linear chart of `P`.

See more: standard textbooks -/
def IsManifold (n : ℕ) (P : Set V) : Prop :=
  ∀ x ∈ P, ∃ c : Chart n P, x ∈ c.source

/-- The **boundary** of a piecewise-linear `n`-manifold `P` in a real normed space: the points which
some piecewise-linear chart of `P` sends to the hyperplane that bounds the half-space, where the
first coordinate is zero.  In dimension `0` there are none.

See more: standard textbooks -/
def boundary (n : ℕ) (P : Set V) : Set V :=
  {x | ∃ (c : Chart n P) (hx : x ∈ P ∩ c.source) (i : Fin n),
    i.val = 0 ∧ (c.toPLHomeo ⟨x, hx⟩).1 i = 0}

end Published2.PiecewiseLinear
