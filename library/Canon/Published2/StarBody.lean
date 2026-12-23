/-
The radial function of a set.
-/
import Mathlib.Data.ENNReal.Basic

/-!
# The radial function of a set

A star body, a set with the origin in its interior that meets every ray from the origin in a
segment, is described by the distance from the origin at which each ray leaves it.  In units of a
vector `u` on the ray this distance is the radial function of the set at `u`.

## Main definitions

* `Published2.StarBody.radialFunction K u`: the supremum of the numbers `a ≥ 0` with `a • u ∈ K`.
-/

open scoped ENNReal NNReal

namespace Published2.StarBody

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *radial function* `ρ_K` of a subset `K` of a real vector space: its value at the vector `u`
is the supremum of the numbers `a ≥ 0` for which `a u` lies in `K`.  For a unit vector `u` it is the
distance from the origin to the farthest point of `K` on the ray through `u`.

Original citation: Gardner, Geometric Tomography.
See more: standard notion (Milman, Milman and Rotem, Reciprocals and Flowers in Convexity, arXiv:1812.08709,
§1)
Convention: the value is `∞` if `K` holds points of the ray through `u` as far out as one likes, and `0` if it holds none; the set need not be star-shaped. -/
noncomputable def radialFunction (K : Set E) (u : E) : ℝ≥0∞ :=
  ⨆ (a : ℝ≥0) (_ : (a : ℝ) • u ∈ K), (a : ℝ≥0∞)

end Published2.StarBody
