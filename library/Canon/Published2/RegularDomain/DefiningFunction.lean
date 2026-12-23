/-
Regular domains given by a defining function.
-/
import Canon.Geometry.Manifold.Transversality
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Defining functions of regular domains

A regular domain of a manifold `M` without boundary is a closed subset with smooth boundary and of
the same dimension.  It is given by a smooth function `f` as the set of the points at which `f` is
at most `b`, where `b` is a regular value of `f`.

## Main definition

* `Published2.RegularDomain.IsRegularSublevelSet I f b D`: the subset `D` of `M` is the regular
  sublevel set of `f` at the level `b`.
-/

open Set
open scoped ContDiff Manifold

namespace Published2.RegularDomain

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `D` of the manifold `M` is the **regular sublevel set** of the function `f` at the
level `b`: the function is smooth, `b` is a regular value of it, and `D` consists of the points at
which `f` is at most `b`.  The function `f` is then called a **defining function** of the regular
domain `D`.

The regular superlevel set `{x | b ≤ f x}` is the regular sublevel set of `-f` at the level `-b`.

See more: standard textbooks
Convention: `M` is meant to have no boundary: only then is the level `b` the smooth boundary of the domain; compactness of `D` is a condition of its own. -/
def IsRegularSublevelSet (f : M → ℝ) (b : ℝ) (D : Set M) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ Manifold.IsRegularValue I 𝓘(ℝ, ℝ) f b ∧ D = f ⁻¹' Iic b

end Published2.RegularDomain
