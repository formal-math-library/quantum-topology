/-
Homotopies of paths with fixed end points.
-/
import Mathlib.Topology.Homotopy.Path

/-!
# Homotopies of paths

A homotopy between two paths from `x₀` to `x₁` in a topological space is a continuous
deformation of the first path into the second through paths from `x₀` to `x₁`: the two end
points do not move during the deformation.

Mathlib has this notion as `Path.Homotopy`, and the relation "there is a homotopy of paths" as
`Path.Homotopic`.  This file records the notion under the name used in the sources.  The tests
of the companion file spell the notion out as a map of the square in the coordinates of the
sources, `F (s, t) = f_t s`.

## Main definitions

* `Topology.PathHomotopy f₀ f₁`: the homotopies of paths from `f₀` to `f₁`.
-/

namespace Topology

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

/-- A homotopy of paths from `f₀` to `f₁`, two paths from `x₀` to `x₁` in a topological space
`X`: a continuous map `H : I × I → X` of the square, `I` the unit interval, with
`H (0, s) = f₀ s`, `H (1, s) = f₁ s`, `H (t, 0) = x₀` and `H (t, 1) = x₁` for all `s` and `t`.
So `f_t = H (t, ·)` is a family of paths from `x₀` to `x₁` that starts at `f₀`, ends at `f₁`
and depends continuously on `(s, t)`; the end points stay fixed.  Two paths are homotopic when
such a homotopy exists.

Convention: the first coordinate of the square is the time `t` of the deformation and the second
is the parameter `s` of the paths, as in Mathlib; the sources write the same map as
`F (s, t) = f_t s`.

See more: standard textbooks -/
abbrev PathHomotopy (f₀ f₁ : Path x₀ x₁) : Type _ :=
  Path.Homotopy f₀ f₁

end Topology
