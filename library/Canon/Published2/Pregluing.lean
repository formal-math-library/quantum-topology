/-
Splicing and pregluing of two maps on a strip or a cylinder.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic

/-!
# Pregluing

Gluing theorems in Floer homology start from two trajectories, the second of which begins where
the first one ends, and from a large parameter.  Both are maps on a product `A × ℝ`, the last
coordinate being time: `A` is an interval for holomorphic strips, a circle for cylinders, and a
point for the flow lines of a Morse function.  The first trajectory is moved to an early time `a`
and the second to a late time `b`, far from the first, and they are put together to one map that
is nearly a trajectory.  Often `a = -T` and `b = T`.

The file has the two ways to put them together.  The *splice* follows the first map up to the
middle between the two times and the second one afterwards; it is used for the coefficients of
the linearised operators, which need not be continuous at the switch.  The *pregluing* multiplies
each of the two by a cutoff function and adds them, in coordinates in which the common end of the
two trajectories is the origin; it is as smooth as the data.

## Main definitions

* `Published2.Pregluing.splice a b u v`: the splice of `u`, moved to `a`, and `v`, moved to `b`.
* `Published2.Pregluing.preglue β γ a b ξ η`: the pregluing of `ξ`, moved to `a` and cut off by
  `β`, and `η`, moved to `b` and cut off by `γ`.
-/

noncomputable section

namespace Published2.Pregluing

variable {A : Type*}

/-- The *splice* of two maps `u` and `v` on the strip or cylinder `A × ℝ`: the map that up to the
time `(a + b) / 2` is `u` translated in time by `a`, so that what `u` does at the time `0` happens
at the time `a`, and that afterwards is `v` translated by `b`.  For `a = -T` and `b = T` it is
`u (s, t + T)` for `t ≤ 0` and `v (s, t - T)` for `t > 0`.

See more: M. Schwarz, Morse Homology (gluing of asymptotically constant operators)
Convention: `A` is any set, an interval for a strip and a circle for a cylinder; the two translations are free, the symmetric choice being `-T` and `T`; at the switching time itself the first map counts. -/
def splice {X : Type*} (a b : ℝ) (u v : A × ℝ → X) (p : A × ℝ) : X :=
  if p.2 ≤ (a + b) / 2 then u (p.1, p.2 - a) else v (p.1, p.2 - b)

/-- The *pregluing* of two sections `ξ` and `η` over the strip or cylinder `A × ℝ`, with values in
a real vector space: `ξ` is translated in time by `a` and multiplied by the function `β` of time,
`η` is translated by `b` and multiplied by the function `γ` of time, and the two are added.  The
functions `β` and `γ` are meant as cutoff functions: `β` is one at early times and zero at late
times, and `γ` is zero at early times and one at late times.  For `a = -T` and `b = T` the value
at `(s, t)` is `β(t) ξ(s, t + T) + γ(t) η(s, t - T)`.

Original citation: Audin, Damian, Morse Theory and Floer Homology.
See more: Lee, Reidemeister Torsion in Floer-Novikov Theory and Counting Pseudo-holomorphic Tori, II,
arXiv:math/0505013, Section 1.2; Frauenfelder, Weber, Local gluing, arXiv:2401.10151, (2.11)
Convention: the sections are read in coordinates in which the common end of the two trajectories is zero; the cutoff functions are any two functions of time and the two translations are free, the symmetric choice being `-T` and `T`. -/
def preglue {E : Type*} [AddCommGroup E] [Module ℝ E] (β γ : ℝ → ℝ) (a b : ℝ)
    (ξ η : A × ℝ → E) (p : A × ℝ) : E :=
  β p.2 • ξ (p.1, p.2 - a) + γ p.2 • η (p.1, p.2 - b)

end Published2.Pregluing
