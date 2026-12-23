/-
Closed braids in a solid torus, and the closure of a geometric braid.
-/
import Canon.Topology.Knot.Braid
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Closed braids in a solid torus

A closed braid on `n` strands lies in the solid torus `S¹ × ℂ` and meets every fibre `{s} × ℂ` in
`n` points, which vary smoothly with `s`.  A geometric braid becomes a closed braid when its two
ends are closed up.

## Main definitions

* `Published3.ClosedBraid`: closed braids, given by their points in the fibres.
* `Published3.ClosedBraid.IsClosureOf`: the closed braid is the closure of a geometric braid.

The links in space that closed braids form are in `Canon.Published3.Braid.ClosedBraidLink`.
-/

open scoped ContDiff

namespace Published3

/-- A **closed braid** on `n` strands in the solid torus `S¹ × ℂ`: for every `s` in the circle
`ℝ / 2πℤ`, `n` distinct points of the plane, which vary smoothly with `s`.  The points at `s = 0`
are numbered, and `strand k s` is the place at the parameter `s` of the point that starts as the
`k`-th one.  One turn around the circle leads the `n` points back to the same set of points, the
`k`-th to the place where the `perm k`-th started.

See more: eens-knot-contact-homology p.27
See more: rudolph-algebraic-functions-closed p.2
Convention: the fibre is the whole plane `ℂ`, that is, the solid torus is open; the functions of the angle are continued from `[0, 2π]` to `ℝ`, which states that the closed braid is smooth where the turn closes; the numbering of the points is part of the data. -/
structure ClosedBraid (n : ℕ) where
  /-- The number of the point in whose place the `k`-th point arrives after one turn. -/
  perm : Equiv.Perm (Fin n)
  /-- The place of the `k`-th point, continued along the circle. -/
  strand : Fin n → ℝ → ℂ
  /-- The points vary smoothly. -/
  contDiff_strand (k : Fin n) : ContDiff ℝ ∞ (strand k)
  /-- In every fibre the `n` points are distinct. -/
  injective_strand (s : ℝ) : Function.Injective fun k => strand k s
  /-- After one turn the `k`-th point is where the `perm k`-th started. -/
  strand_add_two_pi (k : Fin n) (s : ℝ) : strand k (s + 2 * Real.pi) = strand (perm k) s

/-- The closed braid `B` is the **closure** of the geometric braid `β`: it arises from `β` by
closing up the ends, the top of the cylinder in which `β` lies being glued to its bottom.  During
one turn around the circle the points of `B` run once, at a speed given by `φ`, through the
strands of `β`.

See more: birman-brendle-braids-survey p.12
Convention: the ends are closed up in the solid torus; the passage through the braid may slow down at the ends, so that the strands of every smooth braid, which need not fit together smoothly there, have a closure; it is unique up to the speed. -/
def ClosedBraid.IsClosureOf {n : ℕ} (B : ClosedBraid n) (β : GeometricBraid n) : Prop :=
  ∃ φ : C(unitInterval, unitInterval), Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ (k : Fin n) (t : unitInterval),
      B.strand k (2 * Real.pi * t) = Complex.equivRealProd.symm (β.strand k (φ t))

end Published3
