/-
Smooth families of string tangles in the cylinder, and of string links among them.
-/
import Canon.Knot.BalancedTangle

/-!
# Smooth families of string tangles

An `n`-string tangle in the cylinder `D × I` over the closed unit disc consists of `n` disjoint
properly embedded arcs. A smooth family of such tangles with one parameter is an isotopy, in which
the ends of the arcs may move in the end discs. The tangles are string links if every arc runs from
the bottom disc to the top disc.

## Main definitions

* `Published3.IsStringFamily`: the smooth families of `n`-string tangles.
* `Published3.IsStringLinkFamily`: those in which every arc runs from the bottom to the top.
-/

open Set
open scoped ContDiff

namespace Published3

open Knot

variable {n : ℕ}

/-- A **smooth family of `n`-string tangles** in the cylinder `D × I` with the parameter `u`, that
is, an isotopy through such tangles. For each `u` the arcs `A u 0, …, A u (n - 1)`, images of
`[0, 1]`, are immersed, injective and disjoint; they end in the open end discs, to which they are
transverse, and their other points lie in the open cylinder.

See more: standard textbooks
Convention: the ends may move, each in its open disc; an arc may have both ends in one disc; `u` and the parameter `t` of the arcs are real numbers, and only `t` from 0 to 1 belongs to the arcs. -/
structure IsStringFamily (A : ℝ → Fin n → ℝ → ℂ × ℝ) : Prop where
  contDiff (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i p.2
  deriv_ne_zero (u : ℝ) (i : Fin n) : ∀ t ∈ Icc (0 : ℝ) 1, deriv (A u i) t ≠ 0
  injective (u : ℝ) (i j : Fin n) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    A u i s = A u j t → i = j ∧ s = t
  mem_openCylinder (u : ℝ) (i : Fin n) : ∀ t ∈ Ioo (0 : ℝ) 1, A u i t ∈ openCylinder
  ends_mem (u : ℝ) (i : Fin n) : A u i 0 ∈ endDiscs ∧ A u i 1 ∈ endDiscs
  transverse (u : ℝ) (i : Fin n) : (deriv (A u i) 0).2 ≠ 0 ∧ (deriv (A u i) 1).2 ≠ 0

/-- A **smooth family of string links** with `n` strings in the cylinder `D × I`: a smooth family of
`n`-string tangles in which every arc runs from the bottom disc to the top disc.

See more: standard textbooks
Convention: the ends may move in the open discs, and the upper end of a string need not lie over its lower end, so that every geometric braid is a string link. -/
def IsStringLinkFamily (A : ℝ → Fin n → ℝ → ℂ × ℝ) : Prop :=
  IsStringFamily A ∧ ∀ u i, (A u i 0).2 = 0 ∧ (A u i 1).2 = 1

end Published3
