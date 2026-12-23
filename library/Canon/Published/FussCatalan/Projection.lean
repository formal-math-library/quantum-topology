/-
The projections that generate the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan.Trace
import Mathlib.Algebra.Field.Defs

/-!
# The projections of a Fuss–Catalan algebra

The strands of a Fuss–Catalan diagram come in blocks of `k`, one strand of each colour, and
neighbouring blocks are mirror images of each other.  So around the boundary of two neighbouring
blocks one can draw `r ≤ k` nested arcs on each edge, the arcs having the `r` colours next to the
boundary.  This diagram squares to itself times the loop values of these colours.  Divided by them
it is an idempotent, `Published.FussCatalan.projection`.

For two colours and an intermediate subfactor `N ⊆ P ⊆ M`, the projections with two arcs stand for
the Jones projections of `N ⊆ M`, and those with one arc for the projections onto the intermediate
algebras.
-/

universe u

namespace Published.FussCatalan

open TemperleyLiebB

variable {K : Type u} [Field K] {k : ℕ} [NeZero k]

/-- **The generating projections of the Fuss–Catalan algebras** of Bisch and Jones. In the algebra
of `n` blocks of strands of `k` colours, the projection of index `j` with `r` arcs is the diagram
with `r` nested arcs on each edge around the boundary of the blocks `j - 1` and `j` and vertical
strands elsewhere, divided by the loop values of the colours of the `r` arcs.  These are the colours
of the first `r` places of the block `j`.

For two colours with the loop values `b, a` the projection with two arcs is `(a b)⁻¹` times the
diagram of two nested caps and cups; this is the Jones projection `e_j`.  The projection with one
arc is `a⁻¹` or `b⁻¹` times the diagram of one cap and cup, for odd and for even `j`; this is the
projection `p_j` of an intermediate subfactor.

See more: standard textbooks
Convention: blocks are counted from `0` and `1 ≤ j ≤ n - 1`; any number `k` of colours, one intermediate subfactor being the case `k = 2`; the loop values are meant to be nonzero, and if that of one of the arcs is `0` the value here is `0`. -/
noncomputable def projection (a : Fin k → K) (n j r : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) :
    FussCatalan K a n :=
  (∏ s ∈ Finset.range r, a (FussCatalan.colour k (j * k + s)))⁻¹ •
    FussCatalan.blockGen a n j r hj hjn hr

end Published.FussCatalan
