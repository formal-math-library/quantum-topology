/-
The sets of labelled planar tangles, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Tangle

/-!
# The sets `T_k(L)` of labelled planar tangles

The source fixes sets of labels `L j`, one for each size `j` of box.  In a labelled planar network
every `j`-box carries an element of `L j`, so that there are no boxes of the sizes without labels.
The labelled planar `k`-tangles, up to isotopies that fix the boundary of the standard `k`-box,
form the set `T_k(L)`, and `T_0(L)` is the set of the labelled networks whose unbounded region is
positively oriented, up to planar isotopy.

## Main definitions

* `PlanarAlgebraB.LabelledTangle`: the set `T_k(L)`.
-/

universe u

namespace PlanarAlgebraB

/-- The set `T_k(L)` of the classes of labelled planar `k`-tangles under isotopy, for the sets
of labels `L j`; the set of all labels is their disjoint union `Σ j, L j`.  The tangles lie in a
rectangle with `k` end points on its top edge and `k` on its bottom edge, and isotopies fix the
boundary of the rectangle.  Each `j`-box carries a label from `L j`; without any labels there are
no boxes, and the tangles consist of strings and closed loops.  The region at the far left of the
rectangle is unshaded, that is, positively oriented; for `k = 0` it is part of the unbounded region
of a labelled network.

See more: standard textbooks
See more: jones-planar-algebras-i p.15
Convention: L j is the source's L_j for j ≥ 1, their disjoint union Σ j, L j; L 0 is extra and empty in the source's case; every box has a label, where Definition 1.3 asks for a label only on boxes of the sizes that have some, since Example 2.1 has no boxes over the empty set of labels; tangles are in generic position by slices from top to bottom, isotopy by the moves of `TangleB`. -/
abbrev LabelledTangle (L : ℕ → Type u) (k : ℕ) : Type u :=
  TangleB L false k k

end PlanarAlgebraB
