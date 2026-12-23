/-
The grading of the stated skein module along a boundary edge, and the leading term of an element
for this grading.
-/
import Canon.Skein.Stated

/-!
# The leading term along a boundary edge

Let `S` be an oriented surface with boundary and `b` a boundary edge of `S`, a connected
component of its boundary.  The sum of the states of the ends of a stated tangle on `b`, the
state `+` counting as `1` and the state `-` as `-1`, is the degree of the tangle along `b`.
The classes of the stated tangles of degree `m` span a submodule of the stated skein module,
and the stated skein module is the direct sum of these submodules: it is graded along `b`.  The
leading term along `b` of a non-zero element is its part of the largest degree in which it has
a non-zero part.

## Main definitions

* `Skein.StatedTangle.numEndsOn T b l`: the number of the ends of `T` on `b` with the state `l`.
* `Skein.StatedTangle.edgeDegree T b`: the degree of `T` along `b`.
* `Skein.StatedSkein.edgeGradedPiece o R r b m`: the submodule spanned by the classes of the
  stated tangles of degree `m` along `b`.
* `Skein.StatedSkein.IsLeadingTerm o R r b x y`: `y` is not zero, it lies in the part of some
  degree `k`, and `x - y` is a sum of elements of the parts of degrees below `k`.
* `Skein.StatedSkein.leadingTerm o R r b x`: the leading term of `x` along `b`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- The number of the ends with the state `l` of the stated tangle `T` on the boundary edge `b`
of the surface `S`, a connected component of the boundary of `S`.  The ends of `T` with the
state `l` are finitely many pairwise disjoint vertical segments over boundary points of `S`,
and `T.1.2 l` is the set of their points; the ends on `b` are the connected components of the
part of this set that lies over the points of `b`, and this is their number. -/
def StatedTangle.numEndsOn (T : StatedSurfaceTangle I S)
    (b : ConnectedComponents (I.boundary S)) (l : ℤˣ) : ℕ :=
  Nat.card (ConnectedComponents
    ↥(T.1.2 l ∩ Prod.fst ⁻¹' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}))))

omit [FiniteDimensional ℝ E] in
/-- The *degree along the boundary edge `b`* of the stated tangle `T`: the sum of the states of
the ends of `T` on `b`, the state `+` counting as `1` and the state `-` as `-1`.  It is the
number of the ends of `T` on `b` with the state `+` minus the number of those with the state
`-`. -/
def StatedTangle.edgeDegree (T : StatedSurfaceTangle I S)
    (b : ConnectedComponents (I.boundary S)) : ℤ :=
  (T.numEndsOn b 1 : ℤ) - (T.numEndsOn b (-1) : ℤ)

namespace StatedSkein

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)
  (b : ConnectedComponents (I.boundary S))

/-- The part of degree `m` of the stated skein module of `S` for the grading along the boundary
edge `b`: the submodule spanned by the classes of the stated tangles whose degree along `b`,
the sum of the states of their ends on `b`, is `m`. -/
def edgeGradedPiece (m : ℤ) : Submodule R (StatedSkein o R r) :=
  Submodule.span R {x | ∃ T : StatedSurfaceTangle I S, T.edgeDegree b = m ∧ x = mk o R r T}

/-- The element `y` of the stated skein module is a *leading term along the boundary edge `b`*
of the element `x`: `y` is not zero, it lies in the part of some degree `k` of the grading along
`b`, and `x - y` is a sum of elements of the parts of degrees smaller than `k`.  So `x` is the
sum of `y` and of terms of smaller degree along `b`. -/
def IsLeadingTerm (x y : StatedSkein o R r) : Prop :=
  y ≠ 0 ∧ ∃ k : ℤ, y ∈ edgeGradedPiece o R r b k ∧
    x - y ∈ ⨆ m : {m : ℤ // m < k}, edgeGradedPiece o R r b m

open Classical in
/-- The *`b`-leading term* `lt_b(x)` of an element `x` of the stated skein module of the
oriented surface `S`, for a boundary edge `b` of `S`.

The degree along `b` of a stated tangle is the sum of the states of its ends on `b`, with `+`
as `1` and `-` as `-1` (`Skein.StatedTangle.edgeDegree`), and the classes of the stated tangles
of degree `m` span the part of degree `m` of the stated skein module
(`Skein.StatedSkein.edgeGradedPiece`); these parts are the grading along `b`.  The leading term
of `x` is the element `y` such that `y` is not zero, `y` lies in the part of some degree `k`,
and `x - y` is a sum of elements of the parts of degrees smaller than `k`
(`Skein.StatedSkein.IsLeadingTerm`): the part of `x` of the largest degree along `b` in which
`x` has a non-zero part.  When `x` is written as a combination `∑ c_j D_j` of classes of stated
tangles and `k` is the largest of the degrees of the `D_j` along `b`, the leading term is the
sum of the terms `c_j D_j` with `D_j` of degree `k`, provided this sum is not zero.  When there
is not exactly one such `y`, as for `x = 0`, the value is `0`.

See more: le-triangular p.13
See more: le-triangular p.12
See more: le-triangular p.13
See more: le-triangular p.12
Convention: the value is `0` when `x` has no single leading term, as at `x = 0`, which the source excludes; it is the non-zero `y` of some degree `k` along `b` with `x - y` of degrees below `k`, with no choice of basis or of boundary orientation; `S` is any oriented manifold, `b` a component of its boundary. -/
def leadingTerm (x : StatedSkein o R r) : StatedSkein o R r :=
  if h : ∃! y, IsLeadingTerm o R r b x y then h.choose else 0

end StatedSkein

end Skein
