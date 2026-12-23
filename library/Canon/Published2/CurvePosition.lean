/-
Curves on a surface in general position and in minimal position.
-/
import Canon.Surface.CrossOnce
import Canon.Surface.Curve
import Canon.Surface.Intersection

/-!
# General position and minimal position of curves

Curves on a surface are in general position when they meet only in transverse double points, and
two curves are in minimal position when no isotopy lowers the number of their common points.

As in `Canon.Surface.Curve`, curves are unoriented and unparametrised: they are subsets of an
arbitrary topological space, the intended spaces being surfaces.

## Main definitions

* `Published2.CurvePosition.CrossAt a b x`: the curves `a` and `b` cross transversally at `x`.
* `Published2.CurvePosition.InGeneralPosition c`: the simple closed curves `c i` meet only in
  transverse double points.
* `Published2.CurvePosition.InMinimalPosition a b`: the simple closed curves `a` and `b` have as
  few common points as their isotopy classes allow.
* `Published2.CurvePosition.ArePairwiseMinimal c`: curves in general position any two of which
  are in minimal position.
-/

namespace Published2.CurvePosition

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `a` and `b` of a surface `X` *cross transversally at* the point `x`: it is a
common point of them, and within some open neighbourhood of `x` they have no other common point
and are, in a suitable plane chart, the two coordinate axes.

See more: standard textbooks
Convention: transversality is topological, as for `Surface.CrossOnce`; smooth curves whose tangent vectors at `x` are linearly independent cross at `x` in this sense. -/
def CrossAt (a b : Set X) (x : X) : Prop :=
  x ∈ a ∩ b ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Surface.CrossOnce (a ∩ U) (b ∩ U)

/-- The subsets `c i` of a surface `X` are simple closed curves *in general position*: any two
of them cross transversally at each of their common points, and no point lies on three of them.
All their crossings are then transverse double points.

See more: standard textbooks
Convention: the family may be indexed by any set, the usual families being finite; `c i = c j` with `i ≠ j` is excluded, as a curve does not cross itself transversally. -/
structure InGeneralPosition {ι : Type*} (c : ι → Set X) : Prop where
  /-- Every member is a simple closed curve. -/
  isSimpleClosedCurve : ∀ i, Surface.IsSimpleClosedCurve (c i)
  /-- Two members cross at each common point. -/
  crossAt : ∀ i j, i ≠ j → ∀ x ∈ c i ∩ c j, CrossAt (c i) (c j) x
  /-- No three members have a common point. -/
  inter_eq_empty : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c i ∩ c j ∩ c k = ∅

/-- The simple closed curves `a` and `b` of a surface `X` are *in minimal position*: they have
finitely many common points, and their number is the geometric intersection number of the two
curves, the least number of common points of a curve isotopic to `a` and a curve isotopic to `b`.

See more: standard textbooks
Convention: curves are moved by isotopies with compact support, as for `Surface.geometricIntersection`; on a surface homotopic simple closed curves are isotopic, so the least number is the same over homotopy classes. -/
structure InMinimalPosition (a b : Set X) : Prop where
  /-- The first curve. -/
  left : Surface.IsSimpleClosedCurve a
  /-- The second curve. -/
  right : Surface.IsSimpleClosedCurve b
  /-- The curves have finitely many common points. -/
  finite_inter : (a ∩ b).Finite
  /-- No isotopy lowers the number of common points. -/
  encard_inter : (a ∩ b).encard = Surface.geometricIntersection a b

/-- The simple closed curves `c i` of a surface `X` are *pairwise in minimal position*: they are
in general position, so that they meet only in transverse double points, and any two of them are
in minimal position.

See more: standard textbooks
Convention: points common to three curves are excluded, as in the usual systems of curves that fill a surface. -/
structure ArePairwiseMinimal {ι : Type*} (c : ι → Set X) : Prop extends InGeneralPosition c where
  /-- Two members are in minimal position. -/
  inMinimalPosition : ∀ i j, i ≠ j → InMinimalPosition (c i) (c j)

end Published2.CurvePosition
