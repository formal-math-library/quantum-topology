import Mathlib.Topology.ContinuousMap.Basic

/-!
# The wedge sum

The wedge sum of a family of pointed spaces is their disjoint union with all base points glued to
one point, the new base point.

## Main definitions

* `Published2.WedgeSum.Wedge x`: the wedge sum of the spaces `X j` with the base points `x j`.
* `Published2.WedgeSum.basePoint x`: its base point.
* `Published2.WedgeSum.inclusion x j`: the inclusion of the summand `X j`.
* `Published2.WedgeSum.ofSigma x`: the quotient map from the disjoint union of the spaces.
-/

universe u v

namespace Published2.WedgeSum

variable {J : Type v} {X : J → Type u} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

/-- The **wedge sum** of a family of pointed topological spaces `(X j, x j)`: the quotient of the
disjoint union of a point and all `X j` in which the points `x j` are identified with the extra
point. The extra point makes the wedge sum of an empty family a point.

See more: standard textbooks -/
def Wedge : Type (max u v) :=
  Quot fun a b : PUnit.{1} ⊕ (Σ j, X j) ↦ ∃ j, a = .inl PUnit.unit ∧ b = .inr ⟨j, x j⟩

/-- The quotient topology of the wedge sum. -/
instance : TopologicalSpace (Wedge x) :=
  instTopologicalSpaceQuot

/-- The **base point** of the wedge sum, the class of all the points `x j`.

See more: standard textbooks -/
def basePoint : Wedge x :=
  Quot.mk _ (.inl PUnit.unit)

/-- The **inclusion of a summand** `X j` in the wedge sum of a family of pointed spaces.

See more: standard textbooks -/
def inclusion (j : J) : C(X j, Wedge x) where
  toFun y := Quot.mk _ (.inr ⟨j, y⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

/-- The **quotient map from the disjoint union** of a family of pointed spaces to their wedge sum,
which identifies all base points.

See more: standard textbooks -/
def ofSigma : C(Σ j, X j, Wedge x) where
  toFun z := Quot.mk _ (.inr z)
  continuous_toFun := continuous_quot_mk.comp continuous_inr

end Published2.WedgeSum
