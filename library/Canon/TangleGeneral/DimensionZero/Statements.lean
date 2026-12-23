import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.PointedEvaluation
import Canon.HigherCat.WeakEquivalence
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point

/-!
# The tangle hypothesis for framed tangles of dimension zero

The statement of `Canon.Tangle.Higher.Monoidal.Statements` with the dimension of the tangles set
to zero, over the same tangles, pointed mapping spaces and adjoints. A framed tangle of dimension
zero is a finite subset of a box of `ℝ^k`, and its framing carries no information up to
homotopy, so the claim is that configurations of points are free on one point among the
`E_k`-monoidal spaces with duals.
-/

namespace TangleGeneral

open CategoryTheory Opposite Simplicial HigherCat HigherTangle

/-- **The tangle hypothesis for tangles of dimension zero.** Let `k ≥ 1` and let `X` be an
`E_k`-monoidal `(∞, 0)`-category, given by its `k`-fold delooping with a base object `x`: a
`k`-uple simplicial space that is a `k`-monoidal complete `0`-fold Segal space. Suppose that
`X` has duals, which says that every `k`-morphism of the delooping has a left and a right
adjoint, and that it has adjoints, a condition on the `j`-morphisms of `X` for `0 < j < 0` and
so on none. Then evaluation at the origin of `ℝ^k` is a weak equivalence from the space of
`E_k`-monoidal functors out of the framed tangles of dimension zero in `ℝ^k`, the pointed maps
between the deloopings, to the space of objects of `X`, the level `(1, …, 1)` of the delooping.

Catalogue: qt-thm-w-tangle-hypothesis-in-dimension-zero

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: the general E_k-monoidal statement at n = 0, in universe 0: X is its k-fold delooping with base x, monoidal functors are pointed maps of deloopings, tangles uncompleted; framings are Gauss-map nullhomotopies ending at the plane ℝ^k × 0, unique up to homotopy on points; duals then make all objects invertible. -/
theorem isWeakEquivalence_evalAt_point_dimension_zero (k : ℕ) (hk : 1 ≤ k)
    (X : NUpleSimplicialSpace.{0} (k + 0)) (hX : IsKMonoidal k 0 X)
    (hd : AdmitsAdjoints k X)
    (ha : ∀ j : ℕ, k < j → j < k + 0 → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 k 0) X x
      (op fun i : Fin (k + 0) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌) (Tang.point 0 k 0)) :=
  sorry

end TangleGeneral
