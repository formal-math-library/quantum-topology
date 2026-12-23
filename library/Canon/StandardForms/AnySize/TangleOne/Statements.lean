import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.PointedEvaluation
import Canon.HigherCat.WeakEquivalence
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point

/-!
# The tangle hypothesis for framed tangles of dimension one, for targets of any size

The statement of `Canon.Tangle.Higher.Monoidal.Statements` with the dimension of the tangles set
to one, over the same tangles, pointed mapping spaces and adjoints. The target is an
`E_k`-monoidal `(∞, 1)`-category with duals whose levels lie in an arbitrary universe. The spaces
of tangles, which are small, are lifted to that universe level by level.
-/

universe w

open CategoryTheory Opposite Simplicial HigherCat HigherTangle

namespace StandardForms.AnySize

/-- **The tangle hypothesis for tangles of dimension one, for targets of any size.** Let `k ≥ 1`
and let `X` be an `E_k`-monoidal `(∞, 1)`-category, of whatever universe, given by its `k`-fold
delooping with a base object `x`: a `(k + 1)`-uple simplicial space that is a `k`-monoidal
complete `1`-fold Segal space. Suppose that `X` has duals, which says that every `k`-morphism of
the delooping has a left and a right adjoint, and that it has adjoints, a condition on the
`j`-morphisms of `X` for `0 < j < 1` and so on none. Then evaluation at the origin of `ℝ^k`,
spread out along the last coordinate, is a weak equivalence from the space of `E_k`-monoidal
functors out of the lifted framed tangles of dimension one in `ℝ^(k+1)`, the pointed maps between
the deloopings, to the space of objects of `X`, the level `(1, …, 1, 0)` of the delooping with
`k` ones. The last of the `k + 1` directions of `X` is complete and its morphisms are not assumed
invertible. The framing of the origin is the constant nullhomotopy.

Catalogue: qt-thm-w-std-anysize-tangle-hypothesis-dimension-one

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: the general E_k-monoidal case at n = 1: X, of any universe, is its k-fold delooping with base x (IsKMonoidal k 0: no last direction is groupoidal); obj(X) is its level (1,…,1,0); tangles lifted, uncompleted; monoidal functors are pointed maps of deloopings; framings: Gauss nullhomotopies to ℝ^k×0. -/
theorem tangle_hypothesis_dimension_one (k : ℕ) (hk : 1 ≤ k)
    (X : NUpleSimplicialSpace.{w} (k + 1)) (hX : IsKMonoidal k 0 X)
    (hd : AdmitsAdjoints k X)
    (ha : ∀ j : ℕ, k < j → j < k + 1 → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (Tang.empty 0 k 1) SSet.uliftFunctor.{w, 0}) X x
      (op fun i : Fin (k + 1) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌)
      (ULift.up (Tang.point 0 k 1))) :=
  sorry

end StandardForms.AnySize
