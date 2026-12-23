import Canon.StandardForms.AnySize.TangleFunctorCategory.Statements
import Canon.StandardForms.AnySize.TangleFunctors.Proofs.LargeTargets

/-!
# The tangle hypothesis for categories of functors, for targets of any size: proof

The proof of `StandardForms.AnySize.tangle_hypothesis_functor_category`.
-/

universe w

open HigherCat

namespace StandardForms.AnySize

/-- **The tangle hypothesis as an equivalence of `(∞, k)`-categories, for targets of any size.**

Route: departs from the source.  Lurie deduces Theorem 4.4.4 through Remark 4.4.6 from Theorem
4.4.7, and that from the cobordism hypothesis with singularities (Theorem 4.3.11) in higher
categories of correspondences; none of these is used, and the size of the target is not discussed.

* Evaluation at the point (`isWeakEquivalence_liftedMonoidalFun_evalPoint`): for a target in the
  universe of the tangles this is `FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalPoint`.
* The functors form an `∞`-groupoid (`isEssentiallyConstant_liftedMonoidalFun`): for a target in the
  universe of the tangles this is
  `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun`.

Both pass to all universes, because every small part of a target lies in a small target, which has
the adjoints of the large one (`exists_liftedPiece_pointedDiagram`), and the functors use only a
small part of the target at a time (`exists_liftedPiece_support`). -/
theorem tangle_hypothesis_functor_category_proved (m k : ℕ)
    (C : NUpleSimplicialSpace.{w} (m + k)) (hC : IsKMonoidal m 0 C) (hA : HasAdjoints C)
    (x : C.Obj) :
    IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram C x)) ∧
      (0 < m ∨ IsEssentiallyConstant C →
        IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram C x))) :=
  ⟨isWeakEquivalence_liftedMonoidalFun_evalPoint hC hA x,
    isEssentiallyConstant_liftedMonoidalFun hC hA x⟩

end StandardForms.AnySize
