import Canon.StandardForms.AnySize.TangleFunctors.Proofs.LargeTargets
import Canon.StandardForms.AnySize.TangleFunctors.Statements

/-!
# Monoidal functors out of framed tangles form an infinity-groupoid: proof

The proof of `StandardForms.AnySize.tangle_functors_groupoid`.
-/

universe w

open HigherCat

namespace StandardForms.AnySize

/-- **The tangle hypothesis for the category of monoidal functors, for targets of any size.**

Route: departs from the source, which deduces Theorem 4.4.4 through Remark 4.4.6 from Theorem 4.4.7,
and that from the cobordism hypothesis with singularities (Theorem 4.3.11) in higher categories of
correspondences; none of these is used.  For a target in the universe of the tangles, that
evaluation at the point is an equivalence of spaces is
`FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalPoint`, from the freeness of the framed tangles
among pointed targets, and that the functors form an `∞`-groupoid is
`FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun`, from the adjoints of the tangles.
The source says nothing of the size of the target.  Here every small part of a target of any
universe lies in a small target, which has the adjoints of the large one
(`exists_liftedPiece_pointedDiagram`), and these small targets decide both claims
(`isWeakEquivalence_evalAt_of_liftedPieces`, `isEssentiallyConstant_coherentHom_of_liftedPieces`).
The adjoints of the `m`-morphisms are not used as such: for `0 < m` and `0 < k` they are among the
adjoints below the top dimension. -/
theorem tangle_functors_groupoid_proved (m k : ℕ)
    (X : NUpleSimplicialSpace.{w} (m + k)) (hX : IsKMonoidal m 0 X) (_hd : AdmitsAdjoints m X)
    (ha : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)) ∧
      ((m = 0 → IsEssentiallyConstant X) →
        IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram X x))) :=
  ⟨isWeakEquivalence_liftedMonoidalFun_evalPoint hX ha x, fun h =>
    isEssentiallyConstant_liftedMonoidalFun hX ha x (m.eq_zero_or_pos.symm.imp_right h)⟩

end StandardForms.AnySize
