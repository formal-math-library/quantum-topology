import Canon.FurtherTheorems.TangleHypothesis.Proofs.Constancy
import Canon.FurtherTheorems.TangleHypothesis.Proofs.EvalPoint
import Canon.StandardForms.AnySize.TangleFunctors.Proofs.PointedPieces

/-!
# The tangle hypothesis for categories of functors, from small targets to all targets

The monoidal functors from the framed tangles to a target of any universe are decided on the small
pieces of the target, which are targets in the universe of the tangles.  There the tangle hypothesis
says that they form an `∞`-groupoid, and that evaluation at the point is an equivalence.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_liftedMonoidalFun_evalPoint`
* `StandardForms.AnySize.isEssentiallyConstant_liftedMonoidalFun`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

namespace StandardForms.AnySize

variable {m k : ℕ} {X : NUpleSimplicialSpace.{w} (m + k)}

/-- The levels of a pointed diagram are Kan complexes when those of the space are. -/
theorem kanComplex_pointedDiagram (hX : IsKMonoidal m 0 X) (x : X.Obj)
    (d : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((pointedDiagram X x).obj d) := by
  obtain ⟨j, K⟩ := d
  fin_cases j
  exacts [kanComplex_tensorUnit, hX.1.2.1 K.unop]

/-- **Evaluation at the point is a weak equivalence** from the space of monoidal functors out of the
framed tangles to the space of objects of the target, for targets of any universe. -/
theorem isWeakEquivalence_liftedMonoidalFun_evalPoint (hX : IsKMonoidal m 0 X)
    (hA : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)) :=
  isWeakEquivalence_evalAt_of_liftedPieces _ (kanComplex_pointedDiagram hX x) _ _ fun T _ => by
    obtain ⟨Z, z, hT, hZ, hj, -⟩ := exists_liftedPiece_pointedDiagram hX x T
    exact ⟨_, hT, kanComplex_pointedDiagram hZ z,
      FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalPoint m k Z hZ
        (fun j h₀ h => hj j (hA j h₀ h)) z⟩

/-- **The monoidal functors out of the framed tangles form an `∞`-groupoid**, for targets of any
universe and in codimension zero when the target is an `∞`-groupoid. -/
theorem isEssentiallyConstant_liftedMonoidalFun (hX : IsKMonoidal m 0 X) (hA : HasAdjoints X)
    (x : X.Obj) (h : 0 < m ∨ IsEssentiallyConstant X) :
    IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram X x)) :=
  isEssentiallyConstant_coherentHom_of_liftedPieces _ (kanComplex_pointedDiagram hX x) fun T _ => by
    obtain ⟨Z, z, hT, hZ, hj, hc⟩ := exists_liftedPiece_pointedDiagram hX x T
    exact ⟨_, hT, kanComplex_pointedDiagram hZ z,
      FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun hZ
        (fun j h₀ h => hj j (hA j h₀ h)) z (h.imp_right hc)⟩

end StandardForms.AnySize
