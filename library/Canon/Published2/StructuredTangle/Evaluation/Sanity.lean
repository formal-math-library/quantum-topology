import Canon.HigherCat.PointedEvaluation.Sanity
import Canon.Published2.StructuredTangle.Empty.Sanity
import Canon.Published2.StructuredTangle.Evaluation
import Canon.Published2.StructuredTangle.Framed
import Canon.Tangle.Higher.Evaluation.Sanity

/-!
# Tests for the evaluation of pointed functors at the point with a structure

The value of a functor that is constant on the empty tangles is its value at the point, and for
framed tangles the evaluation is the evaluation at the origin of the library.
-/

namespace Published2.StructuredTangle.EvaluationSanity

open CategoryTheory HigherBord HigherCat HigherTangle Opposite Simplicial

variable {P : Type} [TopologicalSpace P] {k n : ℕ}
  {θ : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))}

/-- The underlying `k`-morphism of the value is the value of the functor at the point. -/
theorem evPoint_toCell (p : P) (hp : θ p = basePoint 0 k n) (C : NUpleSimplicialSpace.{0} (k + n))
    (x : C.Obj) : evPoint p hp C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt (empty θ) C x (op (cellIndex (k + n) k)) (point p hp) := by
  have h1 : evPoint p hp C x ≫ pointedMapSpace.forget _ C x =
      pointedMapSpace.forget (empty θ) C x ≫
        coherentNat.precomp (representable.desc (point p hp)) C :=
    pointedMapSpace.map_forget _ _ _ C x
  have h2 := coherentNat.precomp_evalAt (G := C) (representable.desc (point p hp))
    (op (cellIndex (k + n) k)) (ULift.up (𝟙 (cellIndex (k + n) k)))
  rw [HigherTangle.EvaluationSanity.desc_app_id] at h2
  rw [kEnd.toCell, ← Category.assoc, h1, Category.assoc, h2]
  rfl

/-- A functor `f` that is constant at `x` on the empty tangles goes to an endomorphism of `x` whose
underlying `k`-morphism is the value of `f` at the point. -/
theorem exists_evPoint_of_strict (p : P) (hp : θ p = basePoint 0 k n)
    (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) (f : space θ ⟶ C)
    (hf : empty θ ≫ f = NUpleSimplicialSpace.constAt (IntN (k + n)) x) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (empty θ) C x,
      v ≫ pointedMapSpace.forget (empty θ) C x = SSet.const (coherentNat.ofNatTrans f) ∧
        v ≫ evPoint p hp C x ≫ kEnd.toCell k C x =
          SSet.const ((f.app (op (cellIndex (k + n) k))).app (op ⦋0⦌) (point p hp)) := by
  obtain ⟨v, h1, h2⟩ := PointedEvaluationSanity.exists_point_evalAt_of_strict (empty θ) C x f hf
    (op (cellIndex (k + n) k)) (point p hp)
  exact ⟨v, h1, (congrArg (v ≫ ·) (evPoint_toCell p hp C x)).trans h2⟩

/-- For framed tangles it is the evaluation at the origin. -/
theorem evPoint_framedIso (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    pointedMapSpace.map (j := empty (pathStart 0 k n)) (i := Tang.empty 0 k n) (𝟙 _)
        (framedIso 0 k n).hom ((EmptySanity.empty_framedIso 0 k n).trans (Category.id_comp _).symm)
        C x ≫ evOrigin k n C x =
      evPoint (θ := pathStart 0 k n)
        ⟨ContinuousMap.const _ (basePoint 0 k n), Submodule.range_starProjection _⟩ rfl C x := by
  have h : representable.desc (Tang.point 0 k n) ≫ (framedIso 0 k n).hom =
      representable.desc (point (θ := pathStart 0 k n)
        ⟨ContinuousMap.const _ (basePoint 0 k n), Submodule.range_starProjection _⟩ rfl) := by
    ext m L f
    rfl
  refine (pointedMapSpace.map_comp _ _ _ _ _ _ _ _).trans ?_
  unfold evPoint
  congr 1

end Published2.StructuredTangle.EvaluationSanity
