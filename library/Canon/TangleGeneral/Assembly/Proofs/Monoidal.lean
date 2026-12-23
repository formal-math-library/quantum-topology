import Canon.HigherCat.PointedEvaluation
import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Assembly.Proofs.CubeBoundary
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible

/-!
# The monoidal form of the tangle hypothesis from the pointed one

In a monoidal target the endomorphisms of the base in the dimension of the point are all the
morphisms of that dimension, the objects of the monoidal category.  So evaluation of monoidal
functors at the framed point is a weak equivalence when evaluation at the origin is one.

## Main results

* `TangleGeneral.evOrigin_comp_toCell`
* `TangleGeneral.isWeakEquivalence_evalAt_point_of_evOrigin`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle

noncomputable section

namespace TangleGeneral

/-- Evaluation at the origin followed by the underlying morphism is the value at the framed
point. -/
theorem evOrigin_comp_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    evOrigin k n C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt (Tang.empty 0 k n) C x (op (cellIndex (k + n) k))
        (Tang.point 0 k n) := by
  have hid : ((representable.desc (Tang.point 0 k n)).app (op (cellIndex (k + n) k))).app (op ⦋0⦌)
      (ULift.up (𝟙 (cellIndex (k + n) k))) = Tang.point 0 k n := by
    have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change ((Tang 0 k n).obj (op (cellIndex (k + n) k))).map
      ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
        (((Tang 0 k n).map (𝟙 (cellIndex (k + n) k)).op).app (op ⦋0⦌) (Tang.point 0 k n)) = _
    rw [h1]
    simp
  unfold evOrigin kEnd.toCell pointedMapSpace.evalAt
  have h2 := coherentNat.precomp_evalAt (G := C) (representable.desc (Tang.point 0 k n))
    (op (cellIndex (k + n) k)) (ULift.up (𝟙 (cellIndex (k + n) k)))
  rw [hid] at h2
  rw [← Category.assoc, pointedMapSpace.map_forget, Category.assoc]
  exact congrArg (fun t ↦ pointedMapSpace.forget (Tang.empty 0 k n) C x ≫ t) h2

/-- **Monoidal functors from pointed maps.** For a monoidal target, evaluation at the framed
point is a weak equivalence if evaluation at the origin is one. -/
theorem isWeakEquivalence_evalAt_point_of_evOrigin {n k : ℕ}
    {X : NUpleSimplicialSpace.{0} (k + n)} (hX : IsKMonoidal k 0 X) (x : X.Obj)
    (h : IsWeakEquivalence (evOrigin k n X x)) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 k n) X x
      (op fun i : Fin (k + n) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌) (Tang.point 0 k n)) := by
  have e := h.comp (CubeBoundary.isWeakEquivalence_toCell hX.1.2.1
    (fun S hS ↦ by
      obtain ⟨-, i, hik, hi⟩ := hS
      exact Free.isWeakEquivalence_toUnit_of_zero hX.1.1 hX.2 (Nat.le_add_right k n) S hik hi) x)
  rw [evOrigin_comp_toCell] at e
  exact e

end TangleGeneral
