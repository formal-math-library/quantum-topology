import Canon.TangleGeneral.Free.Proofs.Completion.Contractible
import Canon.TangleGeneral.Free.Proofs.Freeness.Adjoints
import Canon.TangleGeneral.Free.Proofs.Freeness.Arrows
import Canon.TangleGeneral.Free.Proofs.Freeness.Descent
import Canon.TangleGeneral.Free.Proofs.Freeness.Exhaustion
import Canon.TangleGeneral.Free.Proofs.Freeness.SameUniverse
import Canon.TangleGeneral.Free.Proofs.Freeness.UliftPointed

/-!
# The framed tangles are free in every universe

The framed tangles are small, so a lifting problem for evaluation at the framed point, with values
in a monoidal target of a large universe, lies in a small subdiagram.  That lies in a small one
onto which countable diagrams retract; the latter inherits what is asked of a target for tangles
and is the lift of a target in the universe of the tangles, where the tangle hypothesis applies.

## Main results

* `TangleGeneral.isWeakEquivalence_evalAt_point_ulift_of_le`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherTangle CartesianMonoidalCategory

noncomputable section

namespace TangleGeneral

open Freeness

/-- **The framed tangles are free on the framed point**: for every monoidal target in any universe
with adjoints for the morphisms from degree `k` on, and every object of it, evaluation at the framed
point is a weak equivalence on pointed maps out of the lifted tangles. -/
theorem isWeakEquivalence_evalAt_point_ulift_of_le (n k : ℕ) (X : NUpleSimplicialSpace.{u} (k + n))
    (hX : IsKMonoidal k 0 X) (hA : ∀ j, k ≤ j → j < k + n → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{u, 0}) X x
      (op (cellIndex (k + n) k)) (ULift.up (Tang.point 0 k n))) := by
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K ↦ hX.1.2.1 K.unop
  have hsmall : ∀ B : NUpleSimplicialSpace.{0} (k + n),
      IsSmallDiagram (B ⋙ SSet.uliftFunctor.{u, 0}) := fun B K m ↦
    small_map (Equiv.ulift.{u, 0} : ULift.{u} ((B.obj K).obj m) ≃ _)
  refine isWeakEquivalence_evalAt_of_subDiagrams _ (hsmall _) (hsmall _) hK x _ _ fun T hT ↦ ?_
  obtain ⟨Y, hTY, hYs, hY⟩ := exists_small_retractsCountable T hT
  obtain ⟨Z, ⟨e⟩, hZ, hZ0⟩ := exists_isTangleTarget_iso_ulift (k := k) hYs.isSmallDiagram
    (hY.isNFoldSegal hK hX.1.1) (fun S ↦ hY.kanComplex hK (op S))
    (fun i hi ↦ hY.satisfiesCSS hK hX.1.1 (hX.1.2.2.1 i ((Nat.zero_add k).symm ▸ hi)))
    (fun j hj hjN ↦ hY.admitsAdjoints (hA j hj hjN))
    fun S _ hi ↦ hY.isWeakEquivalence_toUnit hK _ (by
      obtain ⟨i, hik, hi⟩ := hi
      exact Free.isWeakEquivalence_toUnit_of_zero hX.1.1 hX.2 (Nat.le_add_right k n) S hik hi)
  refine ⟨Y, hTY, hY.kanComplex hK, fun y ↦ ?_⟩
  have he : NUpleSimplicialSpace.objMap e.hom (NUpleSimplicialSpace.objMap e.inv y) = y :=
    ConcreteCategory.congr_hom (congr_app (congr_app e.inv_hom_id _) _) y
  rw [← he]
  exact isWeakEquivalence_evalAt_of_iso _ e _ _ _
    (isWeakEquivalence_evalAt_uliftFunctor _ Z
      (NUpleSimplicialSpace.objMap e.inv y).down _ _
      (isWeakEquivalence_evalAt_point_of_isTangleTarget hZ
        (fun S h ↦ hZ0 S h.1 h.2) _))

end TangleGeneral
