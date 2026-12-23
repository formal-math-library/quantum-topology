import Canon.TangleGeneral.DimensionOne.Proofs.AlignedUnits

/-!
# Configurations over signed turns as lifts with a sign

A configuration over signed turns is the lift, with its sign, of one over the turns.  So what
holds at both lifts of every configuration over aligned turns holds over aligned signed turns.

## Main results

* `TangleGeneral.DimensionOne.exists_signLift_app_eq`: every vertex is a lift with a constant sign.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open TangleGeneral.Generation
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- **Every vertex over signed turns is a lift with a constant sign.** -/
theorem exists_signLift_app_eq {r k : ℕ} {Q : SSet.{0}}
    (π : Q ⟶ (smoothTurnSet r k : SSet.{0}))
    (a : (pullback (forgetSign r k) π : SSet.{0}) _⦋0⦌) :
    ∃ b, (signLift π b).app _ ((pullback.snd (forgetSign r k) π).app _ a) = a := by
  obtain ⟨b, hb⟩ := exists_withSign_eq r k ((pullback.fst (forgetSign r k) π).app _ a)
  refine ⟨b, SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)⟩
  · simp only [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    congr 1
    rw [← NatTrans.comp_app_apply (signLift π b), pullback.lift_fst, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply _ π, ← pullback.condition, NatTrans.comp_app_apply, hb]
  · simp only [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    congr 1
    rw [← NatTrans.comp_app_apply (signLift π b), pullback.lift_snd]
    rfl

end TangleGeneral.DimensionOne
