import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Moved
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.MovedBack
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks

/-!
# The classes of pushed tangles

The members of a family pushed along a shift are the shifted members and their marks are carried
by the differentials.  So a pushed tangle lies in a meet of slope classes exactly when the shift
brings the marked points into these classes, and the inverse shift is allowed on it for classes
exactly when the tangle is in their meet.

## Main results

* `TangleGeneral.Higher.IsShift.mem_slopeMeet_shiftLabelled_iff`: **meets of pushed tangles.**
* `TangleGeneral.Higher.IsShift.forall_isShearAllowed_shiftBack_iff`: **the inverse shift.**
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {c : Fin (k + n)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (K.unop i).len)
    L.unop.len}
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len → ℝ}

namespace IsShift

variable (hW : IsShift σ.I c.castSucc W)
include hW

/-- The members of a pushed family are the shifted members. -/
theorem union_shiftLabelled (s : ExtSimplex L.unop.len) :
    (simplexMembers (hW.shiftLabelled (markTwistAction k n)) s).base.union =
      changeTimes (shiftPoint c.castSucc W s) '' (simplexMembers σ s).base.union := by
  refine Set.ext fun e ↦ (hW.mem_union_shiftLabelled _).trans ⟨fun h ↦ ⟨_, h, ?_⟩, ?_⟩
  · exact Prod.ext rfl (hW.shiftPoint_shiftPoint_shiftBack s e.2)
  · rintro ⟨e, he, rfl⟩
    have h : ((changeTimes (shiftPoint c.castSucc W s) e).1, shiftPoint c.castSucc
        (shiftBack c.castSucc W) s (changeTimes (shiftPoint c.castSucc W s) e).2) = e :=
      Prod.ext rfl (hW.shiftPoint_shiftBack s e.2)
    exact mem_of_eq_of_mem h he

/-- Their marks are carried by the differentials. -/
theorem exists_label_shiftLabelled (s : ExtSimplex L.unop.len)
    (e : Canon.Bordism.Ambient (k + (n + 1)))
    (z : Labels.PathSpace (markProj π (Mark k n)))
    (hz : (simplexMembers σ s).label e = some z) : ∃ z',
      (simplexMembers (hW.shiftLabelled (markTwistAction k n)) s).label
          (changeTimes (shiftPoint c.castSucc W s) e) = some z' ∧
        z'.1.1.2 = z.1.1.2.pushMatrix (coordShearMatrix c (shiftCovector W s e.2)) := by
  have h : ((changeTimes (shiftPoint c.castSucc W s) e).1,
      shiftPoint c.castSucc (shiftBack c.castSucc W) s
        (changeTimes (shiftPoint c.castSucc W s) e).2) = e :=
    Prod.ext rfl (hW.shiftPoint_shiftBack s e.2)
  have hl := hW.label_shiftLabelled (markTwistAction k n) s
    (changeTimes (shiftPoint c.castSucc W s) e)
  refine ⟨_, hl.trans (congrArg (Option.map _)
    ((congrArg (simplexMembers σ s).label h).trans hz)), ?_⟩
  show Mark.pushMatrix (k := k) (n := n) (timesMatrix (shiftMaps c.castSucc W s _ 0)) z.1.1.2 = _
  rw [timesMatrix_shiftMaps_zero]
  exact congrArg (fun y ↦ z.1.1.2.pushMatrix (coordShearMatrix c (shiftCovector W s y)))
    (congrArg Prod.snd h)

/-- **A pushed tangle is in a meet of slope classes** exactly when the shift brings the marked
points into the classes. -/
theorem mem_slopeMeet_shiftLabelled_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} :
    (markedSub (slopeMeet k n g j v) π).Mem (K := K) (l := L)
        (hW.shiftLabelled (markTwistAction k n)) ↔
      ∀ s e z, (simplexMembers σ s).label e = some z → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector W s e.2) (simplexMembers σ s).base.union e
          z.1.1.2 :=
  hW.mem_markedSub_slopeMeet_iff σ _ hW.union_shiftLabelled hW.exists_label_shiftLabelled

/-- **The inverse shift is allowed on the pushed tangle** exactly when the tangle is in the
meet. -/
theorem forall_isShearAllowed_shiftBack_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} :
    (∀ s, IsShearAllowed g j v c (hW.shiftLabelled (markTwistAction k n)) s
        (shiftBack c.castSucc W)) ↔
      (markedSub (slopeMeet k n g j v) π).Mem (K := K) (l := L) σ :=
  ⟨fun h ↦ (hW.forall_isShearGood_shiftBack_iff σ _ hW.union_shiftLabelled
      hW.exists_label_shiftLabelled).1 fun s ↦ (h s).good,
    fun h s ↦ ⟨fun y ↦ hW.isShift_shiftBack.slope y s,
      fun i i' y ↦ hW.isShift_shiftBack.near_wall i i' y s, hW.isShift_shiftBack.bounded s,
      (hW.forall_isShearGood_shiftBack_iff σ _ hW.union_shiftLabelled
        hW.exists_label_shiftLabelled).2 h s⟩⟩

end IsShift

end TangleGeneral.Higher
