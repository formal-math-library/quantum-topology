import Canon.TangleGeneral.Higher.Proofs.Birth.HalveStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NarrowAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep

/-!
# Deformations reached from the squeeze of the new leg

A deformation of data is reached from another when deformations joined end to end lead from the end
of the latter to it.  Each deformation which starts at the end of a reached one is reached.  So the
new leg is built deformation by deformation from the squeeze on the new middle of the part at the
births: squeezing again, halving, narrowing and contracting across the axis keep it reached, and
a reached deformation which ends on a slot at the starts of the long boxes gives the leg there.

## Main definitions

* `TangleGeneral.Higher.SimplexData.Stage.IsReached`: reached from a deformation.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.step`: one more deformation.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.squeezeAgain`, `halve`, `narrowAgain`,
  `acrossAgain`: those of the part at the births.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeRegion)
open TangleGeneral.Values (shape)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

namespace SimplexData.Stage

variable {X : SSet.{0}} {S : SimplexData X}

/-- **Reached from a deformation**: joined end to end from its end by deformations. -/
def IsReached (f₀ f : S.Stage) : Prop :=
  ∃ (c : ℕ) (Ψ : Fin (c + 1) → S.Stage), Ψ (Fin.last c) = f ∧
    (∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (f₀.deform (fun _ ↦ 1) D) = S.toSimplex ((Ψ 0).deform (fun _ ↦ 0) D)) ∧
    ∀ (i : Fin c) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Ψ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Ψ i.succ).deform (fun _ ↦ 0) D)

namespace IsReached

variable {f₀ f g : S.Stage}

/-- A deformation from the end is reached. -/
theorem of_start
    (hjoin : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (f₀.deform (fun _ ↦ 1) D) = S.toSimplex (f.deform (fun _ ↦ 0) D)) :
    IsReached f₀ f :=
  ⟨0, fun _ ↦ f, rfl, hjoin, fun i ↦ i.elim0⟩

variable (hf : IsReached f₀ f)
include hf

/-- **One more deformation.** -/
theorem step
    (hjoin : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (f.deform (fun _ ↦ 1) D) = S.toSimplex (g.deform (fun _ ↦ 0) D)) :
    IsReached f₀ g := by
  obtain ⟨c, Ψ, rfl, h₀, hj⟩ := hf
  refine ⟨c + 1, Fin.snoc Ψ g, Fin.snoc_last .., fun L D ↦ ?_, fun i ↦ ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact h₀ L D
  · refine Fin.lastCases (fun L D ↦ ?_) (fun i L D ↦ ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hjoin L D
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hj i L D

end IsReached

end SimplexData.Stage

section Again

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hZ : IsBirthSubpart π p Q B Z) {S : SimplexData (Z : SSet)} (hn : 1 ≤ n) {f₀ last : S.Stage}
  (hlast : SimplexData.Stage.IsReached f₀ last)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
include hlast

/-- **Squeezing again keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.squeezeAgain :
    SimplexData.Stage.IsReached f₀ (squeezeAgainStage hB hZ S hn last hform) :=
  (hlast.step (g := innerAgainStage hB hZ S hn last)
    fun _ D ↦ (toSimplex_innerAgainStage_zero hB hZ S hn last D).symm).step
      fun _ D ↦ (toSimplex_squeezeAgainStage_zero hB hZ S hn last hform D).symm

omit hform in
/-- **So does halving the intervals after it.** -/
theorem SimplexData.Stage.IsReached.halve :
    SimplexData.Stage.IsReached f₀ ((halveStage S hB hn hZ).after last) :=
  hlast.step fun _ D ↦ ((halveStage S hB hn hZ).toSimplex_after_zero last
    (fun _ E ↦ toSimplex_halveStage_zero S hB hn hZ E) D).symm

/-- **So does narrowing the rows after it.** -/
theorem SimplexData.Stage.IsReached.narrowAgain (C : NarrowChoice (stageEnd S last) p) :
    SimplexData.Stage.IsReached f₀
      (narrowAgainStage S last hB hn hZ.le (fun h ↦ hZ.mem_of_points h) hform C) :=
  hlast.step fun _ D ↦ (toSimplex_narrowAgainStage_zero S last hB hn hZ.le
    (fun h ↦ hZ.mem_of_points h) hform C D).symm

include hB in
/-- **So does the contraction across the axis after squeezing again.** -/
theorem SimplexData.Stage.IsReached.acrossAgain
    (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
        (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
    (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      MissesVertical p ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
        (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      acrossImage (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
        (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss w z ∈ Z.obj L) :
    SimplexData.Stage.IsReached f₀ (acrossAgainStage hZ S hn last hform hcut hmiss hmem) :=
  (SimplexData.Stage.IsReached.squeezeAgain hB hZ hn hlast hform).step
    fun _ D ↦ (toSimplex_acrossAgainStage_zero hB hZ S hn last hform hcut hmiss hmem D).symm

end Again

end TangleGeneral.Higher

end
