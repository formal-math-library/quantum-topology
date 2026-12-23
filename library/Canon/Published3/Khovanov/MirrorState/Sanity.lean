/-
Tests for the enhanced states of the mirror image of a link diagram.
-/
import Canon.Khovanov.LabelAt
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.Torsion.Mirror
import Canon.Published3.Khovanov.MirrorState

/-!
# Tests for `Published3.Khovanov.mirrorState`

* The smoothings and the labels are reversed, at every crossing and at every point.
* Height and degree are subtracted from the number of crossings.
* The matrix of the Khovanov differential of the mirror image is, up to the signs of its rows and
  columns, the transpose of the matrix of the diagram.
* The unknot without crossings: the label `1` becomes `x`.
-/

namespace Published3.Khovanov.MirrorStateSanity

open Diagram KhovanovB LinkPoly

/-- An enhanced state goes to the one that `KhovanovB.mirrorState` gives. -/
theorem mirrorState_eq (D : PD) (x : EnhancedState D) :
    Published3.Khovanov.mirrorState D x = KhovanovB.mirrorState x := by
  refine congrArg (EnhancedState.mk _) (funext fun C => ?_)
  obtain ⟨C, rfl⟩ := (mirrorCircle D x.state).surjective C
  rcases C with ⟨d, hd⟩ | l
  · have h : (.inl ⟨d, hd⟩ : D.Circle x.state) = D.dartCircle x.state d :=
      congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff x.state d).2 hd).symm)
    exact congrArg (fun C => !x.label C) h
  · rfl

/-- Every crossing gets the other smoothing. -/
theorem state_mirrorState (D : PD) (x : EnhancedState D) (c : D.Crossing) :
    (Published3.Khovanov.mirrorState D x).state c = !x.state c :=
  rfl

/-- Every point of the diagram lies on a circle that gets the other label. -/
theorem labelAt_mirrorState (D : PD) (x : EnhancedState D)
    (p : (Fin D.numCrossings × ZMod 4) ⊕ Fin D.loops) :
    (Published3.Khovanov.mirrorState D x).labelAt p = !x.labelAt p := by
  rw [mirrorState_eq]
  rcases p with d | l
  · exact mirrorState_label_dartCircle x d
  · rfl

/-- The height is subtracted from the number of crossings. -/
theorem height_mirrorState (D : PD) (x : EnhancedState D) :
    (Published3.Khovanov.mirrorState D x).height = D.numCrossings - x.height := by
  rw [mirrorState_eq, KhovanovB.height_mirrorState]

/-- The degree is subtracted from the number of crossings. -/
theorem qDegree_mirrorState (D : PD) (x : EnhancedState D) :
    (Published3.Khovanov.mirrorState D x).qDegree = D.numCrossings - x.qDegree := by
  rw [mirrorState_eq, KhovanovB.qDegree_mirrorState]

/-- Up to a sign for every state of the diagram, the matrix of the Khovanov differential of the
mirror image is the transpose of the matrix of the diagram. -/
theorem exists_incidence_mirrorState (D : PD) : ∃ σ : D.State → ℤ, (∀ s, σ s = 1 ∨ σ s = -1) ∧
    ∀ x y : EnhancedState D, incidence D.mirror (Published3.Khovanov.mirrorState D y)
      (Published3.Khovanov.mirrorState D x) = σ x.state * σ y.state * incidence D x y := by
  refine ⟨mirrorSign, fun s => mul_self_eq_one_iff.1 (mirrorSign_mul_self s), fun x y => ?_⟩
  rw [mirrorState_eq, mirrorState_eq,
    KhovanovB.incidence_mirrorState (isMergeSplit_of_isPlanar D.isPlanar)]

/-- The unknot without crossings has one circle.  Its label `1` becomes `x`. -/
theorem mirrorState_unknot :
    Published3.Khovanov.mirrorState (HomflyExample.loops 1) ⟨fun _ => false, fun _ => false⟩ =
      ⟨fun _ => true, fun _ => true⟩ := by
  decide

end Published3.Khovanov.MirrorStateSanity
