import Canon.TangleGeneral.Assembly.Proofs.StepPoleConfigurations
import Canon.TangleGeneral.Assembly.Proofs.StepPoleLifts
import Canon.TangleGeneral.Higher.Proofs.Pairs.RoundShear

/-!
# Every component of the band has a pole over a round frame

Every component of the frames has a sheared family with a round start, and the sphere is
connected, so every component of the band of caps meets the chosen pole over such a frame, whose
configurations lift to the parameters of pairs with constant paths.

## Main results

* `TangleGeneral.exists_bandPole_round`: **poles over round frames meet every component.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
open TangleGeneral.Higher (CapSphere smoothFrameSet rowFrameSet shearedFrames smoothPoint)
open TangleGeneral.Values (IsRoundStart)

noncomputable section

namespace TangleGeneral

variable {c m : ℕ}

/-- **Poles over round frames meet every component of the band**, the frames being sheared. -/
theorem exists_bandPole_round (y : CapSphere (m + 1))
    (s : (capBandPart (c + 1) (m + 1) : SSet.{0}) _⦋0⦌) :
    ∃ r : (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk (bandPole y ((shearedFrames 0).app (op ⦋0⦌) r)) = SSet.π₀.mk s ∧
        ∃ e, IsRoundStart (smoothPoint ((shearedFrames 0).app (op ⦋0⦌) r) (extPoint 0)) e := by
  obtain ⟨r, hr, he⟩ :=
    Values.exists_isRoundStart_shearedFrames_mk_eq ((bandFrame (c + 1) m).app (op ⦋0⦌) s)
  refine ⟨r, Eq.trans ?_ (π₀_mk_bandPole y s), ?_⟩
  swap
  · rwa [Subsingleton.elim (extPoint 0) ⟨Pi.single 0 1, by simp⟩]
  let w : (Descent.singularSpace (CapSphere (m + 1))) _⦋0⦌ :=
    (TopCat.toSSetObj₀Equiv (X := TopCat.of (CapSphere (m + 1)))).symm y
  have key : ∀ t, (lift (SSet.const w) (𝟙 (smoothFrameSet (c + 1) (m + 1) : SSet.{0})) ≫
      (capBandIso (c + 1) (m + 1)).hom).app (op ⦋0⦌) t = bandPole y t := fun t ↦ by
    rw [NatTrans.comp_app_apply, bandPole]
    refine congrArg _ (Prod.ext ?_ rfl)
    change (SSet.const (X := (smoothFrameSet (c + 1) (m + 1) : SSet.{0})) w).app (op ⦋0⦌) t = w
    exact HigherCat.const_app_vertex w t
  rw [← key, ← key]
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hr).trans (SSet.mapπ₀_mk _ _))

end TangleGeneral

end
