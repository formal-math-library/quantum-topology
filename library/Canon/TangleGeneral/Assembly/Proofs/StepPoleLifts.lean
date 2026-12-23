import Canon.TangleGeneral.Assembly.Proofs.StepDiscsInstance
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parameters
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The poles of the band of caps

The boundary sphere of a cap is connected in positive dimension, so every point of the band is in
the component of the point at any chosen pole of the sphere over the same frame.

## Main definitions

* `TangleGeneral.bandPole y t`: the point of the band at the pole `y` over the frame `t`.
* `TangleGeneral.bandFrame k m`: the band projected to the frames.

## Main results

* `TangleGeneral.π₀_mk_bandPole`: every component meets a pole.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open TangleGeneral.Descent (singularSpace)
open TangleGeneral.Higher (CapSphere smoothFrameSet pairLabel)

noncomputable section

namespace TangleGeneral

variable {k m : ℕ}

/-- **The point of the band at a pole, over a frame.** -/
def bandPole (y : CapSphere (m + 1)) (t : (smoothFrameSet k (m + 1) : SSet.{0}) _⦋0⦌) :
    (capBandPart k (m + 1) : SSet.{0}) _⦋0⦌ :=
  let z : (capBand k (m + 1)) _⦋0⦌ :=
    ((TopCat.toSSetObj₀Equiv (X := TopCat.of (CapSphere (m + 1)))).symm y, t)
  (capBandIso k (m + 1)).hom.app (op ⦋0⦌) z

variable (k m) in
/-- The band projected to the frames. -/
abbrev bandFrame :
    (capBandPart k (m + 1) : SSet.{0}) ⟶ (smoothFrameSet k (m + 1) : SSet.{0}) :=
  SSet.Subcomplex.homOfLE
    (Glued.bandPart_le_discPart (Glued.cylinderEnd (levelStarts k (m + 1)))
      (capDiscIncl k (m + 1))) ≫ capDiscsProj k (m + 1)

/-- The band over spheres and frames projects to the frames. -/
theorem bandFrame_app (z : (capBand k (m + 1)) _⦋0⦌) :
    (bandFrame k m).app (op ⦋0⦌) ((capBandIso k (m + 1)).hom.app (op ⦋0⦌) z) = z.2 :=
  (NatTrans.comp_app_apply (capBandIso k (m + 1)).hom (bandFrame k m) (op ⦋0⦌) z).symm.trans
    (congrArg (fun (f : capBand k (m + 1) ⟶ (smoothFrameSet k (m + 1) : SSet.{0})) ↦
      f.app (op ⦋0⦌) z) (capBandIso_proj k (m + 1)))

/-- It projects to the frame. -/
theorem bandPole_proj (y : CapSphere (m + 1))
    (t : (smoothFrameSet k (m + 1) : SSet.{0}) _⦋0⦌) :
    (bandFrame k m).app (op ⦋0⦌) (bandPole y t) = t :=
  bandFrame_app _

/-- **Every component of the band meets a pole**, over the same frame. -/
theorem π₀_mk_bandPole (y : CapSphere (m + 1))
    (s : (capBandPart k (m + 1) : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (bandPole y ((bandFrame k m).app (op ⦋0⦌) s)) = SSet.π₀.mk s := by
  obtain ⟨z, rfl⟩ := (isIso_iff_bijective _).1
    (inferInstance : IsIso ((capBandIso k (m + 1)).hom.app (op ⦋0⦌))) |>.2 s
  rw [bandFrame_app]
  obtain ⟨w, t⟩ := z
  have : PathConnectedSpace (CapSphere (m + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos m)) 0 zero_le_one)
  have : Subsingleton (SSet.π₀ (singularSpace (CapSphere (m + 1)))) :=
    (TopCat.zerothHomotopyEquiv (X := TopCat.of (CapSphere (m + 1)))).symm.subsingleton
  have h := congrArg (SSet.mapπ₀
    (CartesianMonoidalCategory.lift (𝟙 (singularSpace (CapSphere (m + 1)))) (SSet.const t) ≫
      (capBandIso k (m + 1)).hom))
    (Subsingleton.elim (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv
      (X := TopCat.of (CapSphere (m + 1)))).symm y)) (SSet.π₀.mk w))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  have key : ∀ v : (singularSpace (CapSphere (m + 1))) _⦋0⦌,
      (CartesianMonoidalCategory.lift (𝟙 (singularSpace (CapSphere (m + 1))))
        (SSet.const t)).app (op ⦋0⦌) v = (v, t) := fun v ↦ by
    refine Prod.ext rfl ?_
    change (SSet.const (X := singularSpace (CapSphere (m + 1))) t).app (op ⦋0⦌) v = t
    exact ((ConcreteCategory.congr_hom (SSet.const_app _ (op ⦋0⦌)) v)).trans
      ((congrArg (fun g ↦ (smoothFrameSet k (m + 1) : SSet.{0}).map g t)
        (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans (Functor.map_id_apply _ _ _))
  rw [key, key] at h
  exact h

end TangleGeneral

end
