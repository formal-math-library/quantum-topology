/-
The translations of three-space as a framing of the sphere off the pole.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling
import Canon.RozanskyWitten.Proofs.RWKKT.Links.SphereEnd
import Canon.RozanskyWitten.Proofs.RWKKT.Propagators.Round

/-!
# The translations of three-space

The translations, read by the inverse stereographic projection, are a framing of the sphere
standard at the pole, and their Pontryagin number is zero.

## Main results

* `ConjectureProofs.FramingDefect.isStandardAtInfinity_roundFraming`.
* `ConjectureProofs.FramingDefect.isAsymptoticFramingNumber_roundFraming`.
-/

open Set Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConjectureProofs.FramingDefect

open Manifold Knot
open RWKKT (sphereEnd)
open RWKKT.Propagators (roundFraming roundFraming_stereoInv)
open Manifold.PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The translations are standard at the pole. -/
theorem isStandardAtInfinity_roundFraming :
    IsStandardAtInfinity (sphereOrientation 3) sphereEnd 1 roundFraming :=
  RWKKT.Propagators.isPropagator_roundPropagator.1

/-- **The number of the translations is zero.** -/
theorem isAsymptoticFramingNumber_roundFraming :
    IsAsymptoticFramingNumber (sphereOrientation 3) sphereEnd 1 roundFraming 0 := by
  have hs := isStandardAtInfinity_roundFraming
  obtain ⟨τ', hfill, hF, hfr⟩ :=
    Manifold.IsStandardAtInfinity.exists_isFilledFraming_capFrame hs (ρ := 1 / 2) (by norm_num)
      (by norm_num)
  obtain ⟨q, hq⟩ := exists_isFramingNumber hF hfr
  have hpole : sphereEnd 0 = spherePole := by
    rw [sphereEnd, if_pos rfl]
    rfl
  refine ⟨hs, 1 / 2, capFrame (1 / 2), sphereEnd, stereoInv, roundFraming, τ', τ', q, q,
    by norm_num, by norm_num, hs.1, fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Filter.Eventually.of_forall fun y => contMDiff_stereoInv y)
      (mfderiv_stereoInv_bijective x),
    stereoInv_injective, by rw [range_stereoInv_eq_compl_pole, hpole],
    fun w hw _ => by rw [sphereEnd, if_neg hw], roundFraming_stereoInv, hfill, hfill, hq, hq,
    (sub_self q).symm⟩

end ConjectureProofs.FramingDefect

end
