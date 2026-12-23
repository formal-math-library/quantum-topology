import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FigureEightFlattening
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripGaugeZero

/-!
# The integral of a deformed gauge at the complete structure

At the parameter zero the integral of every deformed gauge over every fundamental domain of the
figure-eight group has real part a multiple of `π²`: the figure-eight knot complement has the
value zero of the Chern–Simons invariant.

## Main results

* `WRT.FigureEightAsymptotics.IsStripGauge.chernSimonsIntegral_mem_periodGroup`
-/

noncomputable section

open MeasureTheory
open scoped Real MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic
open VolumeConjecture.Expansion
open Canon.IdealTetrahedron (vecDet)

/-- **The value at the complete structure**: the integral of a deformed gauge at zero over a
fundamental domain of the group has real part a multiple of `π²`. -/
theorem IsStripGauge.chernSimonsIntegral_mem_periodGroup {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain complementGroup F) {U W : ℂ} {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : IsStripGauge 0 U W g) : chernSimonsIntegral g F ∈ periodGroup := by
  obtain ⟨S, hS, hvol⟩ := exists_completeStructure_complementGroup
  have hori : S.IsOriented := hS.le.trans complementGroup_le_orientationPreserving
  have h := chernSimonsClass_eq_of_idealGluing hori hvol FourOne.isMatched FourOne.isGauge
    (by rw [hS, otherGroup_complementGroup, FourOne.group_gluing]) FourOne.isVertexOrder
    (w := orderedVertices FourOne.gluing FourOne.ord)
    (l := fun t => FourOne.edgeLog (orderedVertices FourOne.gluing FourOne.ord t))
    (F := FourOne.flattening)
    (fun t k => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩) FourOne.mulVec_orderedVertices
    FourOne.exp_two_mul_edgeLog FourOne.facePairs_edgeLog
    (fun t => (FourOne.logParam_flattening t).1) (fun t => (FourOne.logParam_flattening t).2)
    (hg.isGauge hS isCuspSystem_complementGroup) (hS ▸ hF)
  rw [FourOne.sum_rogersTerm, chernSimonsClass] at h
  simp only [Complex.re_ofReal_mul, Complex.I_re, mul_zero, neg_zero, AddCircle.coe_zero] at h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  refine mem_periodGroup.2 ⟨-k, ?_⟩
  rw [zsmul_eq_mul] at hk
  push_cast
  linarith

end WRT.FigureEightAsymptotics

end
