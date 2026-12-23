/-
The Chern–Simons class of a gauge and a domain moved by a Möbius transformation.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance

/-!
# The class of moved data

The Chern–Simons class does not change when a gauge and a domain are moved by a Möbius
transformation.

## Main results

* `VolumeConjecture.Expansion.chernSimonsIntegral_moved`
* `VolumeConjecture.Expansion.chernSimonsClass_moved`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- **Moving a gauge and a domain by a Möbius transformation keeps the Chern–Simons integral.** -/
theorem chernSimonsIntegral_moved {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2}) (B : SL(2, ℂ)) {F : Set UpperHalfSpace}
    (hF : NullMeasurableSet F volume) :
    chernSimonsIntegral (fun q => B * g (moebius B⁻¹ q)) (moebius B '' F) =
      chernSimonsIntegral g F := by
  have hF' : NullMeasurableSet (moebius B '' F) volume := by
    have h := hF.preimage (measurePreserving_isometryEquiv (moebius B).symm).quasiMeasurePreserving
    rwa [show ((moebius B).symm : UpperHalfSpace → UpperHalfSpace) ⁻¹' F = moebius B '' F from
      ((moebius B).toEquiv.image_eq_preimage_symm F).symm] at h
  rw [chernSimonsIntegral, chernSimonsIntegral]
  show ∫ x in coords '' (moebius B '' F), _ = ∫ x in coords '' F, _
  rw [setIntegral_image_coords _ hF', setIntegral_image_coords _ hF,
    (measurePreserving_isometryEquiv (moebius B)).setIntegral_image_emb
      (moebius B).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hd : ∀ x : UpperHalfSpace, DifferentiableAt ℝ (gaugeEntries g) (coords x) := fun x =>
    (hg.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (coords x).2 from x.t_pos))).differentiableAt (by simp)
  beta_reduce
  rw [hyperbolicDensity_chernSimonsDensity_moebius (g := g)
      (h := fun q => B * g (moebius B⁻¹ q)) B⁻¹ B (hd _)
    (Eventually.of_forall fun q => rfl), map_inv, IsometryEquiv.inv_apply_self]

/-- **The class of a moved gauge on a moved domain is the class.** -/
theorem chernSimonsClass_moved {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2}) (B : SL(2, ℂ)) {F : Set UpperHalfSpace}
    (hF : NullMeasurableSet F volume) :
    chernSimonsClass (fun q => B * g (moebius B⁻¹ q)) (moebius B '' F) =
      chernSimonsClass g F := by
  rw [chernSimonsClass, chernSimonsClass, chernSimonsIntegral_moved hg B hF]

end VolumeConjecture.Expansion

end
