import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.GrowthRate
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.MirrorComplement

/-!
# Kashaev's volume conjecture: the growth rate suffices, and so does that of the mirror image

The conclusion of `VolumeConjecture.kashaevVolumeConjecture` holds for a hyperbolic knot as soon as
Kashaev's invariants grow at the rate given by the volume, which is positive.  The growth rate and
the volume are the same for the mirror image.

## Main results

* `KashaevVolumeConjecture.conclusion_of_kashaevConjectureFor`: the growth rate suffices.
* `KashaevVolumeConjecture.kashaevConjectureFor_sphereMirror_iff`: mirror images.
-/

open scoped Manifold Real
open Filter Metric Topology
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture

variable {K : SphereKnot}

/-- The volume of a hyperbolic knot is positive. -/
theorem toReal_volume_pos (hK : K.IsHyperbolic) :
    0 < (Hyperbolic.volume ↥K.complement).toReal := by
  obtain ⟨S, -, hS⟩ := hK
  rw [Hyperbolic.toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)]
  obtain ⟨r, hr, h⟩ := Hyperbolic.exists_ball_disjoint_of_free S.free S.properlyDiscontinuous
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  have hb : 0 < S.volume := (isOpen_ball.measure_pos MeasureTheory.volume
    ⟨_, mem_ball_self hr⟩).trans_le (le_iSup₂_of_le _ ⟨measurableSet_ball, h⟩ le_rfl)
  exact ENNReal.toReal_pos hb.ne' hS.ne

/-- For a hyperbolic knot the growth rate gives the whole conclusion of Kashaev's conjecture: the
limit is positive, so that the invariants do not vanish for large `N`. -/
theorem conclusion_of_kashaevConjectureFor (hK : K.IsHyperbolic)
    (h : ColoredJones.KashaevConjectureFor K) :
    (∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  rw [kashaevConjectureFor_iff_tendsto] at h
  refine ⟨(h.eventually_const_lt (toReal_volume_pos hK)).mono fun N hN h0 => ?_, h⟩
  simp [h0] at hN

/-- Kashaev's invariants of the mirror image have the same absolute values. -/
theorem norm_ofLink_sphereMirror (K : SphereKnot) {N : ℕ} (hN : N ≠ 0) :
    ‖Kashaev.ofLink K.sphereMirror N‖ = ‖Kashaev.ofLink K N‖ := by
  obtain ⟨K₀, hK₀⟩ := K.exists_isotopic_toSphere
  have h : K.sphereMirror.IsotopicB K₀.mirror.toSphere := by
    rw [Knot.Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
    exact hK₀.mapDiffeo _
  rw [norm_ofLink _ hN, norm_ofLink _ hN, ← kashaevValue_of_isotopicB h,
    ← kashaevValue_of_isotopicB hK₀, kashaevValue_mirror, RCLike.norm_conj]

/-- **Mirror images.**  Kashaev's conjecture holds for the mirror image of a knot exactly when it
holds for the knot. -/
theorem kashaevConjectureFor_sphereMirror_iff :
    ColoredJones.KashaevConjectureFor K.sphereMirror ↔ ColoredJones.KashaevConjectureFor K := by
  have hvol : Hyperbolic.volume ↥K.sphereMirror.complement = Hyperbolic.volume ↥K.complement :=
    (Hyperbolic.CompleteStructure.iInf_volume_congr
      (nonempty_homeomorph_complement_sphereMirror K).some).symm
  rw [kashaevConjectureFor_iff_tendsto, kashaevConjectureFor_iff_tendsto, hvol]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N h0
  rw [norm_ofLink_sphereMirror K h0]

end KashaevVolumeConjecture
