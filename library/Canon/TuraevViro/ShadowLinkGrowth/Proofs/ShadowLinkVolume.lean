/-
The hyperbolic volume of the complement of a fundamental shadow link.
-/
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.BallMaps
import Canon.Hyperbolic.Volume
import Canon.Lemmas.Hyperbolic.OctahedronVolume
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Topology.FundamentalShadowLink.VolumeLimit
import Canon.Lemmas.Topology.FundamentalShadowLink.VolumeRigidity
import Canon.Lemmas.Topology.OrbitMetric
import Canon.Lemmas.VolumeConjecture.SixjPhase

/-!
# The volume of a fundamental shadow link complement

With all parameters zero the block model is a complete hyperbolic structure on the complement of
the link made of `2g` regular ideal octahedra, and by rigidity no complete structure has less
volume.

## Main results

* `Hyperbolic.CompleteStructure.volume_eq_hausdorffVolume_of_locIsoOn`: the volume of a structure
  is the Hausdorff measure of every metric in which the projection is a local isometry.
* `FundamentalShadowLink.volume_compl_link`: the volume of the complement is `2g` times that of
  the regular ideal octahedron.
-/

noncomputable section

open Metric Set MeasureTheory Real
open Hyperbolic (deformedLinkVolume CompleteStructure)

namespace Hyperbolic.CompleteStructure

/-- The volume of a structure is the Hausdorff measure of every metric in which its projection
is a local isometry. -/
theorem volume_eq_hausdorffVolume_of_locIsoOn {Y : Type*} [TopologicalSpace Y]
    (S : CompleteStructure Y) (m : MetricSpace Y) (h : @KillingHopf.LocIsoOn Y m S.proj univ) :
    S.volume = @hausdorffVolume 3 Y m.toEMetricSpace := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.proj_isQuotientCoveringMap.disjoint
  have hinj : InjOn S.proj F := fun a ha b hb hab => by
    obtain ⟨γ, hγ, hγa⟩ := S.proj_eq_iff_exists_mem.1 hab
    have h1 : (⟨γ, hγ⟩ : S.Γ) = 1 :=
      (hF a).unique (by rw [← hγa] at hb; exact hb) (by rwa [one_smul])
    rw [← hγa, show γ = 1 from congrArg Subtype.val h1]
    rfl
  have hsurj : S.proj '' F = univ := eq_univ_of_forall fun y => by
    obtain ⟨p, rfl⟩ := S.proj_surj y
    obtain ⟨γ, hγ, -⟩ := hF p
    exact ⟨γ • p, hγ, S.proj_apply_of_mem γ.2 p⟩
  rw [S.volume_eq_hausdorffVolume_manifoldDist,
    @hausdorffVolume_eq_of_locally_isometric UpperHalfSpace Y _ _ _ _ S.metricSpace 3 S.proj
      (fun p => S.locIsoOn_proj p (mem_univ p)) F hFm hinj hsurj,
    @hausdorffVolume_eq_of_locally_isometric UpperHalfSpace Y _ _ _ _ m 3 S.proj
      (fun p => h p (mem_univ p)) F hFm hinj hsurj]

end Hyperbolic.CompleteStructure

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- With all parameters zero the cusps are the whole link. -/
theorem cusps_zero : deformedLinkVolume.cusps D.link 0 = D.link := by
  ext x
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, rfl⟩⟩

/-- No point of the punctured space of the parameters zero is on the link. -/
theorem notMem_link_of_punctured_zero (y : D.Punctured 0) : (y : D.Space) ∉ D.link :=
  fun h => y.2 ⟨h, rfl⟩

/-- The complement of the link as the punctured space of the parameters zero. -/
def complementHomeomorph : ↥D.linkᶜ ≃ₜ D.Punctured 0 :=
  Homeomorph.setCongr (congrArg compl D.cusps_zero.symm)

/-- **The volume of the complement of a fundamental shadow link** with `g` vertices is that of
`2g` regular ideal octahedra. -/
theorem volume_compl_link :
    Hyperbolic.volume ↥D.linkᶜ =
      ENNReal.ofReal (2 * g * UpperHalfSpace.volRegularIdealOctahedron) := by
  obtain ⟨B⟩ := D.eventually_nonempty_blockModel.self_of_nhds
  have hval : ∑ v, 2 * (B.tet v).volume = 2 * g * UpperHalfSpace.volRegularIdealOctahedron := by
    rw [B.sum_volume_eq_sixjTotal, UpperHalfSpace.volRegularIdealOctahedron_eq]
    simp only [Pi.zero_apply, mul_zero]
    rw [show (fun _ : Fin 6 => (0 : ℝ)) = 0 from rfl, VolumeConjecture.sixjTotal_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hval, ← B.metricVolume_metric]
  refine le_antisymm ?_ (le_iInf fun S => ?_)
  · have hsm : ∀ y : B.Space, Hyperbolic.ConeModel.HasSmoothChart B.Space y := fun y => by
      refine B.isConeManifold_space.1 y fun hy => ?_
      rw [B.singularSet_toSpace] at hy
      exact D.notMem_link_of_punctured_zero _ hy
    have : ConnectedSpace B.Space :=
      (D.complementHomeomorph.trans B.toSpace).surjective.connectedSpace
        (D.complementHomeomorph.trans B.toSpace).continuous
    obtain ⟨S, hS⟩ := Hyperbolic.KillingHopf.exists_completeStructure_of_hasSmoothChart B.Space hsm
    refine (iInf_le _ (S.transport (D.complementHomeomorph.trans B.toSpace))).trans_eq ?_
    rw [CompleteStructure.transport_volume,
      S.volume_eq_hausdorffVolume_of_locIsoOn inferInstance fun p _ => hS p]
    rfl
  · set T := S.transport D.complementHomeomorph.symm
    have : IsIsometricSMul T.Γ Hyperbolic.UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
    obtain ⟨m, htop, -, hcomplete, -, hloc⟩ := OrbitMetric.exists_metricSpace_of_homeomorph
      (G := T.Γ) (E := Hyperbolic.UpperHalfSpace)
      (hfin := fun c r => ((T.properlyDiscontinuous c r).preimage
        Subtype.val_injective.injOn).subset fun γ hγ => ⟨γ.2, hγ⟩)
      (fun γ p h => Subtype.ext (T.free γ γ.2 p h)) T.homeomorph
    have hcone : @Hyperbolic.IsConeManifold _ m {y | (y : D.Space) ∈ D.link}
        (deformedLinkVolume.angle D.link 0) := by
      refine ⟨fun y _ => ?_, fun y hy => absurd hy (D.notMem_link_of_punctured_zero y)⟩
      obtain ⟨p, rfl⟩ := T.proj_surj y
      obtain ⟨r, hr, hiso, himg⟩ := hloc p
      exact @Hyperbolic.ConeModel.HasSmoothChart.of_image_ball _ m T.proj p r hr hiso himg
    refine (D.eventually_metricVolume_le.self_of_nhds B m htop hcomplete hcone).trans_eq ?_
    rw [← CompleteStructure.transport_volume S D.complementHomeomorph.symm]
    exact (T.volume_eq_hausdorffVolume_of_locIsoOn m fun p _ => hloc p).symm

end FundamentalShadowLink
