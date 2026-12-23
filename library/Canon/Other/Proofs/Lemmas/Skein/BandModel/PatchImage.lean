import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Positive patches are open maps

A positive patch of a surface maps open sets to open sets.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A positive patch of a surface maps open sets to open sets. -/
theorem IsPositivePatch.isOpen_image (hE : finrank ℝ E = 2) {f : Plane → F} {s t : Set Plane}
    (hf : IsPositivePatch o s f) (hs : IsOpen s) (ht : IsOpen t) (hts : t ⊆ s) :
    IsOpen (f '' t) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨W, φ, -, hxW, -, -, hφ, -, -, hWφ⟩ := exists_cell o hE (f p) univ_mem
  have hpt : f p ∈ φ.target := hWφ ⟨hxW, hf.mapsTo (hts hp)⟩
  set g := φ.symm ∘ f
  have hps : s ∈ 𝓝 p := hs.mem_nhds (hts hp)
  have hpre : f ⁻¹' φ.target ∈ 𝓝 p :=
    (hf.smooth.contMDiffAt hps).continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hpt)
  have hg : ContDiffAt ℝ ∞ g p :=
    (hφ.contDiffOn_symm_comp hf).contDiffAt (inter_mem hps hpre)
  let A : Plane ≃L[ℝ] Plane := (LinearMap.equivOfDetNeZero (fderiv ℝ g p).toLinearMap
    (hφ.det_symm_comp_pos hf hs (hts hp) hpt).ne').toContinuousLinearEquiv
  have hA : HasStrictFDerivAt g (A : Plane →L[ℝ] Plane) p := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ g p from ContinuousLinearMap.ext fun _ => rfl]
    exact ContDiffAt.hasStrictFDerivAt hg (by simp)
  have hmem : φ.source ∩ φ ⁻¹' (f '' t) ∈ 𝓝 (g p) := by
    refine mem_of_superset ?_ (fun y hy => hy)
    rw [← hA.map_nhds_eq_of_equiv, mem_map]
    refine mem_of_superset (inter_mem (ht.mem_nhds hp) hpre) fun q hq => ⟨φ.map_target hq.2, ?_⟩
    exact ⟨q, hq.1, (φ.right_inv hq.2).symm⟩
  have hp' : φ (g p) = f p := φ.right_inv hpt
  rw [← hp', ← φ.map_nhds_eq (show g p ∈ φ.source from φ.map_target hpt)]
  exact mem_map.2 (mem_of_superset hmem fun y hy => hy.2)

end Canon.Skein.BandModel
