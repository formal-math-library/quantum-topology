import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Plane charts at a point of a surface

An interior point of a surface is the centre of a smooth open embedding of the plane with
injective differentials, whose image can be put in any given neighbourhood of the point.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Function

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A smooth open embedding of the plane with injective differentials which takes the origin
to `v`. -/
structure IsPlaneChartAt (I : ModelWithCorners ℝ E H) (e : ℂ → S) (v : S) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding e
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ e
  injective_mfderiv : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I e z)
  apply_zero : e 0 = v

/-- Every interior point of a surface has a plane chart in a given neighbourhood. -/
theorem exists_isPlaneChartAt [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ S] (v : S) (hv : I.IsInteriorPoint v)
    {O : Set S} (hO : O ∈ 𝓝 v) : ∃ e : ℂ → S, IsPlaneChartAt I e v ∧ range e ⊆ O := by
  have hfr : Module.finrank ℝ ℂ = Module.finrank ℝ E := by
    rw [hE, Complex.finrank_real_complex]
  let L : ℂ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hfr
  set φ := extChartAt I v with hφ
  have hsymm : ContinuousAt φ.symm (φ v) := continuousAt_extChartAt_symm v
  have hN : ∀ᶠ z in 𝓝 (0 : ℂ), φ v + L z ∈ interior φ.target ∧ φ.symm (φ v + L z) ∈ O := by
    have ht : Filter.Tendsto (fun z : ℂ => φ v + L z) (𝓝 0) (𝓝 (φ v)) := by
      simpa using (continuous_const.add L.continuous).tendsto (0 : ℂ) (f := fun z => φ v + L z)
    have hφv : φ.symm (φ v) = v := φ.left_inv (mem_extChartAt_source v)
    exact ht.eventually
      ((isOpen_interior.eventually_mem (I.isInteriorPoint_iff.1 hv)).and
        (hsymm.preimage_mem_nhds (by rw [hφv]; exact hO)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hN
  set u : ℂ → ℂ := ⇑(OpenPartialHomeomorph.univBall (0 : ℂ) r) with hu
  have hur : ∀ z, u z ∈ ball (0 : ℂ) r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hgood : ∀ z, φ v + L (u z) ∈ interior φ.target ∧ φ.symm (φ v + L (u z)) ∈ O := fun z =>
    hball (mem_ball.1 (hur z))
  set g : ℂ → E := fun z => φ v + L (u z) with hg
  have hgd : ContDiff ℝ ∞ g :=
    contDiff_const.add (L.contDiff.comp OpenPartialHomeomorph.contDiff_univBall)
  set e : ℂ → S := fun z => φ.symm (g z) with he
  have hesm : ContMDiff 𝓘(ℝ, ℂ) I ∞ e :=
    (contMDiffOn_extChartAt_symm v).comp_contMDiff hgd.contMDiff fun z => interior_subset
        (hgood z).1
  have hsrc : ∀ z, e z ∈ φ.source := fun z => φ.map_target (interior_subset (hgood z).1)
  have hright : ∀ z, φ (e z) = g z := fun z => φ.right_inv (interior_subset (hgood z).1)
  have hgi : Injective g := fun a b hab =>
    (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp)
      (L.injective (add_left_cancel hab))
  have hei : Injective e := fun a b hab => hgi (by rw [← hright, ← hright, hab])
  refine ⟨e, ⟨?_, hesm, fun z => ?_, ?_⟩, range_subset_iff.2 fun z => (hgood z).2⟩
  · refine .of_continuous_injective_isOpenMap hesm.continuous hei fun V hV => ?_
    have hgV : IsOpen (g '' V) := by
      rw [show g = (fun w => φ v + w) ∘ L ∘ u from rfl, image_comp, image_comp]
      refine (isOpenMap_add_left _) _ (L.toHomeomorph.isOpenMap _ ?_)
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).isOpen_image_of_subset_source hV (by simp)
    have heq : e '' V = φ.source ∩ φ ⁻¹' (g '' V) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hsrc z, z, hz, (hright z).symm⟩
      · rintro ⟨hx, z, hz, hzx⟩
        exact ⟨z, hz, by rw [he]; dsimp only; rw [hzx, φ.left_inv hx]⟩
    rw [heq]
    exact (continuousOn_extChartAt v).isOpen_inter_preimage (isOpen_extChartAt_source v) hgV
  · have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ (e z) :=
      mdifferentiableAt_extChartAt (by simpa [hφ, extChartAt_source] using hsrc z)
    have hcomp := mfderiv_comp z hφd (hesm.mdifferentiableAt (by simp))
    rw [show (φ : S → E) ∘ e = g from funext hright, mfderiv_eq_fderiv] at hcomp
    set u' := (OpenPartialHomeomorph.univBall (0 : ℂ) r).symm
    have hud : DifferentiableAt ℝ u z :=
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).differentiable (by simp) z
    have hsd : DifferentiableAt ℝ u' (u z) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
        (isOpen_ball.mem_nhds (hur z))).differentiableAt (by simp)
    have hid : (fderiv ℝ u' (u z)).comp (fderiv ℝ u z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z hsd hud, show u' ∘ u = id from funext fun w =>
        (OpenPartialHomeomorph.univBall (0 : ℂ) r).left_inv (by simp), fderiv_id]
    have hgf : fderiv ℝ g z = (L : ℂ →L[ℝ] E).comp (fderiv ℝ u z) := by
      rw [hg, fderiv_const_add]
      exact (L.hasFDerivAt.comp z hud.hasFDerivAt).fderiv
    intro a b hab
    have h1 : fderiv ℝ g z a = fderiv ℝ g z b := by
      rw [hcomp]
      exact congrArg (mfderiv I 𝓘(ℝ, E) φ (e z)) hab
    rw [hgf] at h1
    have h2 : fderiv ℝ u z a = fderiv ℝ u z b := L.injective h1
    exact (DFunLike.congr_fun hid a).symm.trans
      ((congrArg (fderiv ℝ u' (u z)) h2).trans (DFunLike.congr_fun hid b))
  · show φ.symm (φ v + L (u 0)) = v
    rw [hu, OpenPartialHomeomorph.univBall_apply_zero, map_zero, add_zero]
    exact φ.left_inv (mem_extChartAt_source v)

end Canon.Skein

end
