import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Positive plane charts of an oriented surface

A plane chart parametrises an open piece of the interior of an oriented surface by an open convex
set of the plane, preserving orientations. Every point, on the boundary too, has small simply
connected neighbourhoods that contain the target of such a chart. Between two plane charts the
change of coordinates has positive Jacobian determinant.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- The signed area spanned by two vectors of the plane. -/
def area (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The determinant of a linear map of the plane is the area spanned by the images of the two unit
vectors. -/
theorem det_eq_area (A : Plane →ₗ[ℝ] Plane) :
    LinearMap.det A = area (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, area]
  ring

/-- Preserving the standard orientation of the plane means having positive Jacobian
determinant. -/
theorem preservesOrientationAt_standard_iff {g : Plane → Plane} {p : Plane} :
    PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) g p ↔
      0 < LinearMap.det (fderiv ℝ g p).toLinearMap := by
  rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv]
  exact preservesOrientation_self_iff_det_pos _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A plane chart: a positive diffeomorphism from an open convex set of the plane onto an open set
of the interior of the surface. -/
structure IsPlaneChart (o : ManifoldOrientation I F) (φ : OpenPartialHomeomorph Plane F) : Prop
    where
  convex_source : Convex ℝ φ.source
  smooth : ContMDiffOn (𝓡 2) I ∞ φ φ.source
  smooth_symm : ContMDiffOn I (𝓡 2) ∞ φ.symm φ.target
  target_subset : φ.target ⊆ I.interior F
  positive : ∀ p ∈ φ.source, PreservesOrientationAt (standardOrientation 2) o φ p

variable {o : ManifoldOrientation I F} {φ ψ : OpenPartialHomeomorph Plane F}

/-- A plane chart is a positive patch on its source. -/
theorem IsPlaneChart.isPositivePatch (hφ : IsPlaneChart o φ) : IsPositivePatch o φ.source φ :=
  ⟨hφ.smooth, φ.injOn, fun _ hp => hφ.target_subset (φ.map_source hp), hφ.positive⟩

/-- A positive patch composed with an injective smooth map of positive Jacobian into its region
is a positive patch. -/
theorem IsPositivePatch.comp {f : Plane → F} {t : Set Plane} (hf : IsPositivePatch o t f)
    (ht : IsOpen t) {g : Plane → Plane} {s : Set Plane} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (hmaps : MapsTo g s t) (hinj : InjOn g s)
    (hdet : ∀ p ∈ s, 0 < LinearMap.det (fderiv ℝ g p).toLinearMap) :
    IsPositivePatch o s (f ∘ g) := by
  refine ⟨hf.smooth.comp hg.contMDiffOn hmaps, hf.injOn.comp hinj hmaps,
    fun p hp => hf.mapsTo (hmaps hp), fun p hp => ?_⟩
  exact (hf.positive _ (hmaps hp)).comp (preservesOrientationAt_standard_iff.2 (hdet p hp))
    ((hf.smooth.contMDiffAt (ht.mem_nhds (hmaps hp))).mdifferentiableAt (by simp))
    ((hg.contMDiffOn.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp))

/-- A positive patch read in a plane chart is smooth. -/
theorem IsPlaneChart.contDiffOn_symm_comp (hφ : IsPlaneChart o φ) {f : Plane → F} {s : Set Plane}
    (hf : IsPositivePatch o s f) : ContDiffOn ℝ ∞ (φ.symm ∘ f) (s ∩ f ⁻¹' φ.target) :=
  contMDiffOn_iff_contDiffOn.1
    (hφ.smooth_symm.comp (hf.smooth.mono inter_subset_left) inter_subset_right)

/-- A positive patch read in a plane chart has positive Jacobian determinant. -/
theorem IsPlaneChart.det_symm_comp_pos (hφ : IsPlaneChart o φ) {f : Plane → F} {s : Set Plane}
    (hf : IsPositivePatch o s f) (hs : IsOpen s) {p : Plane} (hp : p ∈ s) (hp' : f p ∈ φ.target) :
    0 < LinearMap.det (fderiv ℝ (φ.symm ∘ f) p).toLinearMap := by
  have hfc : ContMDiffAt (𝓡 2) I ∞ f p := hf.smooth.contMDiffAt (hs.mem_nhds hp)
  have hφd : MDifferentiableAt I (𝓡 2) φ.symm (f p) :=
    (hφ.smooth_symm.contMDiffAt (φ.open_target.mem_nhds hp')).mdifferentiableAt (by simp)
  refine preservesOrientationAt_standard_iff.1 ?_
  have hev : φ ∘ (φ.symm ∘ f) =ᶠ[𝓝 p] f :=
    mem_of_superset (hfc.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hp'))
      fun q hq => φ.right_inv hq
  exact PreservesOrientationAt.of_comp_left (hφ.positive _ (φ.map_target hp'))
    ((hf.positive p hp).congr hev)
    ((hφ.smooth.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hp'))).mdifferentiableAt
      (by simp))
    (hφd.comp p (hfc.mdifferentiableAt (by simp)))

variable (o) in
/-- Every point has an arbitrarily small simply connected open neighbourhood containing the
target of a non-empty plane chart. -/
theorem exists_cell (hE : finrank ℝ E = 2) (x : F) {O : Set F} (hO : O ∈ 𝓝 x) :
    ∃ (W : Set F) (φ : OpenPartialHomeomorph Plane F), IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧
      IsSimplyConnected W ∧ IsPlaneChart o φ ∧ φ.target ⊆ W ∧ φ.source.Nonempty ∧
        W ∩ I.interior F ⊆ φ.target := by
  set e := extChartAt I x with he
  have h₁ : e.symm ⁻¹' O ∩ e.target ∈ 𝓝[range I] (e x) := by
    refine inter_mem ?_ (extChartAt_target_mem_nhdsWithin x)
    exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [extChartAt_to_inv x]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h₁
  set S := Metric.ball (e x) r ∩ range I with hS
  have hxS : e x ∈ S :=
    ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  have hS' : ∀ y ∈ S, y ∈ e.target ∧ e.symm y ∈ O := fun y hy => ⟨(hball hy).2, (hball hy).1⟩
  have : ContractibleSpace S := ((convex_ball _ _).inter I.convex_range).contractibleSpace
      ⟨e x, hxS⟩
  set W := e.source ∩ e ⁻¹' Metric.ball (e x) r with hWdef
  have hmem : ∀ y ∈ W, e y ∈ S := fun y hy =>
    ⟨hy.2, extChartAt_target_subset_range x (e.map_source hy.1)⟩
  have hinv : ∀ y ∈ S, e.symm y ∈ W := fun y hy =>
    ⟨e.map_target (hS' y hy).1, by rw [mem_preimage, e.right_inv (hS' y hy).1]; exact hy.1⟩
  let ψ : W ≃ₜ S :=
    { toFun := fun y => ⟨e y, hmem y y.2⟩
      invFun := fun y => ⟨e.symm y, hinv y y.2⟩
      left_inv := fun y => Subtype.ext (e.left_inv y.2.1)
      right_inv := fun y => Subtype.ext (e.right_inv (hS' y y.2).1)
      continuous_toFun := ((continuousOn_extChartAt x).comp_continuous continuous_subtype_val
        fun y => y.2.1).subtype_mk _
      continuous_invFun := ((continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val
        fun y => (hS' y y.2).1).subtype_mk _ }
  have hWO : W ⊆ O := fun y hy => by
    have h := (hS' _ (hmem y hy)).2
    rwa [e.left_inv hy.1] at h
  -- the chart on the part over the interior of the model
  set C := Metric.ball (e x) r ∩ interior (range I) with hC
  have hCS : C ⊆ S := inter_subset_inter_right _ interior_subset
  have hCo : IsOpen C := Metric.isOpen_ball.inter isOpen_interior
  obtain ⟨y₀, hy₀⟩ : C.Nonempty := by
    have hc : e x ∈ closure (interior (range I)) := by
      rw [I.convex_range.closure_interior_eq_closure_of_nonempty_interior I.nonempty_interior]
      exact subset_closure hxS.2
    exact (mem_closure_iff.1 hc _ Metric.isOpen_ball (Metric.mem_ball_self hr))
  obtain ⟨L₀⟩ : Nonempty (Plane ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hE])
  have hsm : ∀ L : Plane ≃L[ℝ] E, ContMDiffOn (𝓡 2) I ∞ (e.symm ∘ L) (L ⁻¹' C) := fun L =>
    (contMDiffOn_extChartAt_symm x).comp L.contDiff.contMDiff.contMDiffOn
      fun p hp => (hS' _ (hCS hp)).1
  let chart : (Plane ≃L[ℝ] E) → OpenPartialHomeomorph Plane F := fun L =>
    { toFun := e.symm ∘ L
      invFun := L.symm ∘ e
      source := L ⁻¹' C
      target := e.source ∩ e ⁻¹' C
      map_source' := fun p hp => ⟨e.map_target (hS' _ (hCS hp)).1, by
        show e (e.symm (L p)) ∈ C
        rwa [e.right_inv (hS' _ (hCS hp)).1]⟩
      map_target' := fun y hy => by
        show L (L.symm (e y)) ∈ C
        rw [L.apply_symm_apply]
        exact hy.2
      left_inv' := fun p hp => by
        show L.symm (e (e.symm (L p))) = p
        rw [e.right_inv (hS' _ (hCS hp)).1, L.symm_apply_apply]
      right_inv' := fun y hy => by
        show e.symm (L (L.symm (e y))) = y
        rw [L.apply_symm_apply, e.left_inv hy.1]
      open_source := hCo.preimage L.continuous
      open_target := isOpen_extChartAt_preimage' x hCo
      continuousOn_toFun := (hsm L).continuousOn
      continuousOn_invFun :=
        L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt x).mono inter_subset_left) }
  have hsymm : ∀ L : Plane ≃L[ℝ] E, ContMDiffOn I (𝓡 2) ∞ (chart L).symm (chart L).target := fun L
      =>
    L.symm.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (x := x)).mono fun y hy => by
        rw [← extChartAt_source I]; exact hy.1)
  have hconv : ∀ L : Plane ≃L[ℝ] E, Convex ℝ (L ⁻¹' C) := fun L =>
    ((convex_ball _ _).inter I.convex_range.interior).linear_preimage L.toLinearEquiv.toLinearMap
  have hbij : ∀ L : Plane ≃L[ℝ] E, ∀ p ∈ L ⁻¹' C, Bijective (differential (𝓡 2) I (chart L) p) := by
    intro L p hp
    have hd := ((hsm L).contMDiffAt ((hCo.preimage L.continuous).mem_nhds hp)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd' := ((hsymm L).contMDiffAt ((chart L).open_target.mem_nhds
      ((chart L).map_source hp))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hid : (differential I (𝓡 2) (chart L).symm (chart L p)).comp
        (differential (𝓡 2) I (chart L) p) = ContinuousLinearMap.id ℝ Plane := by
      rw [← differential_comp hd' hd]
      have hev : (chart L).symm ∘ chart L =ᶠ[𝓝 p] id :=
        mem_of_superset ((chart L).open_source.mem_nhds hp) fun q hq => (chart L).left_inv hq
      rw [differential, hev.mfderiv_eq]
      exact mfderiv_id
    have hinj : Injective (differential (𝓡 2) I (chart L) p) := fun u v h => by
      have hu := congrArg (fun A : Plane →L[ℝ] Plane => A u) hid
      have hv := congrArg (fun A : Plane →L[ℝ] Plane => A v) hid
      simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq]
        at hu hv
      rw [← hu, ← hv, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (𝓡 2) I (chart L) p).toLinearMap) (by simp [hE])).1 hinj⟩
  -- one of two mirror images is positive at one point, hence everywhere
  let R : Plane ≃L[ℝ] Plane :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
  obtain ⟨L, hL⟩ : ∃ L : Plane ≃L[ℝ] E,
      PreservesOrientationAt (standardOrientation 2) o (chart L) (L.symm y₀) := by
    rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o)
      (hbij L₀ (L₀.symm y₀) (by simpa using hy₀)) with h | h
    · exact ⟨L₀, h⟩
    · refine ⟨R.trans L₀, ?_⟩
      have hRdet : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2) R
          ((R.trans L₀).symm y₀) := by
        refine (preservesOrientationAt_or_neg (o := standardOrientation 2)
          (o' := standardOrientation 2) ?_).resolve_left fun hh => ?_
        · rw [differential, mfderiv_eq_fderiv, R.fderiv]
          exact R.bijective
        · have hd := preservesOrientationAt_standard_iff.1 hh
          rw [R.fderiv, det_eq_area] at hd
          norm_num [R, area] at hd
      have hp : R ((R.trans L₀).symm y₀) = L₀.symm y₀ := by simp
      have h' := (preservesOrientationAt_neg_left_iff (f := chart L₀)).2 h
      rw [← hp] at h'
      exact (h'.comp hRdet
        (((hsm L₀).contMDiffAt ((hCo.preimage L₀.continuous).mem_nhds
          (by simpa [hp] using hy₀))).mdifferentiableAt (by simp))
        R.differentiableAt.mdifferentiableAt : _)
  refine ⟨W, chart L, isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, hWO,
    ψ.toHomotopyEquiv.simplyConnectedSpace,
    ⟨hconv L, hsm L, hsymm L, fun y hy => ?_, fun p hp => ?_⟩,
    fun y hy => ⟨hy.1, hy.2.1⟩, ⟨L.symm y₀, by simpa [chart] using hy₀⟩, fun y hy => ?_⟩
  · have hyx : y ∈ (chartAt H x).source := by rw [← extChartAt_source I]; exact hy.1
    refine (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hyx).2
      (mem_interior_iff_mem_nhds.2 (mem_of_superset (hCo.mem_nhds hy.2) fun z hz => ?_))
    exact (hS' z (hCS hz)).1
  · exact hL.of_isPreconnected (hconv L).isPreconnected
      (fun q hq => ((hsm L).contMDiffAt ((hCo.preimage L.continuous).mem_nhds hq)).of_le (by simp))
      (hbij L) (by simpa [chart] using hy₀) hp
  · have hyx : y ∈ (chartAt H x).source := by rw [← extChartAt_source I]; exact hy.1.1
    exact ⟨hy.1.1, hy.1.2, interior_mono (extChartAt_target_subset_range x)
      ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hyx).1 hy.2)⟩

end Canon.Skein.BandModel
