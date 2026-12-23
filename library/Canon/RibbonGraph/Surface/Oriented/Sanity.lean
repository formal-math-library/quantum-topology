/-
Tests for the oriented surface of an oriented atlas.
-/
import Canon.RibbonGraph.Surface.Oriented
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Cylinder.CircleSurface
import Canon.FactorizationHomology.Manifold
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Manifold.Orientation.Euclidean

/-!
# Tests for `RibbonGraphB.orientedSurface`

The oriented surface of a surface `M` with an oriented atlas is `M` as a smooth manifold: the
bijection to `M` is a diffeomorphism. It has no boundary. Its orientation is the one for which
the charts of `M` preserve orientation, and a chart followed by a reflection reverses it. A map of
surfaces preserves these orientations at a point where it is differentiable exactly when the
determinant of its differential there is positive, so the embeddings of surfaces with positive
determinant are the oriented embeddings. A finitary manifold gives a finitary surface.

The plane and the cylinder over the circle `ℝ/ℤ`, which needs two charts, are examples: the
covering of the cylinder by the plane preserves orientation and the reflection of the cylinder
in its middle circle does not.
-/

namespace RibbonGraphB

namespace orientedSurface

open scoped Manifold ContDiff Topology

universe u v

variable (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The oriented surface of `M` has no boundary: its model is the whole Euclidean plane. -/
theorem range_corners : Set.range (orientedSurface.{u} M).corners = Set.univ := by
  change Set.range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv) = Set.univ
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  simp

/-- The bijection from the points of the oriented surface of `M` to `M` is smooth. -/
theorem contMDiff_down :
    ContMDiff (orientedSurface.{u} M).corners 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : orientedSurface.{u} M => ULift.down (α := M) y) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  have hrange : Set.range (orientedSurface.{u} M).corners = Set.univ := by
    change Set.range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simp
  rw [hrange, contDiffWithinAt_univ]
  have hev : (extChartAt 𝓘(ℝ, ℝ × ℝ) (ULift.down (α := M) x) ∘
      (fun y : orientedSurface.{u} M => ULift.down (α := M) y) ∘
      (extChartAt (orientedSurface.{u} M).corners x).symm) =ᶠ[𝓝 (extChartAt
        (orientedSurface.{u} M).corners x x)] planeEquiv.symm := by
    have hopen : IsOpen (planeEquiv.symm ⁻¹' (chartAt (ℝ × ℝ) x.down).target) :=
      (chartAt (ℝ × ℝ) x.down).open_target.preimage planeEquiv.symm.continuous
    have hmem : extChartAt (orientedSurface.{u} M).corners x x ∈
        planeEquiv.symm ⁻¹' (chartAt (ℝ × ℝ) x.down).target := by
      change planeEquiv.symm (planeEquiv (chartAt (ℝ × ℝ) x.down x.down)) ∈
        (chartAt (ℝ × ℝ) x.down).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (chartAt (ℝ × ℝ) x.down).map_source (mem_chart_source _ _)
    filter_upwards [hopen.mem_nhds hmem] with p hp
    change chartAt (ℝ × ℝ) x.down ((chartAt (ℝ × ℝ) x.down).symm (planeEquiv.symm p)) = _
    exact (chartAt (ℝ × ℝ) x.down).right_inv hp
  exact planeEquiv.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev

/-- The inverse of the bijection from the points of the oriented surface of `M` to `M` is
smooth. -/
theorem contMDiff_of_down_eq (f : M → orientedSurface.{u} M)
    (hf : ∀ p, ULift.down (α := M) (f p) = p) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} M).corners ∞ f := by
  have hcont : Continuous f :=
    (continuous_uliftUp (X := M)).congr fun p => (ULift.ext _ _ (hf p)).symm
  intro p
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  have hev : (extChartAt (orientedSurface.{u} M).corners (f p) ∘ f ∘
      (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ × ℝ) p p)] planeEquiv := by
    have hmem : extChartAt 𝓘(ℝ, ℝ × ℝ) p p ∈ (chartAt (ℝ × ℝ) p).target := by
      change chartAt (ℝ × ℝ) p p ∈ (chartAt (ℝ × ℝ) p).target
      exact (chartAt (ℝ × ℝ) p).map_source (mem_chart_source _ _)
    filter_upwards [(chartAt (ℝ × ℝ) p).open_target.mem_nhds hmem] with q hq
    change planeEquiv (chartAt (ℝ × ℝ) (ULift.down (α := M) (f p))
      (ULift.down (α := M) (f ((chartAt (ℝ × ℝ) p).symm q)))) = _
    rw [hf, hf, (chartAt (ℝ × ℝ) p).right_inv hq]
  exact planeEquiv.contDiff.contDiffAt.congr_of_eventuallyEq hev

/-- The linear reflection `(a, b) ↦ (-a, b)` of the plane. -/
noncomputable def mirror : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The reflection of the plane has determinant `-1`, also when the plane is read as the
Euclidean plane. -/
theorem det_mirror : LinearMap.det ((planeEquiv.symm.trans (mirror.trans planeEquiv)).toLinearEquiv :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  have h : ((planeEquiv.symm.trans (mirror.trans planeEquiv)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (planeEquiv.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((mirror : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∘ₗ
          (planeEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ) := by
    ext v
    simp
  rw [h, LinearMap.det_conj]
  have h2 := det_plane (mirror : ℝ × ℝ →L[ℝ] ℝ × ℝ)
  rw [ContinuousLinearMap.det] at h2
  rw [h2]
  simp [mirror]

variable {M}

omit [T2Space M] [ParacompactSpace M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The charts of the oriented surface of `M` are the charts of `M`. -/
theorem mem_atlas_lift {e : OpenPartialHomeomorph M (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) M) :
    Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e ∈
      (liftChartedSpace.{u} M).atlas :=
  ⟨e, he, rfl⟩

/-- The charts of `M` preserve orientation, from the oriented surface of `M` to the Euclidean
plane with its standard orientation. -/
theorem preservesAt_chart {e : OpenPartialHomeomorph M (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) M)
    (x : orientedSurface.{u} M) (hx : ULift.down (α := M) x ∈ e.source) :
    (orientedSurface.{u} M).orientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (fun y : orientedSurface.{u} M =>
        !₂[(e (ULift.down (α := M) y)).1, (e (ULift.down (α := M) y)).2]) x := by
  let _ := liftChartedSpace.{u} M
  have := isManifold_lift.{u} M ∞
  have := isOrientedAtlas_lift.{u} M
  have : IsManifold 𝓘(ℝ, ℝ × ℝ) 1 (ULift.{u} M) := IsManifold.of_le (n := ∞) (by simp)
  have hfun : (fun y : orientedSurface.{u} M =>
      !₂[(e (ULift.down (α := M) y)).1, (e (ULift.down (α := M) y)).2]) =
      fun y : ULift.{u} M =>
        planeEquiv ((Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e) y) := by
    funext y
    ext i
    fin_cases i <;> rfl
  rw [hfun]
  exact preservesAt_chart_of_isOrientedAtlas planeEquiv (mem_atlas_lift he)
    (x := x) ⟨Set.mem_univ _, hx⟩ rfl

/-- A chart of `M` followed by the reflection `(a, b) ↦ (-a, b)` reverses orientation, from the
oriented surface of `M` to the Euclidean plane with its standard orientation. -/
theorem preservesAt_neg_mirror_chart {e : OpenPartialHomeomorph M (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) M) (x : orientedSurface.{u} M)
    (hx : ULift.down (α := M) x ∈ e.source) :
    (orientedSurface.{u} M).orientation.PreservesAt (-Manifold.Orientation.euclidean 2)
      (fun y : orientedSurface.{u} M =>
        !₂[-(e (ULift.down (α := M) y)).1, (e (ULift.down (α := M) y)).2]) x := by
  let _ := liftChartedSpace.{u} M
  have := isManifold_lift.{u} M ∞
  have := isOrientedAtlas_lift.{u} M
  have : IsManifold 𝓘(ℝ, ℝ × ℝ) 1 (ULift.{u} M) := IsManifold.of_le (n := ∞) (by simp)
  have hfun : (fun y : orientedSurface.{u} M =>
      !₂[-(e (ULift.down (α := M) y)).1, (e (ULift.down (α := M) y)).2]) =
      fun y : ULift.{u} M => (mirror.trans planeEquiv)
        ((Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e) y) := by
    funext y
    ext i
    fin_cases i <;> rfl
  rw [hfun]
  exact preservesAt_neg_chart_of_isOrientedAtlas planeEquiv (mirror.trans planeEquiv)
    (by rw [det_mirror]; norm_num) (mem_atlas_lift he) (x := x) ⟨Set.mem_univ _, hx⟩ rfl

/-- The mirrored charts of `M` do not preserve orientation. -/
theorem not_preservesAt_mirror_chart {e : OpenPartialHomeomorph M (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) M) (x : orientedSurface.{u} M)
    (hx : ULift.down (α := M) x ∈ e.source) :
    ¬ (orientedSurface.{u} M).orientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (fun y : orientedSurface.{u} M =>
        !₂[-(e (ULift.down (α := M) y)).1, (e (ULift.down (α := M) y)).2]) x :=
  fun h => h.not_neg (preservesAt_neg_mirror_chart he x hx)

/-- The plane: the map `(a, b) ↦ (a, b)` from the oriented surface of `ℝ × ℝ` to the Euclidean
plane with its standard orientation preserves orientation. -/
theorem preserves_plane :
    (orientedSurface.{u} (ℝ × ℝ)).orientation.Preserves (Manifold.Orientation.euclidean 2)
      (fun y : orientedSurface.{u} (ℝ × ℝ) =>
        !₂[(ULift.down (α := ℝ × ℝ) y).1, (ULift.down (α := ℝ × ℝ) y).2]) :=
  fun x => preservesAt_chart (e := OpenPartialHomeomorph.refl (ℝ × ℝ))
    (by rw [chartedSpaceSelf_atlas]) x (Set.mem_univ _)

variable {N : Type v} [TopologicalSpace N] [T2Space N] [ParacompactSpace N]
  [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]

/-- The differential of a map of surfaces, read between their oriented surfaces. -/
theorem mfderiv_lift {f : M → N} {g : orientedSurface.{u} M → orientedSurface.{u} N}
    (hg : ∀ y, ULift.down (α := N) (g y) = f (ULift.down (α := M) y))
    (x : orientedSurface.{u} M)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x)) :
    mfderiv (orientedSurface.{u} M).corners (orientedSurface.{u} N).corners g x =
      (planeEquiv : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x) :
          (ℝ × ℝ) →L[ℝ] ℝ × ℝ).comp
          (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) := by
  have hgx : g = fun y => ULift.up (f (ULift.down (α := M) y)) := funext fun y =>
    ULift.ext _ _ (hg y)
  have hcont : ContinuousAt g x := by
    rw [hgx]
    exact continuous_uliftUp.continuousAt.comp
      (hf.continuousAt.comp continuous_uliftDown.continuousAt)
  have hfun : writtenInExtChartAt (orientedSurface.{u} M).corners
      (orientedSurface.{u} N).corners x g =
      planeEquiv ∘ writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ULift.down (α := M) x) f ∘
        planeEquiv.symm := by
    subst hgx
    funext p
    rfl
  have hpt : extChartAt (orientedSurface.{u} M).corners x x =
      planeEquiv (extChartAt 𝓘(ℝ, ℝ × ℝ) (ULift.down (α := M) x) (ULift.down (α := M) x)) := rfl
  have hrange : Set.range (orientedSurface.{u} M).corners = Set.univ := range_corners M
  have hfd : DifferentiableAt ℝ
      (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ULift.down (α := M) x) f)
      (extChartAt 𝓘(ℝ, ℝ × ℝ) (ULift.down (α := M) x) (ULift.down (α := M) x)) := by
    have h := (mdifferentiableAt_iff _ _).1 hf
    simpa [differentiableWithinAt_univ] using h.2
  have hmd : MDifferentiableAt (orientedSurface.{u} M).corners
      (orientedSurface.{u} N).corners g x := by
    rw [mdifferentiableAt_iff]
    refine ⟨hcont, ?_⟩
    rw [hfun, hpt, hrange, differentiableWithinAt_univ]
    refine planeEquiv.differentiableAt.comp _
      (DifferentiableAt.comp _ ?_ planeEquiv.symm.differentiableAt)
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [hmd.mfderiv, hfun, hpt, hrange, fderivWithin_univ, ContinuousLinearEquiv.comp_fderiv,
    ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.symm_apply_apply, hf.mfderiv,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

/-- A map of surfaces preserves the orientations of their oriented surfaces at a point at which
it is differentiable exactly when the determinant of its differential there is positive. -/
theorem preservesAt_iff_det_pos {f : M → N}
    {g : orientedSurface.{u} M → orientedSurface.{u} N}
    (hg : ∀ y, ULift.down (α := N) (g y) = f (ULift.down (α := M) y))
    (x : orientedSurface.{u} M)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x)) :
    (orientedSurface.{u} M).orientation.PreservesAt (orientedSurface.{u} N).orientation g x ↔
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x) :
        (ℝ × ℝ) →L[ℝ] ℝ × ℝ).det := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeEquiv : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x) :
        (ℝ × ℝ) →L[ℝ] ℝ × ℝ).comp
        (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ))
  have hD : mfderiv (orientedSurface.{u} M).corners (orientedSurface.{u} N).corners g x = D :=
    mfderiv_lift hg x hf
  have hdet : LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (ULift.down (α := M) x) :
        (ℝ × ℝ) →L[ℝ] ℝ × ℝ).det :=
    LinearMap.det_conj _ planeEquiv.toLinearEquiv
  rw [← hdet]
  constructor
  · intro h
    rcases lt_trichotomy
        (LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) 0 with
      hneg | hzero | hpos
    · exact absurd (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
        (o := (orientedSurface.{u} M).orientation) (o₂ := (orientedSurface.{u} N).orientation)
        rfl rfl hD hneg) h.not_neg
    · obtain ⟨A, hA, -⟩ := h
      let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
      have hAD : (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = D := by
        ext1 v
        exact (hA v).trans (DFunLike.congr_fun hD v)
      exact absurd (hAD ▸ hzero) A'.isUnit_det'.ne_zero
    · exact hpos
  · exact fun hpos => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hD hpos

/-- An injective local diffeomorphism of surfaces whose differential has positive determinant
everywhere is an oriented embedding of their oriented surfaces. -/
theorem exists_orientedEmbedding {f : M → N} (hinj : Function.Injective f)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : (ℝ × ℝ) →L[ℝ] ℝ × ℝ).det) :
    ∃ e : FactorizationHomology.Surface.OrientedEmbedding (orientedSurface.{u} M)
        (orientedSurface.{u} N),
      ∀ y, ULift.down (α := N) (e.1 y) = f (ULift.down (α := M) y) := by
  let dM : Diffeomorph (orientedSurface.{u} M).corners 𝓘(ℝ, ℝ × ℝ)
      (orientedSurface.{u} M) M ∞ :=
    { toEquiv := Equiv.ulift
      contMDiff_toFun := contMDiff_down M
      contMDiff_invFun := contMDiff_of_down_eq M _ fun _ => rfl }
  let uN : Diffeomorph 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} N).corners N
      (orientedSurface.{u} N) ∞ :=
    { toEquiv := Equiv.ulift.symm
      contMDiff_toFun := contMDiff_of_down_eq N _ fun _ => rfl
      contMDiff_invFun := contMDiff_down N }
  have hloc : IsLocalDiffeomorph (orientedSurface.{u} M).corners
      (orientedSurface.{u} N).corners ∞ (uN ∘ f ∘ dM) := fun x =>
    ((dM.isLocalDiffeomorph x).comp 𝓘(ℝ, ℝ × ℝ) N (hf (dM x))).comp
      (orientedSurface.{u} N).corners (orientedSurface.{u} N) (uN.isLocalDiffeomorph (f (dM x)))
  refine ⟨⟨⟨uN ∘ f ∘ dM, hloc.isLocalHomeomorph.continuous⟩, ⟨?_, hloc⟩, fun x => ?_⟩,
    fun y => rfl⟩
  · exact uN.injective.comp (hinj.comp dM.injective)
  · exact (preservesAt_iff_det_pos (f := f) (fun _ => rfl) x
      ((hf _).mdifferentiableAt (by simp))).2 (hdet _)

/-- The oriented surface of a finitary manifold is finitary. -/
theorem isFinitary (h : FactorizationHomology.IsFinitaryManifold 2 M) :
    FactorizationHomology.IsFinitaryManifoldWithBoundary 2 (orientedSurface.{u} M) := by
  obtain ⟨-, m, U, hU, hgood⟩ := h
  refine ⟨inferInstance, m, fun i => ⟨ULift.down (α := M) ⁻¹' (U i : Set M),
    (U i).isOpen.preimage continuous_uliftDown⟩, ?_, fun t ht hne => ?_⟩
  · ext y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hU.ge (Set.mem_univ (ULift.down (α := M) y)))
    exact iff_of_true (TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩) trivial
  · have heq : (⋂ i ∈ t, (ULift.down (α := M) ⁻¹' (U i : Set M) : Set (ULift.{u} M))) =
        ULift.down ⁻¹' ⋂ i ∈ t, (U i : Set M) := Set.preimage_iInter₂.symm
    obtain ⟨y, hy⟩ := hne
    obtain ⟨φ⟩ := hgood t ht ⟨ULift.down (α := M) y, heq.le hy⟩
    exact Or.inl ⟨((Homeomorph.setCongr heq).trans
      (Homeomorph.ulift.subtype (fun _ => Iff.rfl))).trans φ⟩

attribute [local instance] circleChartedSpace circleCylinderChartedSpace

/-- The covering `(a, b) ↦ (a mod 1, b)` of the cylinder over the circle `ℝ/ℤ` by the plane. -/
theorem preserves_cylinder_covering :
    haveI := circleCylinder_isManifold
    haveI := circleCylinder_isOrientedAtlas
    (orientedSurface.{u} (ℝ × ℝ)).orientation.Preserves
      (orientedSurface.{u} (UnitAddCircle × ℝ)).orientation
      (fun y : orientedSurface.{u} (ℝ × ℝ) => (ULift.up
        (((ULift.down (α := ℝ × ℝ) y).1 : UnitAddCircle), (ULift.down (α := ℝ × ℝ) y).2) :
        orientedSurface.{u} (UnitAddCircle × ℝ))) := by
  have := circleCylinder_isManifold
  have := circleCylinder_isOrientedAtlas
  intro x
  obtain ⟨⟨a, b⟩⟩ := x
  obtain ⟨w, hw⟩ := exists_chartAt_circle ((a : ℝ) : UnitAddCircle)
  have hsrc : ((a : ℝ) : UnitAddCircle) ≠ ((w : ℝ) : UnitAddCircle) := by
    have h := mem_chart_source ℝ ((a : ℝ) : UnitAddCircle)
    rw [hw, circleCoord_source] at h
    exact h
  let f : ℝ × ℝ → UnitAddCircle × ℝ := fun q => ((q.1 : UnitAddCircle), q.2)
  let n : ℝ := (toIcoDiv one_pos w a : ℝ)
  have hev : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (a, b) f =ᶠ[𝓝 (a, b)]
      fun q => q - (n, 0) := by
    filter_upwards [(circleCoord_coe_eventuallyEq w hsrc).comp_tendsto
      (continuous_fst.tendsto (a, b))] with q hq
    simp only [writtenInExtChartAt, f, Function.comp_apply, id_eq, extChartAt,
      OpenPartialHomeomorph.extend,
      chartAt_circleCylinder, hw, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
      OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.prod_apply,
      OpenPartialHomeomorph.refl_apply]
    exact Prod.ext (hq.trans rfl) (sub_zero _).symm
  have hder : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (a, b)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    exact ⟨((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).continuousAt.prodMk
      continuous_snd.continuousAt,
      (HasFDerivAt.congr_of_eventuallyEq ((hasFDerivAt_id (𝕜 := ℝ) (a, b)).sub_const (n, (0 : ℝ)))
        hev).hasFDerivWithinAt⟩
  refine (preservesAt_iff_det_pos (f := f) (fun _ => rfl) _ hder.mdifferentiableAt).2 ?_
  have hid : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by simp [det_plane]
  exact one_pos.trans_eq (hid.symm.trans
    (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A.det) hder.mfderiv.symm))

/-- The reflection `(θ, t) ↦ (θ, -t)` of the cylinder over the circle in its middle circle
preserves orientation at no point. -/
theorem not_preservesAt_cylinder_mirror :
    haveI := circleCylinder_isManifold
    haveI := circleCylinder_isOrientedAtlas
    ∀ x : orientedSurface.{u} (UnitAddCircle × ℝ),
      ¬ (orientedSurface.{u} (UnitAddCircle × ℝ)).orientation.PreservesAt
        (orientedSurface.{u} (UnitAddCircle × ℝ)).orientation
        (fun y : orientedSurface.{u} (UnitAddCircle × ℝ) => (ULift.up
          ((ULift.down (α := UnitAddCircle × ℝ) y).1,
            -(ULift.down (α := UnitAddCircle × ℝ) y).2) :
          orientedSurface.{u} (UnitAddCircle × ℝ))) x := by
  have := circleCylinder_isManifold
  have := circleCylinder_isOrientedAtlas
  intro x h
  obtain ⟨⟨θ, b⟩⟩ := x
  let f : UnitAddCircle × ℝ → UnitAddCircle × ℝ := fun q => (q.1, -q.2)
  let c := chartAt ℝ θ
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hev : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (θ, b) f =ᶠ[𝓝 (c θ, b)] L := by
    filter_upwards [(c.open_target.preimage continuous_fst).mem_nhds
      (c.map_source (mem_chart_source ℝ θ))] with q hq
    simp only [writtenInExtChartAt, f, extChartAt, OpenPartialHomeomorph.extend,
      chartAt_circleCylinder, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
      OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm, Function.comp_apply,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.prod_symm,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
    exact Prod.ext (c.right_inv hq) rfl
  have hder : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (θ, b) L := by
    exact ⟨continuous_fst.continuousAt.prodMk continuous_snd.neg.continuousAt,
      (L.hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
  have hpos := (preservesAt_iff_det_pos (f := f) (fun _ => rfl) _ hder.mdifferentiableAt).1 h
  have hL : L.det = -1 := by simp [L, det_plane]
  linarith [hpos.trans_eq
    ((congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A.det) hder.mfderiv).trans hL)]

end orientedSurface

end RibbonGraphB
