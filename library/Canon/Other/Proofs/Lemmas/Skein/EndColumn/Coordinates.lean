import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Reshape

/-!
# Coordinates of an arc near one of its ends

Near an end over the edge of a half plane chart an arc is given by coordinates that leave the edge
with positive speed, a height and a vector that is vertical at the end.

## Main results

* `Canon.Skein.exists_endCoordinates`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

lemma endParam_endParam (b : Bool) (t : ℝ) : endParam b (endParam b t) = t := by
  cases b <;> simp [endParam]

lemma endParam_mem {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : endParam b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endParam, ht.1, ht.2]

lemma endParam_zero (b : Bool) : endParam b 0 = endTime b := by
  cases b <;> simp [endParam, endTime]

lemma hasDerivAt_endParam (b : Bool) (t : ℝ) :
    HasDerivAt (endParam b) (cond b (-1) 1) t := by
  cases b
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- The inverse of the map of the thickened half plane into the thickening. -/
def chartInv (ψ : EuclideanHalfSpace 2 → F) (x : F × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (invFun ψ x.1, x.2)

/-- A framed point over a chart read in the half plane. -/
def chartPullback (ψ : EuclideanHalfSpace 2 → F) :
    FramedPoint F → FramedPoint (EuclideanHalfSpace 2) :=
  tangentMap thickeningModel thickeningModel (chartInv ψ)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] in
lemma insertMap_half (y : EuclideanHalfSpace 2 × ℝ) :
    insertMap ψ (1 / 2) (1 / 2) y = (ψ y.1, y.2) := by
  simp [insertMap]

lemma contMDiffOn_chartInv (hψ : IsPositiveHalfPlaneChart o ψ) :
    ContMDiffOn thickeningModel thickeningModel ∞ (chartInv ψ)
      ((range ψ) ×ˢ univ) := by
  rintro x ⟨⟨p, hp⟩, -⟩
  exact (((hp ▸ hψ.contMDiffAt_invFun p).comp x contMDiffAt_fst).prodMk
    contMDiffAt_snd).contMDiffWithinAt

/-- The framed point read in the half plane gives back the framed point. -/
lemma insertPoint_chartPullback (hψ : IsPositiveHalfPlaneChart o ψ) {v : FramedPoint F}
    (hv : v.proj.1 ∈ range ψ) :
    insertPoint ψ (1 / 2) (1 / 2) (chartPullback ψ v) = v := by
  have hU : IsOpen ((range ψ) ×ˢ (univ : Set ℝ)) := hψ.1.isOpen_range.prod isOpen_univ
  have he : insertMap ψ (1 / 2) (1 / 2) ∘ chartInv ψ =ᶠ[𝓝 v.proj] id := by
    filter_upwards [hU.mem_nhds ⟨hv, mem_univ _⟩] with x hx
    rw [comp_apply, insertMap_half, chartInv, invFun_eq (f := ψ) hx.1]
    rfl
  rw [insertPoint, chartPullback, ← tangentMap_comp_at _
    ((isFreeColumn_empty F hψ).contMDiff_insertMap.mdifferentiableAt (by simp))
    (((contMDiffOn_chartInv hψ).contMDiffAt (hU.mem_nhds ⟨hv, mem_univ _⟩)).mdifferentiableAt
      (by simp)), tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

lemma contMDiffOn_chartPullback (hψ : IsPositiveHalfPlaneChart o ψ) {γ : ℝ → FramedPoint F}
    {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ s)
    (hr : ∀ t ∈ s, (γ t).proj.1 ∈ range ψ) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => chartPullback ψ (γ t)) s := by
  have hU : IsOpen ((range ψ) ×ˢ (univ : Set ℝ)) := hψ.1.isOpen_range.prod isOpen_univ
  refine (((contMDiffOn_chartInv hψ).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    hU.uniqueMDiffOn).comp hγ fun t ht => ⟨hr t ht, mem_univ _⟩).congr fun t ht => ?_
  simp only [chartPullback, comp_apply, tangentMap, tangentMapWithin,
    mfderivWithin_of_isOpen hU (show (γ t).proj ∈ _ from ⟨hr t ht, mem_univ _⟩)]

/-- Smooth framed points over the half plane have smooth coordinates. -/
lemma contDiffOn_coords {γ : ℝ → FramedPoint (EuclideanHalfSpace 2)} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ s) :
    ContDiffOn ℝ ∞ (fun t => (γ t).proj.1.1) s ∧ ContDiffOn ℝ ∞ (fun t => (γ t).proj.2) s ∧
      ContDiffOn ℝ ∞ (fun t => ((γ t).vector : EuclideanSpace ℝ (Fin 2) × ℝ)) s := by
  have hp := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓡∂ 2) (M := EuclideanHalfSpace 2)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn hγ
  have h1 := contMDiff_fst.comp_contMDiffOn hp
  have h2 := contMDiff_snd.comp_contMDiffOn hp
  refine ⟨contMDiffOn_iff_contDiffOn.1 ((𝓡∂ 2).contMDiff.comp_contMDiffOn
      ((Bundle.contMDiff_proj (IB := 𝓡∂ 2)
        (TangentSpace (𝓡∂ 2) : EuclideanHalfSpace 2 → Type _)).comp_contMDiffOn h1)),
    contMDiffOn_iff_contDiffOn.1 ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, ℝ))
        (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp_contMDiffOn h2), ?_⟩
  refine ContDiffOn.prodMk (fun t ht => ?_) fun t ht => ?_
  · have := (Bundle.contMDiffWithinAt_totalSpace.1 (h1 t ht)).2
    simpa using this.contDiffWithinAt
  · have := (Bundle.contMDiffWithinAt_totalSpace.1 (h2 t ht)).2
    simpa using this.contDiffWithinAt

/-- An end over the edge of a chart has coordinates near it: they leave the edge with positive
speed and their vector is vertical at the end. -/
theorem exists_endCoordinates (hψ : IsPositiveHalfPlaneChart o ψ) (T : Tangle F) (p : T.End)
    {a : ℝ} (ha : (T.endPoint p).proj.1 = ψ (planeCoords 0 a)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ (Q : ℝ → EuclideanSpace ℝ (Fin 2)) (Z : ℝ → ℝ)
      (W : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      ContDiffOn ℝ ∞ Q (Icc 0 δ) ∧ ContDiffOn ℝ ∞ Z (Icc 0 δ) ∧ ContDiffOn ℝ ∞ W (Icc 0 δ) ∧
      (∀ u ∈ Icc 0 δ, 0 ≤ Q u 0 ∧
        halfChartFrame ψ (Q u) (Z u) (W u) = T.arc p.1 (endParam p.2 u)) ∧
      Q 0 = !₂[0, a] ∧ Z 0 = (T.endPoint p).height ∧ (W 0).1 = 0 ∧ 0 < (W 0).2 ∧
      0 < derivWithin (fun u => Q u 0) (Icc 0 δ) 0 := by
  obtain ⟨i, b⟩ := p
  change (T.arc i (endTime b)).proj.1 = _ at ha
  set γ : ℝ → FramedPoint F := fun u => T.arc i (endParam b u)
  have hep : ContDiff ℝ ∞ (endParam b) := by
    cases b <;> unfold endParam <;> simp only [cond_false, cond_true] <;> fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ (Icc 0 1) :=
    (T.isTangleBand.smooth i).comp hep.contMDiff.contMDiffOn fun u hu => endParam_mem hu
  have hγ0 : γ 0 = T.arc i (endTime b) := congrArg (T.arc i) (endParam_zero b)
  have hc : ContinuousOn (fun u => (γ u).proj.1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_continuousOn hγ.continuousOn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
      (hψ.1.isOpen_range.mem_nhds (show (γ 0).proj.1 ∈ range ψ by rw [hγ0, ha]; exact ⟨_, rfl⟩)))
  set δ := min 1 (r / 2)
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hr), min_le_left _ _⟩
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hδ.2
  have hrange : ∀ u ∈ Icc 0 δ, (γ u).proj.1 ∈ range ψ := fun u hu => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2.trans (min_le_right 1 (r / 2))], hsub hu⟩
  set g : ℝ → FramedPoint (EuclideanHalfSpace 2) := fun u => chartPullback ψ (γ u)
  obtain ⟨hQ, hZ, hW⟩ := contDiffOn_coords
    (contMDiffOn_chartPullback hψ (hγ.mono hsub) hrange)
  set Q := fun u => (g u).proj.1.1
  set Z := fun u => (g u).proj.2
  set W := fun u => ((g u).vector : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hQ0 : ∀ u, 0 ≤ Q u 0 := fun u => (g u).proj.1.2
  have hframe : ∀ u ∈ Icc 0 δ, halfChartFrame ψ (Q u) (Z u) (W u) = γ u := fun u hu => by
    refine (congrArg (insertPoint ψ (1 / 2) (1 / 2)) ?_).trans
      (insertPoint_chartPullback hψ (hrange u hu))
    refine framedPoint_ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    exact val_planeCoords_of_nonneg (hQ0 u)
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have e0 := hframe 0 h0
  rw [hγ0] at e0
  have hQa : Q 0 = !₂[0, a] := by
    have e := congrArg (fun x : FramedPoint F => x.proj.1) e0
    simp only [proj_halfChartFrame] at e
    have e' := congrArg Subtype.val (hψ.1.injective (e.trans ha))
    rwa [val_planeCoords_of_nonneg (hQ0 0), planeCoords, val_halfPlanePoint (by simp)] at e'
  obtain ⟨k, hk, hvert⟩ := T.isTangleBand.vertical i b
  rw [← e0, vector_halfChartFrame hψ] at hvert
  obtain ⟨hW1, hW2⟩ := Prod.mk_inj.1 hvert
  refine ⟨δ, hδ, Q, Z, W, hQ, hZ, hW, fun u hu => ⟨hQ0 u, hframe u hu⟩, hQa, ?_,
    (hψ.bijective_differential _).injective (hW1.trans (map_zero _).symm), hW2.symm ▸ hk, ?_⟩
  · have e := congrArg (fun x : FramedPoint F => x.proj.2) e0
    simpa [proj_halfChartFrame, FramedPoint.height, Tangle.endPoint] using e
  have hu : UniqueDiffWithinAt ℝ (Icc 0 δ) 0 := uniqueDiffOn_Icc hδ.1 0 h0
  have hq := (hQ.differentiableOn (by simp) 0 h0).hasDerivWithinAt
  set v := derivWithin Q (Icc 0 δ) 0
  have hX : HasDerivWithinAt (fun u => Q u 0) (v 0) (Icc 0 δ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 hq
  rw [hX.derivWithin hu]
  -- the speed does not vanish, as the arc crosses the edge
  have hne : v 0 ≠ 0 := by
    intro hv
    have hp := hasMFDerivWithinAt_halfPlaneFrame (w := W) h0 (fun u _ => hQ0 u) hq
      (hZ.differentiableOn (by simp) 0 h0).hasDerivWithinAt
    have hd := HasMFDerivAt.comp_hasMFDerivWithinAt 0
      (((isFreeColumn_empty F hψ).contMDiff_insertMap.mdifferentiableAt (by simp)).hasMFDerivAt) hp
    have hd' : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (γ u).proj) (Icc 0 δ) 0 _ :=
      hd.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun u hu =>
        congrArg (·.proj) (hframe u hu).symm) (congrArg (·.proj) (hframe 0 h0).symm)
    have hA : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun t => (T.arc i t).proj) (Icc 0 1)
        (endParam b 0) (mfderivWithin 𝓘(ℝ) thickeningModel (fun t => (T.arc i t).proj) (Icc 0 1)
          (endParam b 0)) :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn
        (T.isTangleBand.smooth i)).mdifferentiableOn (by simp) _
          (endParam_mem ⟨le_rfl, zero_le_one⟩)).hasMFDerivWithinAt
    have hcomp := hA.comp 0 ((hasDerivAt_endParam b 0).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      (s := Icc 0 δ)) (fun u hu => endParam_mem (hsub hu))
    have huq := (hcomp.mfderivWithin hu.uniqueMDiffWithinAt).symm.trans
      (hd'.mfderivWithin hu.uniqueMDiffWithinAt)
    refine T.isTangleBand.transverse i b ?_
    rw [← endParam_zero b]
    have e1 := congrArg (fun L => L (1 : ℝ)) huq
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ) thickeningModel (fun t => (T.arc i t).proj) (Icc 0 1) (endParam b 0)
    set c : ℝ := cond b (-1) 1
    have e2 : L ((1 : ℝ) • c) = (differential (𝓡∂ 2) (𝓡∂ 2) ψ (planeCoords (Q 0 0) (Q 0 1))
        ((1 : ℝ) • v), 2 * (1 / 2) * ((1 : ℝ) • derivWithin Z (Icc 0 δ) 0)) :=
      e1.trans ((isFreeColumn_empty F hψ).mfderiv_insertMap _ _)
    have e3 : (L ((1 : ℝ) • c)).1 0 = 0 := by
      rw [e2]
      refine mfderiv_apply_zero_of_isBoundaryPoint (hψ.2.1.mdifferentiableAt (by simp))
        ((isBoundaryPoint_halfPlane _).2 ?_) (hψ.isBoundaryPoint ?_) _ (by simp [hv]) <;>
      · rw [val_planeCoords_of_nonneg (hQ0 0), hQa]
        simp
    rw [one_smul, show c = c • (1 : ℝ) by simp, map_smul] at e3
    refine (mul_eq_zero.1 (show c * (L 1).1 0 = 0 by simpa using e3)).resolve_left ?_
    cases b <;> simp [c]
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hne.symm
  -- a negative speed would lead across the edge
  have hQc : ContDiffOn ℝ ∞ (fun u => Q u 0) (Icc 0 δ) := (contDiff_piLp_apply 2).comp_contDiffOn hQ
  have hd := (hQc.continuousOn_derivWithin (uniqueDiffOn_Icc hδ.1) (by simp)) 0 h0
  obtain ⟨η, hη, hηb⟩ := Metric.mem_nhdsWithin_iff.1
    (hd.preimage_mem_nhdsWithin (Iio_mem_nhds (show derivWithin (fun u => Q u 0) (Icc 0 δ) 0 < 0 by
      rwa [hX.derivWithin hu])))
  set e := min δ (η / 2)
  have he : 0 < e := lt_min hδ.1 (half_pos hη)
  have hanti : StrictAntiOn (fun u => Q u 0) (Icc 0 e) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (f' := derivWithin (fun u => Q u 0) (Icc 0 δ))
      (hQc.continuousOn.mono (Icc_subset_Icc le_rfl (min_le_left _ _))) (fun x hx => ?_)
      fun x hx => ?_
    · exact ((hQc.differentiableOn (by simp) x ⟨(interior_subset hx).1,
        (interior_subset hx).2.trans (min_le_left _ _)⟩).hasDerivWithinAt).mono
        (interior_subset.trans (Icc_subset_Icc le_rfl (min_le_left _ _)))
    · have hx' := interior_subset hx
      refine hηb ⟨?_, hx'.1, hx'.2.trans (min_le_left _ _)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx'.1]
      linarith [hx'.2.trans (min_le_right δ (η / 2))]
  have := hanti ⟨le_rfl, he.le⟩ ⟨he.le, le_rfl⟩ he
  simp only [hQa] at this
  linarith [hQ0 e, show (!₂[0, a] : EuclideanSpace ℝ (Fin 2)) 0 = 0 by simp]

end Canon.Skein
