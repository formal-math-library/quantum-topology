import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Straight
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy

/-!
# Straightening the shadow of an embedded diagram at an end

Near one of its ends the shadow of an embedded diagram can be made straight in a chart, so that
it stays embedded and the diagrams with the same heights of the ends, whatever these are, stay
isotopic.

## Main results

* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_straightShadow`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {T : Tangle F}

namespace Tangle

/-- The shadow of an embedded diagram away from a piece of an arc stays away from the end of that
arc, in coordinates. -/
lemma IsEmbeddedDiagram.exists_clear_shadow [T2Space F] (hT : T.IsEmbeddedDiagram)
    (hψ : IsPositiveHalfPlaneChart o ψ) (i : Fin T.numArcs) (b : Bool) {a δ : ℝ} (hδ : 0 < δ)
    (ha : (T.endPoint (i, b)).proj.1 = ψ (planeCoords 0 a)) :
    ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin 2), dist v !₂[0, a] < ε →
      (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (j = i → δ ≤ Skein.endParam b u) →
        ψ (planeCoords (v 0) (v 1)) ≠ (T.arc j u).proj.1) ∧
      ∀ j u, ψ (planeCoords (v 0) (v 1)) ≠ (T.loop j u).proj.1 := by
  set g : EuclideanSpace ℝ (Fin 2) → F := fun v => ψ (planeCoords (v 0) (v 1))
  have hg : Continuous g := by
    refine hψ.1.continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_)
    simp only [planeCoords, halfPlanePoint, Function.comp_def]
    fun_prop
  let J : Fin T.numArcs → Set ℝ := fun j => {u | j = i → δ ≤ Skein.endParam b u}
  let K : Set F := (⋃ j, Prod.fst '' T.componentImage (.inl j)) ∪
    ⋃ j, (fun u => (T.arc j u).proj.1) '' (Icc 0 1 ∩ J j)
  have hK : IsClosed K := by
    refine (isClosed_iUnion_of_finite fun j => ?_).union (isClosed_iUnion_of_finite fun j => ?_)
    · have : Prod.fst '' T.componentImage (.inl j) =
          (fun u => (T.loop j u).proj.1) '' Icc 0 1 := by
        refine Subset.antisymm ?_ (image_subset_iff.2 fun u _ => ⟨_, ⟨u, rfl⟩, rfl⟩)
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        obtain ⟨v, hv, e⟩ := (T.isTangleBand.loops.periodic j).exists_mem_Ico₀ zero_lt_one u
        exact ⟨v, Ico_subset_Icc_self hv, (congrArg (fun p : FramedPoint F => p.proj.1) e).symm⟩
      rw [this]
      exact (isCompact_Icc.image (contMDiff_shadow.continuous.comp
        (T.isTangleBand.loops.smooth j).continuous)).isClosed
    · refine ((isCompact_Icc.inter_right ?_).image_of_continuousOn
        ((contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth j)).continuousOn.mono
          inter_subset_left)).isClosed
      by_cases hj : j = i
      · simp only [J, hj, forall_true_left]
        exact isClosed_le continuous_const (continuous_endParam b)
      · simp [J, hj]
  have hm : !₂[0, a] ∉ g ⁻¹' K := by
    show g !₂[0, a] ∉ K
    rw [show g !₂[0, a] = (T.endPoint (i, b)).proj.1 by rw [ha]; simp [g]]
    rintro (h | h)
    · obtain ⟨j, _, ⟨u, rfl⟩, e⟩ := mem_iUnion.1 h
      exact hT.2.2.2.1 j i u _ (endTime_mem b) e
    · obtain ⟨j, u, ⟨hu, hj⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hT.2.2.2.2 j i u hu _ (endTime_mem b) e
      have := hj rfl
      rw [endParam_endTime] at this
      linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hK.preimage hg).isOpen_compl _ hm
  refine ⟨ε, hε, fun v hv => ⟨fun j u hu hj e => ?_, fun j u e => ?_⟩⟩
  · exact hball (Metric.mem_ball.2 hv) (.inr (mem_iUnion.2 ⟨j, u, ⟨hu, hj⟩, e.symm⟩))
  · exact hball (Metric.mem_ball.2 hv) (.inl (mem_iUnion.2 ⟨j, _, ⟨u, rfl⟩, e.symm⟩))

/-- The shadow of an embedded diagram can be made straight near an end, changing it only near that
end, so that for any heights of the ends the diagrams stay isotopic. -/
theorem IsEmbeddedDiagram.exists_straightShadow [T2Space F] [SigmaCompactSpace F]
    (hT : T.IsEmbeddedDiagram) (hψ : IsPositiveHalfPlaneChart o ψ) (i : Fin T.numArcs) (b : Bool)
    {a η₀ : ℝ} (ha : (T.endPoint (i, b)).proj.1 = ψ (planeCoords 0 a)) (hη₀ : 0 < η₀) :
    ∃ (arc : Fin T.numArcs → ℝ → FramedPoint F) (hb : IsTangleBand T.loop arc)
      (hD : (⟨T.numLoops, T.numArcs, T.loop, arc, hb⟩ : Tangle F).IsEmbeddedDiagram),
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (j = i → η₀ ≤ Skein.endParam b t) →
        (arc j t).proj.1 = (T.arc j t).proj.1) ∧
      (∀ r : T.End, (arc r.1 (endTime r.2)).proj.1 = (T.endPoint r).proj.1) ∧
      (∃ η ∈ Ioc (0 : ℝ) (1 / 2), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, Skein.endParam b t ≤ η →
        (arc i t).proj.1 = ψ (planeCoords (κ * Skein.endParam b t) a)) ∧
      ∀ (v : T.End → Ioo (0 : ℝ) 1) (hv : Injective fun p => (T.endComponent p, v p)) hv'
        (σ : T.End → ℤˣ), (⟨hT.withEndHeights v hv, σ⟩ : StatedTangle F).IsIsotopic
          ⟨hD.withEndHeights v hv', σ⟩ := by
  classical
  obtain ⟨δ, hδ, Q, Z, W, hQ, -, -, hframe, hQ0, -, -, -, hX0⟩ :=
    exists_endCoordinates hψ T (i, b) ha
  set X := fun u => Q u 0
  have hX : ContDiffOn ℝ ∞ X (Icc 0 δ) := (contDiff_piLp_apply 2).comp_contDiffOn hQ
  set X' := derivWithin X (Icc 0 δ)
  set c := X' 0 / 2 with hcdef
  have hc : 0 < c := half_pos hX0
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have hX00 : X 0 = 0 := by simp [X, hQ0]
  -- a time up to which the coordinates leave the edge with speed more than `c`
  obtain ⟨r₁, hr₁, hr'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hX.continuousOn_derivWithin (uniqueDiffOn_Icc hδ.1) (by simp) 0 h0).eventually_const_lt
      (show c < X' 0 by linarith)))
  set δ₁ := min δ r₁
  have hδ₁ : 0 < δ₁ := lt_min hδ.1 hr₁
  have hgood : ∀ u ∈ Ico 0 δ₁, c < X' u := fun u hu =>
    hr' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans_le (min_le_right _ _))
      ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
  have hsub : Ico 0 δ₁ ⊆ Icc 0 δ := fun u hu => ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
  -- the shorter time in which the change takes place
  obtain ⟨ε, hε, hclear⟩ := hT.exists_clear_shadow hψ i b hδ₁ ha
  obtain ⟨r₂, hr₂, hnear⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hQ.continuousOn 0 h0).eventually_mem
      (Metric.isOpen_ball.mem_nhds (hQ0 ▸ Metric.mem_ball_self hε :
        Q 0 ∈ Metric.ball (!₂[0, a] : EuclideanSpace ℝ (Fin 2)) ε))))
  set η := min (min η₀ (δ₁ / 2)) (min r₂ (ε / c)) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₀ (half_pos hδ₁)) (lt_min hr₂ (div_pos hε hc))
  have hηδ : η < δ₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
  -- the family
  let φ : ℝ → ℝ → ℝ := fun s => stageWeight η (Real.smoothTransition s)
  have hφ : ∀ s u, φ s u ∈ Icc (0 : ℝ) 1 := fun s u =>
    stageWeight_mem ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => !₂[c * u, a]
  let q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    blend (L (Skein.endParam b p.2)) (Q (Skein.endParam b p.2)) (φ p.1 (Skein.endParam b p.2))
  have hzone : ∀ t ∈ endZone b δ₁, Skein.endParam b t ∈ Ico 0 δ₁ := fun t ht =>
    ⟨endParam_nonneg ht.1, ht.2⟩
  have hsh : ∀ t ∈ endZone b δ₁, ψ
      (planeCoords (Q (Skein.endParam b t) 0) (Q (Skein.endParam b t) 1)) =
      (T.arc i t).proj.1 := fun t ht => by
    have e := (hframe _ (hsub (hzone t ht))).2
    rw [endParam_endParam] at e
    rw [← e, proj_halfChartFrame]
  have hone : ∀ s t, η ≤ Skein.endParam b t → q (s, t) = Q (Skein.endParam b t) := fun s t ht => by
    simp [q, φ, blend, stageWeight_eq_one hη ht]
  have hcover : ∀ u ∈ Ico 0 δ₁, c * u ≤ X u := by
    intro u hu
    have hmono : MonotoneOn (fun u => X u - c * u) (Ico 0 δ₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (f' := fun u => X' u - c * 1)
        ((hX.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id))
        (fun x hx => ?_) fun x hx => ?_
      · exact (((hX.differentiableOn (by simp) x (hsub (interior_subset hx))).hasDerivWithinAt).mono
          (interior_subset.trans hsub)).sub ((hasDerivWithinAt_id _ _).const_mul c)
      · linarith [hgood x (interior_subset hx)]
    have := hmono ⟨le_rfl, hδ₁⟩ hu hu.1
    simp only [hX00, mul_zero, sub_zero] at this
    linarith
  let Xs : ℝ → ℝ → ℝ := fun s u => c * u + φ s u * (X u - c * u)
  let Xs' : ℝ → ℝ → ℝ := fun s u => c + (Real.smoothTransition s * deriv (endStep η) u *
    (X u - c * u) + φ s u * (X' u - c))
  have hq0 : ∀ s t, q (s, t) 0 = Xs s (Skein.endParam b t) := fun s t => by
    simp [q, Xs, L, X, blend]
  have hXs : ∀ s, ∀ u ∈ Ico 0 δ₁, HasDerivWithinAt (Xs s) (Xs' s u) (Icc 0 δ) u := fun s u hu => by
    have h1 := (hX.differentiableOn (by simp) u (hsub hu)).hasDerivWithinAt
    have h2 := (hasDerivWithinAt_id u (Icc 0 δ)).const_mul c
    simp only [mul_one] at h2
    exact h2.add ((hasDerivAt_stageWeight η (Real.smoothTransition s) u).hasDerivWithinAt.mul
      (h1.sub h2))
  have hXs' : ∀ s, ∀ u ∈ Ico 0 δ₁, 0 < Xs' s u := fun s u hu => by
    have h1 : 0 ≤ Real.smoothTransition s * deriv (endStep η) u * (X u - c * u) :=
      mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (deriv_endStep_nonneg hη u))
        (sub_nonneg.2 (hcover u hu))
    have h2 := mul_nonneg (hφ s u).1 (sub_nonneg.2 (hgood u hu).le)
    simp only [Xs']
    linarith
  have hinj : ∀ s, InjOn (fun t => q (s, t) 0) (endZone b δ₁) := fun s t ht v hv e => by
    have hmono : StrictMonoOn (Xs s) (Ico 0 δ₁) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _) (f' := Xs' s)
        (fun x hx => ((hXs s x hx).continuousWithinAt).mono hsub) (fun x hx =>
          (hXs s x (interior_subset hx)).mono (interior_subset.trans hsub))
        fun x hx => hXs' s x (interior_subset hx)
    have e' : Xs s (Skein.endParam b t) = Xs s (Skein.endParam b v) := by simpa [hq0] using e
    rw [← endParam_endParam b t, hmono.injOn (hzone t ht) (hzone v hv) e', endParam_endParam]
  have hball : ∀ s, ∀ t ∈ endZone b δ₁, Skein.endParam b t < η → dist (q (s, t)) !₂[0, a] < ε := by
    intro s t ht htη
    have hQb := hnear (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (endParam_nonneg ht.1)]
      exact htη.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (hsub (hzone t ht))
    refine (convex_ball _ ε).add_smul_sub_mem ?_ hQb (hφ s _)
    rw [Metric.mem_ball, dist_eq_norm, show L (Skein.endParam b t) - !₂[0, a] =
      (c * Skein.endParam b t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
        ext l; fin_cases l <;> simp [L], norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hc.le (endParam_nonneg ht.1))]
    have := (mul_lt_mul_of_pos_left (htη.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hc)
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hep : ContDiff ℝ ∞ fun p : ℝ × ℝ => Skein.endParam b p.2 := by
    cases b <;> unfold Skein.endParam <;> simp only [cond_false, cond_true] <;> fun_prop
  have hqs : ContDiffOn ℝ ∞ q (univ ×ˢ endZone b δ₁) := by
    have hφs : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 (Skein.endParam b p.2) :=
      contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub ((contDiff_endStep η).comp hep)))
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L (Skein.endParam b p.2) := by
      refine contDiff_euclidean.2 fun l => ?_
      fin_cases l
      · simpa [L] using contDiff_const.mul hep
      · simpa [L] using contDiff_const
    exact hL.contDiffOn.add (hφs.contDiffOn.smul
      ((hQ.comp hep.contDiffOn fun p hp => hsub (hzone p.2 hp.2)).sub hL.contDiffOn))
  let z : (T.End → Ioo (0 : ℝ) 1) → ℝ × ℝ → ℝ := fun v p => T.affineHeight v i p.2
  -- the reshaping for given heights of the ends
  have hR : ∀ (v : T.End → Ioo (0 : ℝ) 1) (hv : Injective fun p => (T.endComponent p, v p)),
      IsEndReshaping (hT.withEndHeights v hv) ψ i b η δ₁ q (z v)
        (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
    intro v hv
    have hvert : ∀ x y, halfChartFrame ψ x y ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
        vertPoint (ψ (planeCoords (x 0) (x 1))) y 1 := fun x y =>
      framedPoint_ext (proj_halfChartFrame ψ _ _ _) (by
        rw [vector_halfChartFrame hψ]; exact Prod.ext (map_zero _) rfl)
    refine ⟨hη, hηδ, (min_le_left _ _).trans hδ.2, hqs,
      ((contDiff_affineHeight v i).comp contDiff_snd).contDiffOn, contDiffOn_const,
      fun t ht => ?_, fun s t ht htη => ?_, fun s => ?_, fun s t ht htp => ?_, hinj,
      fun s t ht => affineHeight_mem v i ht.1, fun s t ht => ?_, fun s => ⟨rfl, one_pos⟩,
      fun s t ht htη j u hu hju e => ?_, fun s t ht htη j u e => ?_, fun s r hr hre => ?_⟩
    · rw [hvert, show q (0, t) = Q (Skein.endParam b t) by
        simp [q, φ, blend, Real.smoothTransition.zero_of_nonpos le_rfl], hsh t ht]
    · rw [hvert, hone s t htη, hsh t ht]
    · rw [hq0, endParam_endTime]
      simp [Xs, hX00]
    · rw [hq0]
      have hpos := hcover _ (hzone t ht)
      have := mul_pos hc htp
      have := mul_nonneg (hφ s (Skein.endParam b t)).1 (sub_nonneg.2 hpos)
      simp only [Xs]
      linarith
    · have hd : derivWithin (fun u => q (s, u) 0) (endZone b δ₁) t =
          Xs' s (Skein.endParam b t) * cond b (-1) 1 :=
        ((hXs s _ (hzone t ht)).comp t (hasDerivAt_endParam b t).hasDerivWithinAt
          (fun u hu => hsub (hzone u hu)) |>.congr (fun u _ => hq0 s u) (hq0 s t)).derivWithin
          ((uniqueDiffOn_Icc zero_lt_one t ht.1).mono_nhds
            (le_inf inf_le_left (le_principal_iff.2 (endZone_mem_nhdsWithin ht.2))))
      have := hXs' s _ (hzone t ht)
      rw [hd]
      cases b <;> simp only [cond_true, cond_false] <;> intro e <;> simp at e <;> linarith
    · rw [proj_halfChartFrame] at e
      exact (hclear _ (hball s t ht htη)).1 j u hu hju (congrArg Prod.fst e :)
    · rw [proj_halfChartFrame] at e
      exact (hclear _ (hball s t ht htη)).2 j u (congrArg Prod.fst e :)
    · have hzr : (z v) (s, endTime b) = v (i, b) := affineHeight_endTime v i b
      have hrr : ((hT.withEndHeights v hv).endPoint r).height = v r :=
        affineHeight_endTime v r.1 r.2
      rw [hzr, hrr]
      intro e
      refine hr (hv (Prod.ext ?_ (Subtype.ext e.symm)))
      refine ((sameBoundaryEdge_iff_endComponent_eq r (i, b)).1 ?_)
      show (T.endPoint (i, b)).proj.1 ∈ connectedComponentIn _ (T.endPoint r).proj.1
      have h1 : (T.endPoint r).proj.1 ∈
          connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePoint 0)) := hre
      rw [← connectedComponentIn_eq h1, ha]
      exact hψ.sameBoundaryEdge (by simp [halfPlanePoint]) (planeCoords_zero le_rfl)
  -- the new shadow
  let sh : Fin T.numArcs → ℝ → F := fun j t =>
    if j = i ∧ Skein.endParam b t < δ₁ then ψ (planeCoords (q (1, t) 0) (q (1, t) 1))
    else (T.arc j t).proj.1
  have hshadow : ∀ v hv j t, (((hR v hv).reshaped hψ 1).arc j t).proj.1 = sh j t := fun v hv j t =>
      by
    simp only [IsEndReshaping.arc, sh]
    split_ifs
    · rw [proj_halfChartFrame]
    · rfl
  have hemb : ∀ v hv, ((hR v hv).reshaped hψ 1).IsEmbeddedDiagram := fun v hv => by
    refine ⟨hT.1, fun j t ht => ?_, hT.2.2.1, fun j k s t ht e => ?_,
      fun j k s hs t ht e => ?_⟩
    · rcases (hR v hv).arc_cases 1 j ht with ⟨-, -, -, e⟩ | e <;>
        refine ⟨1, one_pos, ?_⟩ <;> show ((hR v hv).arc 1 j t).vector = _ <;> rw [e]
      · rw [vector_halfChartFrame hψ]
        exact Prod.ext (map_zero _) rfl
      · rfl
    · rcases (hR v hv).arc_cases 1 k ht with ⟨-, ht', hlt, e'⟩ | e'
      · change (T.loop j s).proj.1 = ((hR v hv).arc 1 k t).proj.1 at e
        rw [e', proj_halfChartFrame] at e
        exact (hclear _ (hball 1 t ht' hlt)).2 j s e.symm
      · change (T.loop j s).proj.1 = ((hR v hv).arc 1 k t).proj.1 at e
        rw [e'] at e
        exact hT.2.2.2.1 j k s t ht e
    · change ((hR v hv).arc 1 j s).proj.1 = ((hR v hv).arc 1 k t).proj.1 at e
      have hz : ∀ {j' : Fin T.numArcs} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
          ∀ {t'}, t' ∈ endZone b δ₁ → Skein.endParam b t' < η →
          ((hR v hv).arc 1 i t').proj.1 = ((hR v hv).arc 1 j' u).proj.1 → i = j' ∧ t' = u := by
        intro j' u hu t' ht' hlt e
        rw [(hR v hv).arc_pos 1 ht'.2, proj_halfChartFrame] at e
        by_cases hj : j' = i ∧ Skein.endParam b u < δ₁
        · obtain ⟨rfl, hu'⟩ := hj
          rw [(hR v hv).arc_pos 1 hu', proj_halfChartFrame] at e
          refine ⟨rfl, hinj 1 ht' ⟨hu, hu'⟩ ?_⟩
          have := congrArg Subtype.val (hψ.1.injective e)
          rw [val_planeCoords_of_nonneg ((hR v hv).q_nonneg 1 ht'),
            val_planeCoords_of_nonneg ((hR v hv).q_nonneg 1 ⟨hu, hu'⟩)] at this
          exact congrArg (· 0) this
        · have hj' : j' = i → δ₁ ≤ Skein.endParam b u := fun e => not_lt.1 fun hl => hj ⟨e, hl⟩
          rw [(hR v hv).arc_eq 1 hu fun e => hηδ.le.trans (hj' e)] at e
          exact absurd e ((hclear _ (hball 1 t' ht' hlt)).1 j' u hu hj')
      rcases (hR v hv).arc_cases 1 j hs with ⟨hj, hs', hl, -⟩ | e₁
      · have e' : ((hR v hv).arc 1 i s).proj.1 = ((hR v hv).arc 1 k t).proj.1 :=
          (congrArg (fun m => ((hR v hv).arc 1 m s).proj.1) hj).symm.trans e
        exact (hz ht hs' hl e').imp (fun h => hj.trans h) id
      rcases (hR v hv).arc_cases 1 k ht with ⟨hk, ht', hl, -⟩ | e₂
      · have e' : ((hR v hv).arc 1 i t).proj.1 = ((hR v hv).arc 1 j s).proj.1 :=
          (congrArg (fun m => ((hR v hv).arc 1 m t).proj.1) hk).symm.trans e.symm
        exact (hz hs ht' hl e').imp (fun h => (hk.trans h).symm) Eq.symm
      rw [e₁, e₂] at e
      exact hT.2.2.2.2 j k s hs t ht e
  let v₀ : T.End → Ioo (0 : ℝ) 1 := fun p =>
    ⟨(T.endPoint p).height, T.isTangleBand.arc_height p.1 _ (endTime_mem p.2)⟩
  have hv₀ : Injective fun p => (T.endComponent p, v₀ p) := injective_endComponent_height
  have hends : ∀ r : T.End, sh r.1 (endTime r.2) = (T.endPoint r).proj.1 := fun r => by
    simp only [sh]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have hb' : r.2 = b := by
        by_contra hne
        rw [Bool.eq_not_iff.2 hne, endParam_endTime_not] at h2
        linarith [(min_le_left δ r₁).trans hδ.2]
      rw [show r = (i, b) from Prod.ext h1 hb', ha]
      congr 1
      simp [q, L, φ, blend, endParam_endTime, stageWeight_eq_zero hη
          (by linarith : (0 : ℝ) ≤ η / 2),
        Real.smoothTransition.one_of_one_le le_rfl]
    · rfl
  refine ⟨(hR v₀ hv₀).arc 1, (hR v₀ hv₀).isTangleBand hψ 1, hemb v₀ hv₀, fun j t ht hj => ?_,
    fun r => (hshadow v₀ hv₀ r.1 _).trans (hends r),
    ⟨η / 2, ⟨half_pos hη, by linarith [(min_le_left δ r₁).trans hδ.2]⟩, c, hc, fun t ht htη => ?_⟩,
    fun v hv hv' σ => ?_⟩
  · rw [(hR v₀ hv₀).arc_eq 1 ht fun e => ((min_le_left _ _).trans (min_le_left _ _)).trans (hj e)]
    rfl
  · show ((hR v₀ hv₀).arc 1 i t).proj.1 = _
    rw [(hR v₀ hv₀).arc_pos 1 (by linarith), proj_halfChartFrame]
    simp [q, L, φ, blend, Real.smoothTransition.one_of_one_le le_rfl,
      stageWeight_eq_zero hη htη]
  · refine ((hR v hv).isIsotopic hψ σ).trans _ _ _ (StatedTangle.isIsotopic_of_shadow_eq
      (α := ⟨(hR v hv).reshaped hψ 1, σ⟩) (hemb v hv)
      ((hemb v₀ hv₀).isEmbeddedDiagram_withEndHeights hv') ?_ ?_ ?_)
    · rw [← range_shadow, ← range_shadow]
      refine congrArg range (funext ?_)
      rintro (⟨j, t⟩ | ⟨j, t⟩)
      · rfl
      · exact (hshadow v hv j t).trans (hshadow v₀ hv₀ j t).symm
    · intro p p' e
      have e' : sh p.1 (endTime p.2) = sh p'.1 (endTime p'.2) :=
        (hshadow v hv _ _).symm.trans (e.trans (hshadow v₀ hv₀ _ _))
      rw [hends, hends] at e'
      obtain ⟨h1, h2⟩ := hT.2.2.2.2 p.1 p'.1 _ (endTime_mem p.2) _ (endTime_mem p'.2) e'
      have : p = p' := Prod.ext h1 (by
        cases hp : p.2 <;> cases hq : p'.2 <;> simp [hp, hq, endTime] at h2 ⊢)
      rw [this]
    · intro p p' r r' e e' _ hlt
      have key : ∀ {p r : T.End}, (((hR v hv).reshaped hψ 1).endPoint p).proj.1 =
          ((((hemb v₀ hv₀).withEndHeights v hv').endPoint r)).proj.1 → p = r := fun {p r} e => by
        have e' : sh p.1 (endTime p.2) = sh r.1 (endTime r.2) :=
          (hshadow v hv _ _).symm.trans (e.trans (hshadow v₀ hv₀ _ _))
        rw [hends, hends] at e'
        obtain ⟨h1, h2⟩ := hT.2.2.2.2 p.1 r.1 _ (endTime_mem p.2) _ (endTime_mem r.2) e'
        exact Prod.ext h1 (by
          cases hp : p.2 <;> cases hq : r.2 <;> simp [hp, hq, endTime] at h2 ⊢)
      have hh : ∀ p : T.End, (((hR v hv).reshaped hψ 1).endPoint p).height = v p := fun p => by
        rcases (hR v hv).arc_cases 1 p.1 (endTime_mem p.2) with ⟨h1, -, -, e⟩ | e
        · show ((hR v hv).arc 1 p.1 (endTime p.2)).proj.2 = _
          rw [e, proj_halfChartFrame]
          show T.affineHeight v i (endTime p.2) = _
          rw [← h1, affineHeight_endTime]
        · show ((hR v hv).arc 1 p.1 (endTime p.2)).proj.2 = _
          rw [e]
          exact affineHeight_endTime v p.1 p.2
      rw [hh, hh] at hlt
      rw [← key e, ← key e']
      exact ((affineHeight_endTime v _ _).trans_lt hlt).trans_eq (affineHeight_endTime v _ _).symm

end Tangle

end Canon.Skein

end
