import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarMove

/-!
# Graphs that run along the lines of a collar near their ends

A graph whose arcs run, near their free ends, along the lines of the given collar over the marked
points has straight ends in every short enough piece of that collar, and adapted ones if the
framing there is the pushed vector of the point.

## Main results

* `Canon.Bordism.HasGraphEnds.exists_shrink_straightEnds`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}

/-- Shrinking a collar runs up every line. -/
private lemma exists_pos_mfderiv_shrink {δ : ℝ} (hδ : 0 < δ) (p : Y.carrier)
    (z : EuclideanHalfSpace 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : EuclideanSpace ℝ (Fin 1),
      (mfderiv (collarModel 2) (collarModel 2) (Prod.map id (shrinkCoord δ) : Y.Collar → Y.Collar)
        (p, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (0, m • w) :=
  exists_pos_mfderiv_line
    (fun q => (hasMFDerivAt_prodShrink hδ q.1 q.2).mdifferentiableAt)
    (injective_id.prodMap (shrinkCoord_injective hδ)) (fun _ => rfl)
    (Prod.ext rfl (shrinkCoord_zero hδ))
    (bijective_differential (((Diffeomorph.refl (𝓡 2) Y.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ)) _) (by simp)).1

/-- A graph whose arcs start at their free ends along the lines of the collar, framed by the
pushed vectors, has adapted ends in every short piece of the collar. -/
theorem HasGraphEnds.exists_shrink_straightEnds (hG : B.HasGraphEnds G P)
    (hline : ∀ j i b e, G.endpoint (i, b) = Sum.inr e →
      G.curve (Sum.inr i) ((b : ℕ) : ℝ) = B.outFace (P.point j) →
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ᶠ u in 𝓝[≥] 0,
        G.curve (Sum.inr i) (endTime b u) = B.outCollar (P.point j, halfLineMk (h u)) ∧
        ((G.band (Sum.inr i) (endTime b u)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B.outCollar
            (P.point j, halfLineMk (h u)) (P.vector j, 0)) :
    ∃ η > 0, ∀ δ, 0 < δ → δ ≤ η →
      B.HasStraightEnds G P (B.outCollar ∘ Prod.map id (shrinkCoord δ)) ∧
      ∀ e, ∀ t ∈ G.domain e, ∀ j z,
        G.curve e t = (B.outCollar ∘ Prod.map id (shrinkCoord δ)) (P.point j, z) →
        ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2)
            (B.outCollar ∘ Prod.map id (shrinkCoord δ)) (P.point j, z) (P.vector j, 0) := by
  choose i b e hfree hcol hproj _ _ hsign using hG.marked
  choose h hh h0 hpos hev using fun j => hline j (i j) (b j) (e j) (hfree j) (hproj j)
  -- on a short time interval the height grows and the arc runs along the line
  have hint : ∀ j, ∃ a ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc 0 a, 0 < deriv (h j) u ∧
      G.curve (Sum.inr (i j)) (endTime (b j) u) =
          B.outCollar (P.point j, halfLineMk (h j u)) ∧
        ((G.band (Sum.inr (i j)) (endTime (b j) u)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B.outCollar
            (P.point j, halfLineMk (h j u)) (P.vector j, 0) := fun j => by
    have hd : ∀ᶠ u in 𝓝[≥] (0 : ℝ), 0 < deriv (h j) u := nhdsWithin_le_nhds
      (((hh j).continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds (hpos j)))
    obtain ⟨a, ha, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hd.and (hev j))
    exact ⟨min a 1, ⟨lt_min ha one_pos, min_le_right _ _⟩,
      fun u hu => hsub ⟨hu.1, hu.2.trans (min_le_left _ _)⟩⟩
  choose a ha hint using hint
  have hmono : ∀ j, StrictMonoOn (h j) (Icc 0 (a j)) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hh j).continuous.continuousOn fun u hu =>
      (hint j u (interior_subset hu)).1
  have hhnn : ∀ j, ∀ u ∈ Icc 0 (a j), 0 ≤ h j u := fun j u hu =>
    (h0 j) ▸ (hmono j).monotoneOn (left_mem_Icc.2 (ha j).1.le) hu hu.1
  obtain ⟨η, hη, hK⟩ := hG.exists_height_ends hfree hproj fun j => (ha j).1
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η₁ > 0, ∀ j, η₁ ≤ h j (a j) := by
    refine ⟨(insert (1 : ℝ) (Finset.univ.image fun j => h j (a j))).min'
      (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun z hz => ?_, fun j =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact one_pos
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact h0 j ▸ hmono j (left_mem_Icc.2 (ha j).1.le) (right_mem_Icc.2 (ha j).1.le) (ha j).1
  refine ⟨min η η₁, lt_min hη hη₁, fun δ hδ hδη => ?_⟩
  rw [le_min_iff] at hδη
  set c : Y.Collar → B.carrier := B.outCollar ∘ Prod.map id (shrinkCoord δ) with hcdef
  have hc : IsOpenEmbedding c := (B.shrinkOut hδ).isOpenEmbedding_outCollar
  have hcd : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c :=
    (B.shrinkOut hδ).isLocalDiffeomorph_outCollar
  -- a point of a strand in the collar is at a short time of an end
  have key : ∀ {f t}, t ∈ G.domain f → G.curve f t ∈ range c →
      ∃ j, f = Sum.inr (i j) ∧ t ∈ Icc (0 : ℝ) 1 ∧ endTime (b j) t ∈ Ico 0 (a j) ∧
        ∀ z, G.curve f t = c (P.point j, z) →
          halfLineCoord (shrinkCoord δ z) = h j (endTime (b j) t) := by
    rintro f t ht ⟨q, hq⟩
    obtain ⟨hnl, -, hne⟩ := hK (Prod.map id (shrinkCoord δ) q)
      ((halfLineCoord_shrinkCoord_lt hδ _).trans_le hδη.1)
    obtain l | k := f
    · exact absurd hq.symm (hnl l t)
    obtain ⟨j, rfl, hjt⟩ := hne k t ht hq.symm
    refine ⟨j, rfl, ht, ⟨(endTime_mem ht).1, hjt⟩, fun z hz => ?_⟩
    have h1 := (hint j _ ⟨(endTime_mem ht).1, hjt.le⟩).2.1
    rw [endTime_endTime, hz] at h1
    have h2 := congrArg (fun p : Y.Collar => halfLineCoord p.2)
      (B.isOpenEmbedding_outCollar.injective h1)
    simpa [halfLineCoord_mk, max_eq_left (hhnn j _ ⟨(endTime_mem ht).1, hjt.le⟩)] using h2
  have hline' : ∀ {f t}, t ∈ G.domain f → G.curve f t ∈ range c → ∃ j z,
      f = Sum.inr (i j) ∧ t ∈ Icc (0 : ℝ) 1 ∧ endTime (b j) t ∈ Ico 0 (a j) ∧
        G.curve f t = c (P.point j, z) ∧
        halfLineCoord (shrinkCoord δ z) = h j (endTime (b j) t) := fun {f t} ht hm => by
    obtain ⟨j, rfl, ht', hjt, hz⟩ := key ht hm
    obtain ⟨⟨y, z⟩, hq⟩ := hm
    have h1 := (hint j _ ⟨hjt.1, hjt.2.le⟩).2.1
    rw [endTime_endTime, ← hq] at h1
    obtain rfl : y = P.point j := congrArg Prod.fst (B.isOpenEmbedding_outCollar.injective h1)
    exact ⟨j, z, rfl, ht', hjt, hq.symm, hz z hq.symm⟩
  refine ⟨⟨hc, hcd, (B.shrinkOut hδ).isOrientationReversing_outCollar, fun y => ?_,
    range_comp_subset_range _ _, fun j z => ?_, fun k p hp ⟨q, hq⟩ => ?_, fun l t ⟨q, hq⟩ => ?_,
    fun f t ht hm => ?_⟩, fun f t ht j z hz => ?_⟩
  · show B.outCollar (y, shrinkCoord δ 0) = _
    rw [shrinkCoord_zero hδ]
    rfl
  · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (ha j).1.le (hh j).continuous.continuousOn
      (show halfLineCoord (shrinkCoord δ z) ∈ Icc (h j 0) (h j (a j)) from
        ⟨(h0 j).trans_le (halfLineCoord_nonneg _),
          ((halfLineCoord_shrinkCoord_lt hδ z).le.trans hδη.2).trans (hη₁' j)⟩)
    refine Or.inl (mem_iUnion.2 ⟨Sum.inr (i j), endTime (b j) u,
      endTime_mem ⟨hu.1, hu.2.trans (ha j).2⟩, ?_⟩)
    rw [(hint j u hu).2.1, hu', halfLineMk_coord]
    rfl
  · exact (hK _ ((halfLineCoord_shrinkCoord_lt hδ q.2).trans_le hδη.1)).2.1 k p hp hq.symm
  · exact (hK _ ((halfLineCoord_shrinkCoord_lt hδ q.2).trans_le hδη.1)).1 l t hq.symm
  · obtain ⟨j, z, rfl, ht', hjt, hz, hzh⟩ := hline' ht hm
    -- near this time the arc runs along the line
    set g : ℝ → ℝ := fun u => h j (endTime (b j) u) with hgdef
    have hg : ContDiff ℝ ∞ g := (hh j).comp (contDiff_endTime _)
    have hgt : g t < δ := hzh.symm.trans_lt (halfLineCoord_shrinkCoord_lt hδ z)
    have hnear : ∀ᶠ u in 𝓝[Icc 0 1] t, 0 ≤ g u ∧ g u < δ ∧
        G.curve (Sum.inr (i j)) u = B.outCollar (P.point j, halfLineMk (g u)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((contDiff_endTime _).continuous.continuousAt.eventually (eventually_lt_nhds hjt.2)),
        nhdsWithin_le_nhds (hg.continuous.continuousAt.eventually (eventually_lt_nhds hgt))]
        with u hu hua hug
      have huI : endTime (b j) u ∈ Icc 0 (a j) := ⟨(endTime_mem hu).1, hua.le⟩
      refine ⟨hhnn j _ huI, hug, ?_⟩
      rw [← (hint j _ huI).2.1, endTime_endTime]
    obtain ⟨hg0, -, -⟩ := hnear.self_of_nhdsWithin ht'
    have hmk : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t)) :=
      ((contMDiffOn_halfLineMk (n := ∞) _ hg0).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt
    set e₁ : EuclideanSpace ℝ (Fin 1) :=
      mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t) (1 : ℝ) with he₁
    set w₁ : EuclideanSpace ℝ (Fin 1) := deriv g t • e₁ with hw₁
    have hs : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) (halfLineMk ∘ g) (Icc 0 1 ∩ g ⁻¹' Ici 0) t
        ((mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv g t))) :=
      hmk.comp t ((hg.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
        |>.hasMFDerivWithinAt) inter_subset_right
    have hs' : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) (halfLineMk ∘ g) (Icc 0 1) t
        ((mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv g t))) :=
      hs.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (hnear.mono fun u hu => hu.1))
    have hu1 : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc one_pos t ht').uniqueMDiffWithinAt
    have hvel : (G.velocity (Sum.inr (i j)) t :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) B.outCollar
          (P.point j, halfLineMk (g t)) ((0 : EuclideanSpace ℝ (Fin 2)), w₁) := by
      have heq : G.curve (Sum.inr (i j)) =ᶠ[𝓝[Icc 0 1] t]
          B.outCollar ∘ fun u => (P.point j, (halfLineMk ∘ g) u) :=
        hnear.mono fun u hu => hu.2.2
      show mfderivWithin 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr (i j))) (Icc 0 1) t (1 : ℝ) = _
      rw [heq.mfderivWithin_eq (heq.self_of_nhdsWithin ht'),
        ((B.isLocalDiffeomorph_outCollar.mdifferentiable (by
          simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt
          t ((hasMFDerivWithinAt_const (P.point j) _ _).prodMk hs')).mfderivWithin hu1]
      show differential (collarModel 2) (collarModel 2) B.outCollar _
        (0, mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (g t) ((1 : ℝ) • deriv g t)) = _
      rw [one_smul, hw₁]
      refine congrArg _ (congrArg (Prod.mk _) ?_)
      conv_lhs => rw [← mul_one (deriv g t), ← smul_eq_mul]
      exact map_smul _ _ _
    have hzg : shrinkCoord δ z = halfLineMk (g t) := by
      rw [← halfLineMk_coord (shrinkCoord δ z), hzh]
    obtain ⟨m, hm, hmd⟩ := exists_pos_mfderiv_shrink hδ (P.point j) z
    refine ⟨j, z, m⁻¹ • w₁, hz, hcol j, hvel.trans ?_, ?_⟩
    · show _ = mfderiv (collarModel 2) (collarModel 2) c (P.point j, z)
        ((0 : EuclideanSpace ℝ (Fin 2)), m⁻¹ • w₁)
      rw [hcdef, mfderiv_comp _ (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
        (hasMFDerivAt_prodShrink hδ _ _).mdifferentiableAt]
      show _ = differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, shrinkCoord δ z)
        (mfderiv (collarModel 2) (collarModel 2) (Prod.map id (shrinkCoord δ))
          (P.point j, z) (0, m⁻¹ • w₁))
      rw [hmd, hzg, smul_inv_smul₀ hm.ne']
    · have hH : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk (g t))
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
        ((EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp _
            (𝓡∂ 1).hasMFDerivAt
      have he : e₁ 0 = 1 := by
        have hc := hH.comp_hasMFDerivWithinAt (g t) hmk
        have hd : derivWithin (halfLineCoord ∘ halfLineMk) (Ici 0) (g t) = e₁ 0 := by
          rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, he₁]
          exact DFunLike.congr_fun (hc.mfderivWithin
            (uniqueDiffOn_Ici 0 _ hg0).uniqueMDiffWithinAt) (1 : ℝ)
        rw [← hd, derivWithin_congr (f := (id : ℝ → ℝ))
          (fun s (hs : s ∈ Ici 0) ↦ by rw [comp_apply, halfLineCoord_mk,
            max_eq_left (mem_Ici.1 hs)]; rfl)
          (by rw [comp_apply, halfLineCoord_mk, max_eq_left hg0]; rfl)]
        exact derivWithin_id _ _ (uniqueDiffOn_Ici 0 _ hg0)
      have hw0 : (m⁻¹ • w₁) 0 = m⁻¹ * deriv g t := by
        rw [hw₁, PiLp.smul_apply, PiLp.smul_apply, he, smul_eq_mul, smul_eq_mul, mul_one]
      have hgd : deriv g t =
          deriv (h j) (endTime (b j) t) * if b j = 0 then 1 else -1 :=
        (((hh j).differentiable (by simp) _).hasDerivAt.comp t (hasDerivAt_endTime _ t)).deriv
      have hdpos : 0 < deriv (h j) (endTime (b j) t) := (hint j _ ⟨hjt.1, hjt.2.le⟩).1
      have hb : (if P.starts j then (1 : ℝ) else -1) = if b j = 0 then 1 else -1 := by
        rw [← hsign j]; by_cases h : b j = 0 <;> simp [h]
      rw [hb, hw0, hgd]
      have := mul_pos (inv_pos.2 hm) hdpos
      split_ifs <;> linarith
  · obtain ⟨j', z', rfl, ht', hjt, hz', hzh⟩ := hline' ht (hz ▸ mem_range_self _)
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (hc.injective (hz.symm.trans hz'))
    obtain rfl := P.injective_point h1
    have hband := (hint j _ ⟨hjt.1, hjt.2.le⟩).2.2
    rw [endTime_endTime, ← hzh, halfLineMk_coord] at hband
    refine hband.trans ?_
    show _ = mfderiv (collarModel 2) (collarModel 2) (B.outCollar ∘ Prod.map id (shrinkCoord δ))
      (P.point j, z) (P.vector j, (0 : EuclideanSpace ℝ (Fin 1)))
    rw [mfderiv_comp _ (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
      (hasMFDerivAt_prodShrink hδ _ _).mdifferentiableAt, (hasMFDerivAt_prodShrink hδ _ _).mfderiv]
    show differential (collarModel 2) (collarModel 2) B.outCollar _ (P.vector j, 0) =
      differential (collarModel 2) (collarModel 2) B.outCollar _
        (P.vector j, mfderiv (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord δ) z 0)
    rw [map_zero]
    rfl

end Canon.Bordism

end
