import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CutPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReglueStep

/-!
# Cutting a collared graph along an embedded cube

The part of a collared graph in an embedded open cube is a tangle in the cube, with its free ends
at the crossings of the bottom face, and every isotopy of that tangle relative to its free ends
gives an isotopy of the graph that changes nothing outside the image of the cube.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {o : ManifoldOrientation I M} {δ : ℝ} (hφ : IsPositiveEmbedding o φ) (hT : IsCollared φ T δ)

namespace IsCutPieces

variable {P : RibbonPieces κ Coupon (𝓡 3) Space} {eL : Fin P.numLoops ≃ InsideLoop φ T}
  {eE : Fin P.numEdges ≃ CutSegment φ T} {eC : Fin P.numCoupons ≃ InsideCoupon φ T}
  (hP : IsCutPieces P eL eE eC) (hV : P.IsValid)

include hφ hT hP in
omit hV in
/-- A free end is outside the open cube and every other point is inside. -/
lemma proj_edge_mem_or (j : Fin P.numEdges) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (P.edge j u).proj ∈ modelBox ↔
      ¬∃ b : Fin 2, u = ((b : ℕ) : ℝ) ∧ ¬P.IsAttached (j, b) := by
  constructor
  · rintro hm ⟨b, rfl, hb⟩
    exact hb (hP.isAttached_of_mem hφ hT (mem_image_of_mem φ hm))
  · intro hn
    by_cases hi : u ∈ Ioo (0 : ℝ) 1
    · rw [← hφ.1.injective.mem_set_image (s := modelBox), hP.map_edge_proj hφ j hu]
      exact (eE j).2.1.mem _ (param_mem_Ioo j hi)
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, u = ((b : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · exact ⟨0, by simp [h0]⟩
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · exact ⟨1, by simp [h1]⟩
      exact absurd ⟨h0, h1⟩ hi
    obtain ⟨⟨c, p⟩, hp⟩ := not_not.1 fun h => hn ⟨b, rfl, h⟩
    rw [← hφ.1.injective.mem_set_image (s := modelBox),
      show (P.edge j ((b : ℕ) : ℝ)).proj = P.coupon c ((P.label c).portPoint p) from hp,
      hP.coupon_eq c _ ((P.label c).portPoint_mem p)]
    exact (eC c).2 _ ((P.label c).portPoint_mem p)

/-- The free parameters of the tangle of the pieces are the unattached ends. -/
lemma isFreeParam_iff (σ : hV.toGraph.Strand) (u : ℝ) :
    IsFreeParam hV.toGraph σ u ↔
      ∃ (j : Fin P.numEdges) (b : Fin 2), σ = Sum.inr j ∧ u = ((b : ℕ) : ℝ) ∧
        ¬P.IsAttached (j, b) := by
  constructor
  · rintro ⟨j, b, hσ, hu, k, hk⟩
    exact ⟨j, b, hσ, hu, hV.not_isAttached hk⟩
  · rintro ⟨j, b, hσ, hu, hb⟩
    refine ⟨j, b, hσ, hu, ?_⟩
    rcases hx : hV.toGraph.endpoint (j, b) with x | k
    · exact absurd ⟨x, hV.endPoint_eq_portAt hx⟩ hb
    · exact ⟨k, hx⟩

include hφ hT hP in
/-- The tangle of the pieces is cut out of the graph. -/
lemma isCutOut : IsCutOut φ T hV.toGraph where
  smooth := hφ.2.1
  injective := hφ.1.injective
  immersive x := (hφ.bijective_mfderiv x).1
  mem_or_free σ u hu := by
    rcases σ with i | j
    · left
      rw [← hφ.1.injective.mem_set_image (s := modelBox)]
      exact (hP.map_loop_proj i u).symm ▸ (eL i).2 u
    · rw [isFreeParam_iff]
      by_cases h : ∃ b : Fin 2, u = ((b : ℕ) : ℝ) ∧ ¬P.IsAttached (j, b)
      · obtain ⟨b, hb⟩ := h
        exact .inr ⟨j, b, rfl, hb⟩
      · exact .inl ((hP.proj_edge_mem_or hφ hT j hu).2 h)
  free_notMem σ u h hm := by
    obtain ⟨j, b, rfl, rfl, hb⟩ := (isFreeParam_iff hV σ u).1 h
    exact (hP.proj_edge_mem_or hφ hT j (arcEnd_mem_Icc b)).1 hm ⟨b, rfl, hb⟩
  coupon_mem c p hp := by
    rw [← hφ.1.injective.mem_set_image (s := modelBox)]
    exact (hP.coupon_eq c p hp).symm ▸ (eC c).2 p hp
  band_eq σ := by
    rcases σ with i | j
    · change Fin P.numLoops at i
      refine ⟨Sum.inl (eL i).1, fun u => 0 + 1 * u, by fun_prop, fun x => by simp,
        (hP.loopColour_eq i).symm, fun u _ => ⟨mem_univ _, ?_⟩⟩
      show T.1.band (Sum.inl (eL i).1) (0 + 1 * u) = tangentMap (𝓡 3) I φ (P.loop i u)
      rw [hP.loop_eq, tangentMap_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
        (loop_mem_range (eL := eL) i) (mem_univ u)]
    · change Fin P.numEdges at j
      refine ⟨(eE j).1.1, fun u => (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u,
        by fun_prop, fun x => ?_, (hP.edgeColour_eq j).symm,
        fun u hu => ⟨mapsTo_param j hu, ?_⟩⟩
      · have := ((hasDerivAt_id x).const_mul ((eE j).1.2.2 - (eE j).1.2.1)).const_add (eE j).1.2.1
        simp only [id_eq] at this
        rw [this.deriv, mul_one]
        exact sub_pos.2 (eE j).2.1.lt
      show _ = tangentMap (𝓡 3) I φ (P.edge j u)
      rw [hP.edge_eq, tangentMap_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
        (curve_mem_range (eE := eE) hφ j) hu]
  coupon_eq c := ⟨(eC c).1, (hP.label_eq c).symm, fun p hp => (hP.coupon_eq c p hp).symm⟩
  covered e t ht hm := by
    by_cases hloop : ∀ i, e = Sum.inl i → ∃ x, T.1.curve e x ∉ φ '' modelBox
    swap
    · push Not at hloop
      obtain ⟨i, rfl, hall⟩ := hloop
      obtain ⟨i', hi'⟩ := eL.surjective ⟨i, hall⟩
      refine ⟨Sum.inl i', t, mem_univ t, ?_⟩
      exact (hP.map_loop_proj i' t).trans (by rw [hi'])
    -- a segment beginning in the first period through the parameter, up to a period
    suffices ∃ (k : ℤ) (a b : ℝ), IsSegment φ T e a b ∧ a ∈ Ico (0 : ℝ) 1 ∧
        t + k ∈ Icc a b ∧ T.1.curve e (t + k) = T.1.curve e t by
      obtain ⟨k, a, b, hs, ha, htk, hcurve⟩ := this
      obtain ⟨j, hj⟩ := eE.surjective ⟨(e, a, b), hs, ha⟩
      have hd : 0 < b - a := sub_pos.2 hs.lt
      have hu : (t + k - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [htk.1]) hd.le, (div_le_one hd).2 (by linarith [htk.2])⟩
      refine ⟨Sum.inr j, _, hu, (hP.map_edge_proj hφ j hu).trans ?_⟩
      rw [hj]
      show T.1.curve e (a + (b - a) * ((t + k - a) / (b - a))) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, hcurve]
    by_cases hns : IsStop φ T e t
    · obtain ⟨i, rfl, hti⟩ := hns.resolve_left (not_not.2 hm)
      obtain ⟨b', rfl⟩ : ∃ b' : Fin 2, t = ((b' : ℕ) : ℝ) := by
        rcases hti with h | h
        exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
      obtain ⟨a, b, hs, hb⟩ := IsCollared.exists_segment_end hφ b' hm
      refine ⟨0, a, b, hs, ⟨(hs.subset (left_mem_Icc.2 hs.lt.le)).1,
        hs.lt.trans_le (hs.subset (right_mem_Icc.2 hs.lt.le)).2⟩, ?_, by simp⟩
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hs.lt.le]
    · obtain ⟨a, b, hs, hab⟩ := IsCollared.exists_segment hφ ht hns hloop
      rcases e with i | i
      · refine ⟨-⌊a⌋, a + (-⌊a⌋ : ℤ), b + (-⌊a⌋ : ℤ), hs.shift _, ?_, ?_, ?_⟩
        · constructor <;> push_cast <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]
        · exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
        · exact congrArg Bundle.TotalSpace.proj (T.1.band_inl_add_int i t _)
      · exact ⟨0, a, b, hs, ⟨(hs.subset (left_mem_Icc.2 hs.lt.le)).1,
          hs.lt.trans_le (hs.subset (right_mem_Icc.2 hs.lt.le)).2⟩,
          by simpa using Ioo_subset_Icc_self hab, by simp⟩
  coupon_covered c p hp hm := by
    obtain ⟨c₀, hc₀⟩ := eC.surjective ⟨c, fun q hq => hT.coupon_mem_image hφ hp hm hq⟩
    exact ⟨c₀, p, hp, (hP.coupon_eq c₀ p hp).trans (by rw [hc₀])⟩

include hφ hT hP in
/-- The tangle of the pieces is boxed. -/
lemma exists_isBoxed : ∃ δ', IsBoxed hV.toGraph δ' := by
  -- the circles and coupons stay off both collars, the arcs off the upper one
  have hproj : Continuous fun x : Space => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous
  obtain ⟨ε, ⟨hloop, hcoupon, harc⟩, hε⟩ := (((eventually_all.2 fun i =>
      eventually_lt_one_sub (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        (f := fun t => |(P.loop i t).proj 1|)
        (hproj.comp ((FiberBundle.continuous_proj _ _).comp
          (hV.isFramedLinkBand.smooth i).continuous)).continuousOn.abs fun t _ => by
          obtain ⟨z, hz, hze⟩ := (eL i).2 t
          obtain rfl : (P.loop i t).proj = z :=
            hφ.1.injective ((hP.map_loop_proj i t).trans hze.symm)
          exact hz 1).and ((eventually_all.2 fun c =>
      eventually_lt_one_sub (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1))
        (f := fun p => |P.coupon c p 1|)
        (hproj.comp (hV.toGraph.smooth_coupon c).continuous).continuousOn.abs fun p hp => by
          obtain ⟨z, hz, he⟩ := (eC c).2 p hp
          obtain rfl : P.coupon c p = z := hφ.1.injective ((hP.coupon_eq c p hp).trans he.symm)
          exact hz 1).and (eventually_all.2 fun j =>
      eventually_lt_one_sub (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        (f := fun t => (P.edge j t).proj 1)
        (hproj.comp_continuousOn ((FiberBundle.continuous_proj _ _).comp_continuousOn
          (hV.toGraph.smooth_edge j).continuousOn)) fun t ht => by
          obtain ⟨z, hz, he⟩ := (eE j).2.1.mem_closedBox hφ.1.continuous (param_mem j ht)
          obtain rfl : (P.edge j t).proj = z :=
            hφ.1.injective ((hP.map_edge_proj hφ j ht).trans he.symm)
          exact (hT.strand_mem _ _ (mapsTo_param j ht) _ hz
            (hP.map_edge_proj hφ j ht).symm).2.2))).and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  refine ⟨min ε δ, lt_min hε' hT.pos, fun i t => ⟨?_, ?_⟩, fun c p hp => ?_, fun j t ht => ?_,
    fun j b hb => ?_, fun j t ht hle => ?_⟩
  · rw [← hφ.1.injective.mem_set_image (s := modelBox)]
    exact (hP.map_loop_proj i t).symm ▸ (eL i).2 t
  · have hper : P.loop i t = P.loop i (Int.fract t) := by
      have := (hV.toGraph.band_inl_add_int i (Int.fract t) ⌊t⌋).symm
      rwa [Int.fract_add_floor, eq_comm] at this
    show |(P.loop i t).proj 1| < _
    rw [hper]
    exact (hloop i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans_le
      (by linarith [min_le_left ε δ])
  · obtain ⟨z, hz, he⟩ := (eC c).2 p hp
    have hz' : P.coupon c p = z := hφ.1.injective ((hP.coupon_eq c p hp).trans he.symm)
    exact ⟨show P.coupon c p ∈ modelBox from hz' ▸ hz,
      (hcoupon c p hp).trans_le (by linarith [min_le_left ε δ])⟩
  · refine (hP.proj_edge_mem_or hφ hT j (Ioo_subset_Icc_self ht)).2 ?_
    rintro ⟨b, rfl, -⟩
    fin_cases b <;> simp at ht
  · have hb' : ¬P.IsAttached (j, b) := by
      obtain ⟨k, hk⟩ := hb
      exact hV.not_isAttached hk
    have hI := arcEnd_mem_Icc b
    have hn := (hP.proj_edge_mem_or hφ hT j hI).1.mt fun h => h ⟨b, rfl, hb'⟩
    set t := (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * ((b : ℕ) : ℝ)
    have htd : t ∈ T.1.domain (eE j).1.1 := mapsTo_param j hI
    have hcl := (eE j).2.1.mem_closedBox hφ.1.continuous (param_mem j hI)
    have hmap := hP.map_edge_proj hφ j hI
    obtain ⟨z, hz, he, hz1, hz0, hz2⟩ := hT.exists_crossing_point htd hcl
      (by rw [← hmap, hφ.1.injective.mem_set_image]; exact hn)
    obtain rfl : (P.edge j ((b : ℕ) : ℝ)).proj = z := hφ.1.injective (hmap.trans he.symm)
    exact ⟨hz0, show |(P.edge j ((b : ℕ) : ℝ)).proj 1| = 1 by rw [hz1, abs_neg, abs_one],
      (hT.collar _ t htd _ hz hmap.symm (by rw [hz1]; linarith [hT.pos])).1⟩
  · change Fin P.numEdges at j
    change _ ≤ |(P.edge j t).proj 1| at hle
    set x := (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * t with hx
    set d := (eE j).1.2.2 - (eE j).1.2.1
    have hd : 0 < d := sub_pos.2 (eE j).2.1.lt
    obtain ⟨z, hz, he⟩ := (eE j).2.1.mem_closedBox hφ.1.continuous (param_mem j ht)
    obtain rfl : (P.edge j t).proj = z :=
      hφ.1.injective ((hP.map_edge_proj hφ j ht).trans he.symm)
    obtain ⟨hz2, v, w, hv, hw, hv1, hw2, hpos⟩ := hT.collar (eE j).1.1 x (mapsTo_param j ht) _ hz
      (hP.map_edge_proj hφ j ht).symm (by
        rcases le_abs'.1 hle with h | h
        · linarith [min_le_right ε δ]
        · linarith [min_le_left ε δ, harc j t ht])
    have hinj : Injective (mfderiv (𝓡 3) I φ (P.edge j t).proj) := (hφ.bijective_mfderiv _).1
    have hspeed : speed hV.toGraph (Sum.inr j) t = d • v := by
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (P.edge j u).proj) (Icc 0 1) t (1 : ℝ) : Space) = _
      rw [hP.edge_eq] at hinj hv ⊢
      have := smul_velocity_eq hφ.2.1 hφ.1 hφ.bijective_mfderiv (mapsTo_param (eE := eE) j)
        (curve_mem_range (eE := eE) hφ j) ht ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
      let L : Space →L[ℝ] E := differential (𝓡 3) I φ
        (liftBand φ T (eE j).1.1 (eE j).1.2.1 d t).proj
      refine hinj ?_
      show L _ = L (d • v)
      rw [map_smul, show L v = (T.1.velocity (eE j).1.1 x : E) from hv.symm]
      exact this.symm
    have hframe : ((P.edge j t).2 : Space) = w := by
      refine hinj ?_
      have hb2 : tangentMap (𝓡 3) I φ (P.edge j t) = T.1.band (eE j).1.1 x := by
        rw [hP.edge_eq, tangentMap_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
          (curve_mem_range (eE := eE) hφ j) ht]
      exact (congrArg (fun q : TangentBundle I M => (q.2 : E)) hb2).trans hw
    have hcoord : ∀ k, coord k (P.edge j t) = w k := fun k =>
      congrArg (fun a : Space => a k) hframe
    refine ⟨hz2, ?_, ?_, ?_⟩
    · rw [hspeed]
      simp [hv1, hd.ne']
    · show coord 2 (P.edge j t) = 0
      rw [hcoord]
      exact hw2
    · show 0 < speed hV.toGraph (Sum.inr j) t 0 * coord 1 (P.edge j t) -
        speed hV.toGraph (Sum.inr j) t 1 * coord 0 (P.edge j t)
      rw [hspeed, hcoord, hcoord]
      have := mul_pos hd hpos
      simp only [PiLp.smul_apply, smul_eq_mul]
      linarith

end IsCutPieces

include hφ hT in
/-- A collared graph has a boxed tangle cut out of it by the embedding. -/
theorem IsCollared.exists_isCutOut :
    ∃ (G : Tangle κ Coupon) (δ' : ℝ), IsBoxed G δ' ∧ IsCutOut φ T G := by
  obtain ⟨P, eL, eE, eC, hP⟩ := exists_isCutPieces hφ hT
  obtain ⟨δ', hbox⟩ := hP.exists_isBoxed hφ hT (hP.isValid hφ hT)
  exact ⟨_, δ', hbox, hP.isCutOut hφ hT (hP.isValid hφ hT)⟩

end Canon.Skein.RibbonTangle

end
