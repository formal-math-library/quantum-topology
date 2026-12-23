import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CutPieces

/-!
# Gluing two collared graphs along a cube

Two closed graphs collared along an embedded cube that show the same next to its bottom face can
be glued: the first outside the closed cube and the second inside make a closed graph.

## Main results

* `Canon.Skein.RibbonTangle.exists_glue`.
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
  {φ : Space → M} {o : ManifoldOrientation I M} {T S : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {δ δ' η : ℝ}

namespace IsCollared

variable (hT : IsCollared φ T δ)
include hT

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A ribbon point in the closed cube is off the sides and the top. -/
lemma mem_of_mem_ribbonSet {z : Space} (hz : z ∈ closedBox)
    (hm : φ z ∈ (RibbonPicture.ofGraph T.1).ribbonSet) : |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1 := by
  obtain ⟨d, ⟨e, t, ht, r, -, rfl⟩, he⟩ := hm
  exact hT.strand_mem e t ht z hz he

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A point of a strand over the low part of the cube is inside the parameters of the strand. -/
lemma domain_mem_nhds_of_low {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e) {z : Space}
    (hz : z ∈ closedBox) (he : φ z = T.1.curve e t) (hle : z 1 ≤ -1 + δ) :
    T.1.domain e ∈ 𝓝 t := by
  rcases e with i | i
  · exact univ_mem
  by_cases hi : t ∈ Ioo (0 : ℝ) 1
  · exact mem_of_superset (Ioo_mem_nhds hi.1 hi.2) Ioo_subset_Icc_self
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd h hi]
  obtain ⟨⟨c, p⟩, hp⟩ := T.1.exists_endpoint_eq_inl T.2 (i, b)
  have := (hT.coupon_mem c _ ((T.1.label c).portPoint_mem p) z hz
    ((T.1.attached i b c p hp).2.2.1.symm.trans he.symm)).2
  linarith

/-- The graph meets a low horizontal slice of the cube at finitely many points. -/
lemma finite_inter_slice (hφ : IsPositiveEmbedding o φ) (hη : η ≤ δ) :
    (φ '' {z ∈ closedBox | z 1 = -1 + η} ∩ (RibbonPicture.ofGraph T.1).ribbonSet).Finite := by
  set L : Set M := φ '' {z ∈ closedBox | z 1 = -1 + η}
  have hL : IsClosed L := (((isCompact_closedBox.inter_right
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous
      continuous_const)).image hφ.1.continuous)).isClosed
  have hfin : ∀ e, (Icc (0 : ℝ) 1 ∩ T.1.curve e ⁻¹' L).Finite := fun e => by
    have hsub : Icc (0 : ℝ) 1 ⊆ T.1.domain e := by
      rcases e with i | i
      exacts [subset_univ _, Subset.rfl]
    by_contra hinf
    obtain ⟨t, htI, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      isCompact_Icc inter_subset_left
    obtain ⟨-, z, ⟨hz, hz1⟩, he⟩ := isClosed_iff_clusterPt.1
      (((T.1.contMDiffOn_curve e).continuousOn.mono hsub).preimage_isClosed_of_isClosed
        isClosed_Icc hL) t hacc.clusterPt
    have hle : z 1 ≤ -1 + δ := by rw [hz1]; linarith
    obtain ⟨zf, v, hv, hzt, -, hnear, hslope⟩ := hT.exists_height_slope hφ
      (hT.domain_mem_nhds_of_low (hsub htI) hz he hle) hz he hle
    refine accPt_iff_frequently_nhdsNE.1 hacc ?_
    filter_upwards [hslope.eventually (isOpen_ne.mem_nhds hv), hnear.filter_mono nhdsWithin_le_nhds]
      with x hs hx hmem
    obtain ⟨y, ⟨-, hy1⟩, hye⟩ := hmem.2
    rw [← hx] at hye
    rw [hφ.1.injective hye] at hy1
    refine hs ?_
    rw [slope_def_field, hzt, hy1, hz1, sub_self, zero_div]
  refine (finite_iUnion fun e => (hfin e).image (T.1.curve e)).subset ?_
  rintro _ ⟨hxL, d, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
  change T.1.curve e t ∈ L at hxL
  rcases e with i | i
  · refine mem_iUnion.2 ⟨Sum.inl i, Int.fract t, ?_, ?_⟩
    · refine ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      show T.1.curve (Sum.inl i) (Int.fract t) ∈ L
      rwa [show T.1.curve (Sum.inl i) (Int.fract t) = T.1.curve (Sum.inl i) t from
        congrArg Bundle.TotalSpace.proj (by
          rw [← T.1.band_inl_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor])]
    · exact congrArg Bundle.TotalSpace.proj
        (by rw [← T.1.band_inl_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor] :
          T.1.band (Sum.inl i) (Int.fract t) = T.1.band (Sum.inl i) t)
  · exact mem_iUnion.2 ⟨Sum.inr i, t, ⟨ht, hxL⟩, rfl⟩

/-- The graph leaves the part of the open cube above a low slice only through that slice. -/
lemma closure_inter_subset (hφ : IsPositiveEmbedding o φ) (hη : 0 ≤ η) :
    closure ((RibbonPicture.ofGraph T.1).ribbonSet ∩ φ '' (modelBox ∩ {z | -1 + η < z 1})) ∩
        (RibbonPicture.ofGraph T.1).ribbonSet ⊆
      φ '' (modelBox ∩ {z | -1 + η < z 1}) ∪
        φ '' {z ∈ closedBox | z 1 = -1 + η} ∩ (RibbonPicture.ofGraph T.1).ribbonSet := by
  rintro x ⟨hx, hxT⟩
  have hK : IsClosed (φ '' (closedBox ∩ {z | -1 + η ≤ z 1})) := ((isCompact_closedBox.inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous)).image
      hφ.1.continuous).isClosed
  obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := closure_minimal (inter_subset_right.trans
    (image_mono (inter_subset_inter modelBox_subset_closedBox
      fun z (h : -1 + η < z 1) => show -1 + η ≤ z 1 from h.le))) hK hx
  obtain ⟨h0, h2, h1⟩ := hT.mem_of_mem_ribbonSet hz hxT
  rcases (show -1 + η ≤ z 1 from hz1).eq_or_lt with h | h
  · exact .inr ⟨⟨z, ⟨hz, h.symm⟩, rfl⟩, hxT⟩
  · refine .inl (mem_image_of_mem φ ⟨fun j => ?_, h⟩)
    fin_cases j
    · exact h0
    · exact abs_lt.2 ⟨show (-1 : ℝ) < z 1 by linarith, h1⟩
    · exact h2

end IsCollared

/-- Two closed graphs collared along a cube with the same picture next to its bottom face can be
glued: the first outside the closed cube and the second inside make a closed graph. -/
theorem exists_glue (hφ : IsPositiveEmbedding o φ) (hT : IsCollared φ T δ)
    (hS : IsCollared φ S δ') {ε : ℝ} (hε : 0 < ε)
    (h : (RibbonPicture.ofGraph T.1).restrict (φ '' bottomSlab ε) =
      (RibbonPicture.ofGraph S.1).restrict (φ '' bottomSlab ε)) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M,
      Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points (φ '' closedBox) ∧
      RibbonPicture.ofGraph T'.1 =
        ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
          ((RibbonPicture.ofGraph S.1).restrict (φ '' closedBox)) := by
  set P := RibbonPicture.ofGraph T.1
  set Q := RibbonPicture.ofGraph S.1
  set η := min (min ε 1) (min δ δ') / 2
  have hmin : 0 < min (min ε 1) (min δ δ') := lt_min (lt_min hε one_pos) (lt_min hT.pos hS.pos)
  have hη : 0 < η := half_pos hmin
  have hlt : η < min (min ε 1) (min δ δ') := half_lt_self hmin
  obtain ⟨⟨hηε, hη1⟩, hηT, hηS⟩ : (η < ε ∧ η < 1) ∧ η < δ ∧ η < δ' := by
    simpa [lt_min_iff] using hlt
  set U := φ '' (modelBox ∩ {z | -1 + η < z 1})
  set L := φ '' {z ∈ closedBox | z 1 = -1 + η}
  have hU : IsOpen U := hφ.1.isOpenMap _ (isOpen_modelBox.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous))
  have hUK : U ⊆ φ '' closedBox :=
    image_mono (inter_subset_left.trans modelBox_subset_closedBox)
  have hLU : Disjoint L U := by
    rw [disjoint_left]
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ ⟨y, ⟨-, hy⟩, hye⟩
    rw [hφ.1.injective hye] at hy
    exact absurd (show -1 + η < z 1 from hy) (by rw [hz]; exact lt_irrefl _)
  -- the ribbons agree in the slab
  have hslab : ∀ d : RibbonPoint κ I M,
      d.framed.proj ∈ φ '' bottomSlab ε → (d ∈ P.ribbons ↔ d ∈ Q.ribbons) :=
    fun d hd => ⟨fun hP => ((Set.ext_iff.1 (congrArg Prod.fst h) d).1 ⟨hP, hd⟩).1,
      fun hQ => ((Set.ext_iff.1 (congrArg Prod.fst h) d).2 ⟨hQ, hd⟩).1⟩
  have hLS : ∀ x ∈ L, x ∈ φ '' bottomSlab ε := by
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    exact mem_image_of_mem φ ⟨hz, by rw [hz1]; linarith⟩
  have hX : Q.ribbonSet ∩ L ⊆ L ∩ P.ribbonSet := by
    rintro _ ⟨⟨d, hd, rfl⟩, hL⟩
    exact ⟨hL, d, (hslab d (hLS _ hL)).2 hd, rfl⟩
  obtain ⟨X, hXeq⟩ := (hT.finite_inter_slice hφ hηT.le).exists_finset_coe
  have hXU : Disjoint (X : Set M) U := hXeq ▸ hLU.mono_left inter_subset_left
  -- the coupons are inside or away
  have hcoupon : ∀ {R : ClosedEmbeddedRibbonGraph κ Coupon I M} {θ : ℝ}, IsCollared φ R θ →
      η < θ → ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, R.1.coupon c p ∈ U) ∨
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, R.1.coupon c p ∉ U ∪ X := by
    intro R θ hR hθ c
    have hin : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, R.1.coupon c p ∈ φ '' closedBox →
        R.1.coupon c p ∈ U := by
      rintro p hp ⟨z, hz, he⟩
      obtain ⟨h1, h2⟩ := hR.coupon_mem c p hp z hz he.symm
      exact he ▸ mem_image_of_mem φ ⟨h1, show -1 + η < z 1 by linarith⟩
    refine or_iff_not_imp_right.2 fun hn p hp => ?_
    push Not at hn
    obtain ⟨q, hq, hqm⟩ := hn
    have hqK : R.1.coupon c q ∈ φ '' closedBox := by
      rcases hqm with hqm | hqm
      · exact hUK hqm
      · exact image_mono (fun z hz => hz.1) (hXeq.subset hqm).1
    exact hin p hp (image_mono modelBox_subset_closedBox (hR.coupon_mem_image hφ hq
      (image_mono inter_subset_left (hin q hq hqK)) hp))
  obtain ⟨T', hT'⟩ := RibbonPicture.exists_glue T S.1 hU X hXU
    (by rw [hXeq]; exact hT.closure_inter_subset hφ hη.le)
    (fun x hx => by
      rcases hS.closure_inter_subset hφ hη.le hx with hm | ⟨hL, hQ⟩
      · exact .inl hm
      · exact .inr (hXeq.symm ▸ hX ⟨hQ, hL⟩))
    (hcoupon hT hηT) (hcoupon hS hηS) (fun i b k _ => (Fin.cast S.2 k).elim0) fun x hx => by
      rw [Finset.mem_coe.symm, hXeq] at hx
      obtain ⟨⟨z, ⟨hz, hz1⟩, rfl⟩, hxP⟩ := hx
      obtain ⟨h0, h2, h1⟩ := hT.mem_of_mem_ribbonSet hz hxP
      refine ⟨φ '' (modelBox ∩ {y | y 1 < -1 + ε}), hφ.1.isOpenMap _ (isOpen_modelBox.inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous continuous_const)),
        mem_image_of_mem φ ⟨fun j => ?_, show z 1 < -1 + ε by rw [hz1]; linarith⟩,
        fun d hd => hslab d (image_mono ?_ hd)⟩
      · fin_cases j
        exacts [h0, abs_lt.2 ⟨show (-1 : ℝ) < z 1 by rw [hz1]; linarith, h1⟩, h2]
      · exact fun y hy => ⟨modelBox_subset_closedBox hy.1, show y 1 ≤ -1 + ε from le_of_lt hy.2⟩
  -- outside `U` and in the closed cube both show the same
  have hlow : ∀ {R : ClosedEmbeddedRibbonGraph κ Coupon I M} {θ : ℝ}, IsCollared φ R θ →
      ∀ d ∈ (RibbonPicture.ofGraph R.1).ribbons, d.framed.proj ∈ φ '' closedBox →
        d.framed.proj ∉ U → d.framed.proj ∈ φ '' bottomSlab ε := by
    rintro R θ hR d hd ⟨z, hz, he⟩ hn
    obtain ⟨h0, h2, h1⟩ := hR.mem_of_mem_ribbonSet hz ⟨d, hd, he.symm⟩
    refine he ▸ mem_image_of_mem φ ⟨hz, ?_⟩
    by_contra hlt'
    refine hn (he ▸ mem_image_of_mem φ ⟨fun j => ?_, show -1 + η < z 1 by linarith⟩)
    fin_cases j
    exacts [h0, abs_lt.2 ⟨show (-1 : ℝ) < z 1 by linarith, h1⟩, h2]
  refine ⟨T', ?_, hT'.trans (Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩))⟩
  · rw [disjoint_left]
    rintro x (⟨d, hd, rfl⟩ | hx) hK
    · exact hd.2 hK
    simp only [mem_iUnion] at hx
    obtain ⟨_, ⟨⟨c, rfl⟩, p, hp⟩, q, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := hK
    exact hp (image_mono modelBox_subset_closedBox (hT.coupon_mem_image hφ q.2
      ⟨z, (hT.coupon_mem c q.1 q.2 z hz he.symm).1, he⟩ p.2))
  · rintro (⟨hd, hn⟩ | ⟨hd, hm⟩)
    · by_cases hK : d.framed.proj ∈ φ '' closedBox
      · exact .inr ⟨(hslab d (hlow hT d hd hK hn)).1 hd, hK⟩
      · exact .inl ⟨hd, hK⟩
    · exact .inr ⟨hd, hUK hm⟩
  · rintro (⟨hd, hn⟩ | ⟨hd, hK⟩)
    · exact .inl ⟨hd, fun hm => hn (hUK hm)⟩
    · by_cases hm : d.framed.proj ∈ U
      · exact .inr ⟨hd, hm⟩
      · exact .inl ⟨(hslab d (hlow hS d hd hK hm)).2 hd, hm⟩
  · rintro (⟨⟨c, rfl⟩, p, hp⟩ | ⟨hc, p, hp⟩)
    · refine .inl ⟨⟨c, rfl⟩, p, fun ⟨z, hz, he⟩ => hp ?_⟩
      obtain ⟨h1, h2⟩ := hT.coupon_mem c p.1 p.2 z hz he.symm
      exact ⟨z, ⟨h1, show -1 + η < z 1 by linarith⟩, he⟩
    · exact .inr ⟨hc, p, hUK hp⟩
  · rintro (⟨hc, p, hp⟩ | ⟨⟨c, rfl⟩, p, ⟨z, hz, he⟩⟩)
    · exact .inl ⟨hc, p, fun hm => hp (hUK hm)⟩
    · obtain ⟨h1, h2⟩ := hS.coupon_mem c p.1 p.2 z hz he.symm
      exact .inr ⟨⟨c, rfl⟩, p, z, ⟨h1, show -1 + η < z 1 by linarith⟩, he⟩

end Canon.Skein.RibbonTangle

end
