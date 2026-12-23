import Canon.Other.Proofs.Lemmas.Manifold.StraightCollar
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Collars in which the strands of a graph end straight

A coloured ribbon graph in a bordism of surfaces that ends at framed points of the outgoing
boundary has a collar of that boundary, with the given parametrisation, that meets no coupon and
that the strands cross exactly in the vertical lines over the points, each in its direction.

## Main definitions

* `Canon.EndPoints`: framed, directed, coloured points of a surface at which a graph may end;
* `Canon.Bordism.HasGraphEnds`, `Canon.Bordism.HasStraightEnds`.

## Main results

* `Canon.Bordism.HasGraphEnds.exists_straightEnds`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

universe u v

/-- Points of a surface with non-zero vectors, colours and directions, at which a graph may end. -/
structure EndPoints (κ : Type u) (Y : ClosedOrientedManifold 2) where
  /-- The number of points. -/
  num : ℕ
  /-- The points. -/
  point : Fin num → Y.carrier
  injective_point : Injective point
  /-- The framing vectors of the arcs at the points. -/
  vector : Fin num → EuclideanSpace ℝ (Fin 2)
  vector_ne_zero : ∀ j, vector j ≠ 0
  /-- The directions: `true` where the arc starts at the point. -/
  starts : Fin num → Bool
  /-- The colours of the arcs. -/
  colour : Fin num → κ

namespace Bordism

open Canon.Manifold

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} (B : Bordism X Y)
  (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier) (P : EndPoints κ Y)

/-- The free ends of `G` lie on the boundary of `B`, and `G` meets the outgoing boundary only in
the points of `P`: each is an end of an arc, transversal to the boundary, of the colour, direction
and framing given by `P`, the last up to a positive factor. -/
structure HasGraphEnds : Prop where
  free_mem_boundary : ∀ i b e, G.endpoint (i, b) = Sum.inr e →
    (G.edge i ((b : ℕ) : ℝ)).proj ∈ (collarModel 2).boundary B.carrier
  mem_image : ∀ y, B.outFace y ∈ G.image → y ∈ range P.point
  marked : ∀ j, ∃ i b e, G.endpoint (i, b) = Sum.inr e ∧ G.edgeColour i = P.colour j ∧
    (G.edge i ((b : ℕ) : ℝ)).proj = B.outFace (P.point j) ∧
    G.velocity (Sum.inr i) ((b : ℕ) : ℝ) ∉
      range (differential (𝓡 2) (collarModel 2) B.outFace (P.point j)) ∧
    (∃ a : ℝ, 0 < a ∧ (G.edge i ((b : ℕ) : ℝ)).2 =
      a • differential (𝓡 2) (collarModel 2) B.outFace (P.point j) (P.vector j)) ∧
    decide (b = 0) = P.starts j

/-- The collar `c` of the outgoing boundary parametrises it as the given one, lies in its range,
meets no coupon and meets the strands in the vertical lines over the points of `P`, which run
inwards where they start and outwards elsewhere. -/
structure HasStraightEnds (c : Y.Collar → B.carrier) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  isLocalDiffeomorph : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c
  isOrientationReversing : IsOrientationReversing Y.collarOrientation B.orientation c
  face : ∀ y, c (y, 0) = B.outFace y
  range_subset : range c ⊆ range B.outCollar
  line_mem : ∀ j z, c (P.point j, z) ∈ G.image
  coupon_notMem : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p ∉ range c
  loop_notMem : ∀ l t, G.curve (Sum.inl l) t ∉ range c
  strand : ∀ e, ∀ t ∈ G.domain e, G.curve e t ∈ range c →
    ∃ j z, ∃ w : EuclideanSpace ℝ (Fin 1),
      G.curve e t = c (P.point j, z) ∧ G.strandColour e = P.colour j ∧
      G.velocity e t = differential (collarModel 2) (collarModel 2) c
        (P.point j, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
      0 < (if P.starts j then (1 : ℝ) else -1) * w 0

variable {B G P}

/-- The time counted from an end of an arc. -/
def endTime (b : Fin 2) (t : ℝ) : ℝ := if b = 0 then t else 1 - t

lemma endTime_endTime (b : Fin 2) (t : ℝ) : endTime b (endTime b t) = t := by
  rw [endTime, endTime]; split_ifs <;> ring

lemma endTime_mem {b : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : endTime b t ∈ Icc (0 : ℝ) 1 := by
  rw [endTime]; split_ifs <;> constructor <;> linarith [ht.1, ht.2]

lemma endTime_zero (b : Fin 2) : endTime b 0 = ((b : ℕ) : ℝ) := by
  fin_cases b <;> simp [endTime]

lemma contDiff_endTime (b : Fin 2) : ContDiff ℝ ∞ (endTime b) := by
  unfold endTime; split_ifs <;> fun_prop

lemma hasDerivAt_endTime (b : Fin 2) (t : ℝ) :
    HasDerivAt (endTime b) (if b = 0 then 1 else -1) t := by
  unfold endTime
  split_ifs
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

/-- Low in the collar a graph with ends consists of short pieces of the arcs that end there. -/
theorem HasGraphEnds.exists_height_ends (hG : B.HasGraphEnds G P)
    {i : Fin P.num → Fin G.numEdges} {b : Fin P.num → Fin 2} {e : Fin P.num → Fin G.numEnds}
    (hfree : ∀ j, G.endpoint (i j, b j) = Sum.inr (e j))
    (hproj : ∀ j, G.curve (Sum.inr (i j)) ((b j : ℕ) : ℝ) = B.outFace (P.point j))
    {a : Fin P.num → ℝ} (ha : ∀ j, 0 < a j) :
    ∃ η > 0, ∀ q : Y.Collar, halfLineCoord q.2 < η →
      (∀ l t, G.curve (Sum.inl l) t ≠ B.outCollar q) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p ≠ B.outCollar q) ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, G.curve (Sum.inr k) t = B.outCollar q →
        ∃ j, i j = k ∧ endTime (b j) t < a j := by
  have hcurve : ∀ k, ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (G.curve (Sum.inr k)) (Icc 0 1) :=
    fun k => (Bundle.contMDiff_proj (TangentSpace (collarModel 2))).comp_contMDiffOn
      (G.smooth_edge k)
  have hbmem : ∀ j, ((b j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (b j).isLt⟩
  -- what is left of the graph stays away from the boundary
  let rest : Fin G.numEdges → Set ℝ := fun k =>
    {t ∈ Icc (0 : ℝ) 1 | ∀ j, i j = k → a j ≤ endTime (b j) t}
  let K : Set B.carrier := (⋃ l, G.curve (Sum.inl l) '' univ) ∪
    (⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1) ∪ ⋃ k, G.curve (Sum.inr k) '' rest k
  have hloop : ∀ l, range (G.curve (Sum.inl l)) = G.curve (Sum.inl l) '' Icc 0 1 := by
    intro l
    refine Subset.antisymm ?_ (image_subset_range _ _)
    have hper : Periodic (G.curve (Sum.inl l)) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj (G.isFramedLinkBand.periodic l t)
    exact (hper.image_Icc one_pos 0).symm.subset.trans (by simp)
  have hK : IsCompact K := by
    refine ((isCompact_iUnion fun l => ?_).union (isCompact_iUnion fun c => ?_)).union
      (isCompact_iUnion fun k => ?_)
    · rw [image_univ, hloop]
      exact isCompact_Icc.image ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.comp
        (G.isFramedLinkBand.smooth l).continuous)
    · exact isCompact_Icc.image (G.smooth_coupon c).continuous
    · refine IsCompact.image_of_continuousOn ?_ ((hcurve k).continuousOn.mono fun t ht => ht.1)
      refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
      exact isClosed_Icc.inter (by
        show IsClosed {t : ℝ | ∀ j, i j = k → a j ≤ endTime (b j) t}
        simp only [ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (contDiff_endTime _).continuous)
  have hKout : ∀ y, B.outFace y ∉ K := by
    intro y hy
    obtain ⟨j, rfl⟩ := hG.mem_image y (by
      rcases hy with (hy | hy) | hy
      · obtain ⟨l, t, -, e⟩ := mem_iUnion.1 hy
        exact Or.inl (mem_iUnion.2 ⟨Sum.inl l, t, mem_univ t, e⟩)
      · exact Or.inr hy
      · obtain ⟨k, t, ht, e⟩ := mem_iUnion.1 hy
        exact Or.inl (mem_iUnion.2 ⟨Sum.inr k, t, ht.1, e⟩))
    have hj : G.curve (Sum.inr (i j)) ((b j : ℕ) : ℝ) =
        B.outFace (P.point j) := (hproj j)
    rcases hy with (hy | hy) | hy
    · obtain ⟨l, t, -, e⟩ := mem_iUnion.1 hy
      exact G.loop_ne_edge l (i j) t _ (hbmem j) (e.trans hj.symm)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hy
      rw [← hj] at hc
      exact G.end_notMem_coupon _ _ _ (hfree j) c hc
    · obtain ⟨k, t, ⟨ht, ht'⟩, e⟩ := mem_iUnion.1 hy
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (G.injOn_edge (x₁ := (k, t))
        (x₂ := (i j, ((b j : ℕ) : ℝ))) ht (hbmem j) (e.trans hj.symm))
      have := ht' j rfl
      rw [← endTime_zero (b j), endTime_endTime] at this
      linarith [ha j]
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ q : Y.Collar, halfLineCoord q.2 < η →
      B.outCollar q ∉ K := by
    let L : Set Y.Collar :=
      B.outCollar ⁻¹' K ∩ {q | halfLineCoord q.2 ≤ 1}
    have hL : IsCompact L := by
      refine ((isCompact_univ (X := Y.carrier)).prod
        (isCompact_Icc.image continuous_halfLineMk (s := Icc (0 : ℝ) 1))).of_isClosed_subset
        ((hK.isClosed.preimage B.isOpenEmbedding_outCollar.continuous).inter
          (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const))
        fun q hq => ⟨mem_univ _, halfLineCoord q.2, ⟨halfLineCoord_nonneg _, hq.2⟩,
          halfLineMk_coord _⟩
    rcases L.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq h => (he ▸ ⟨h, hq.le⟩ : q ∈ (∅ : Set Y.Collar))⟩
    · obtain ⟨m, hm, hmin⟩ := hL.exists_isMinOn hne
        (continuous_halfLineCoord.comp continuous_snd).continuousOn
      have hm0 : 0 < halfLineCoord m.2 := by
        refine lt_of_le_of_ne (halfLineCoord_nonneg _) fun h0 => hKout m.1 ?_
        show B.outCollar (m.1, 0) ∈ K
        rw [← halfLineCoord_eq_zero.1 h0.symm]
        exact hm.1
      refine ⟨min 1 (halfLineCoord m.2), lt_min one_pos hm0, fun q hq h => ?_⟩
      exact absurd (hmin (show q ∈ L from ⟨h, (hq.trans_le (min_le_left _ _)).le⟩))
        (not_le.2 (hq.trans_le (min_le_right _ _)))
  refine ⟨η, hη, fun q hq => ⟨fun l t e => hηK q hq ?_, fun c p hp e => hηK q hq ?_,
    fun k t ht e => ?_⟩⟩
  · exact e ▸ Or.inl (Or.inl (mem_iUnion.2 ⟨l, t, mem_univ t, rfl⟩))
  · exact e ▸ Or.inl (Or.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))
  · by_contra h
    exact hηK q hq (e ▸ Or.inr (mem_iUnion.2 ⟨k, t,
      ⟨ht, fun j hj => le_of_not_gt fun hlt => h ⟨j, hj, hlt⟩⟩, rfl⟩))

/-- The strands end straight in some collar of the outgoing boundary. -/
theorem HasGraphEnds.exists_straightEnds (hG : B.HasGraphEnds G P) :
    ∃ c, B.HasStraightEnds G P c := by
  classical
  choose i b e hfree hcol hproj hvel hfr hsign using hG.marked
  let γ : Fin P.num → ℝ → B.carrier := fun j u =>
    G.curve (Sum.inr (i j)) (endTime (b j) u)
  have hcurve : ∀ k, ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (G.curve (Sum.inr k)) (Icc 0 1) :=
    fun k => (Bundle.contMDiff_proj (TangentSpace (collarModel 2))).comp_contMDiffOn
      (G.smooth_edge k)
  have hγ : ∀ j, ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (γ j) (Icc 0 1) := fun j =>
    (hcurve _).comp (contDiff_endTime _).contMDiff.contMDiffOn fun u hu => endTime_mem hu
  have hγ0 : ∀ j, γ j 0 = B.outCollar ((P.point j), 0) := fun j => by
    show G.curve _ (endTime (b j) 0) = _
    rw [endTime_zero]
    exact (hproj j)
  have hbmem : ∀ j, ((b j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (b j).isLt⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) (0 : ℝ) :=
    (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one)).uniqueMDiffWithinAt
  have hγv : ∀ j, mfderivWithin 𝓘(ℝ) (collarModel 2) (γ j) (Icc 0 1) 0 (1 : ℝ) ∉
      range (differential (𝓡 2) (collarModel 2)
        (fun y => B.outCollar (y, 0)) (P.point j)) := fun j ⟨v, hv⟩ => by
    have hd : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr (i j)))
        (Icc 0 1) (endTime (b j) 0) :=
      (hcurve _).mdifferentiableOn (by simp) _ (endTime_mem (left_mem_Icc.2 zero_le_one))
    have hc := mfderivWithin_comp 0 hd
      (hasDerivAt_endTime (b j) 0).differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
      (fun u hu => endTime_mem hu) hu
    have he : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (endTime (b j)) (Icc 0 1) 0 (1 : ℝ) =
        if b j = 0 then (1 : ℝ) else -1 := by
      rw [mfderivWithin_eq_fderivWithin]
      exact (fderivWithin_derivWithin (f := endTime (b j))).trans
        ((hasDerivAt_endTime (b j) 0).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one)))
    have h1 : (mfderivWithin 𝓘(ℝ) (collarModel 2) (γ j) (Icc 0 1) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          (if b j = 0 then (1 : ℝ) else -1) • G.velocity (Sum.inr (i j)) ((b j : ℕ) : ℝ) := by
      refine (DFunLike.congr_fun hc (1 : ℝ)).trans ?_
      show mfderivWithin 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr (i j))) (Icc 0 1)
        (endTime (b j) 0) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (endTime (b j)) (Icc 0 1) 0 (1 : ℝ)) = _
      rw [he, endTime_zero]
      set L := mfderivWithin 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr (i j))) (Icc 0 1)
        ((b j : ℕ) : ℝ)
      exact (congrArg L (mul_one (if b j = 0 then (1 : ℝ) else -1)).symm).trans
        (L.map_smul _ (1 : ℝ))
    refine (hvel j) ⟨(if b j = 0 then (1 : ℝ) else -1) • v, ?_⟩
    show differential (𝓡 2) (collarModel 2) (fun y => B.outCollar (y, 0)) _ _ = _
    rw [map_smul, hv]
    exact (congrArg _ h1).trans (by split_ifs <;> simp)
  choose a ha δ₁ hδ₁ x θ ζ hx hx0 hζ hgraph hθ using fun j =>
    B.exists_graph_over_height (hγ j) (hγ0 j) (hγv j)
  -- what is left of the graph stays away from the boundary
  obtain ⟨η, hη, hηK⟩ := hG.exists_height_ends hfree hproj fun j => (ha j).1
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ : ∃ δ₀ > 0, ∀ j, δ₀ ≤ δ₁ j :=
    ⟨(insert (1 : ℝ) (Finset.univ.image δ₁)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact one_pos
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
          exact hδ₁ j,
      fun j => Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ₁ (Finset.mem_univ j)))⟩
  obtain ⟨δ, ⟨c, hco, hcd, hcr, hc0, hcrange, hcp⟩, hδη, hδ⟩ :=
    ((B.exists_straightCollar (p := fun j => (P.point j)) P.injective_point hδ₀
      (fun j => (hx j).mono (Icc_subset_Icc_right (hδ₀' j))) hx0).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hη hδ₀))).and
          self_mem_nhdsWithin)).exists
  rw [lt_min_iff] at hδη
  have hinj := hco.injective
  refine ⟨c, hco, hcd, hcr, hc0, hcrange ▸ image_subset_range _ _, fun j z => ?_, ?_,
    ?_, ?_⟩
  · rw [hcp j z]
    set h := halfLineCoord (shrinkCoord δ z)
    have hh : h ∈ Icc 0 (δ₁ j) := ⟨halfLineCoord_nonneg _,
      (halfLineCoord_shrinkCoord_lt hδ z).le.trans (hδη.2.le.trans (hδ₀' j))⟩
    obtain ⟨hθm, hθe⟩ := hθ j h hh
    obtain ⟨-, -, -, hγe⟩ := hgraph j _ hθm
    refine Or.inl (mem_iUnion.2 ⟨Sum.inr (i j), endTime (b j) (θ j h),
      endTime_mem ⟨hθm.1, hθm.2.trans (ha j).2⟩, ?_⟩)
    show γ j (θ j h) = _
    rw [hγe, hθe, halfLineMk_coord]
  · intro k p hp h
    rw [hcrange] at h
    obtain ⟨q, hq, e⟩ := h
    exact (hηK q (lt_of_lt_of_le hq hδη.1.le)).2.1 k p hp e.symm
  · intro l t h
    rw [hcrange] at h
    obtain ⟨q, hq, e⟩ := h
    exact (hηK q (lt_of_lt_of_le hq hδη.1.le)).1 l t e.symm
  intro e t ht hmem
  rw [hcrange] at hmem
  obtain ⟨q, hq, hqe⟩ := hmem
  obtain ⟨hnl, -, hne⟩ := hηK q (lt_of_lt_of_le hq hδη.1.le)
  obtain l | k := e
  · exact absurd hqe.symm (hnl l t)
  obtain ⟨j, rfl, hjt⟩ := hne k t ht hqe.symm
  -- near `t` the arc is the graph over the height of the curve at the point `j`
  have hin : ∀ᶠ u in 𝓝[Icc 0 1] t, endTime (b j) u ∈ Icc 0 (a j) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((contDiff_endTime _).continuous.continuousAt.eventually (eventually_lt_nhds hjt))]
      with u hu hu' using ⟨(endTime_mem hu).1, hu'.le⟩
  have hgr : ∀ u, endTime (b j) u ∈ Icc 0 (a j) → G.curve (Sum.inr (i j)) u =
      B.outCollar (x j (ζ j (endTime (b j) u)), halfLineMk (ζ j (endTime (b j) u))) :=
    fun u hu => by
      rw [← (hgraph j _ hu).2.2.2]
      exact congrArg (G.curve _) (endTime_endTime _ u).symm
  let g : ℝ → ℝ := fun u => ζ j (endTime (b j) u)
  have hg : ∀ᶠ u in 𝓝[Icc 0 1] t, ContDiffWithinAt ℝ ∞ g (Icc 0 1) u := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((contDiff_endTime _).continuous.continuousAt.eventually (eventually_lt_nhds hjt))]
      with u hu hu'
    refine ((hζ j _ ⟨(endTime_mem hu).1, hu'.le⟩).comp u (contDiff_endTime _).contDiffWithinAt
      (s := Icc 0 1 ∩ endTime (b j) ⁻¹' Iio (a j)) fun v hv => ⟨(endTime_mem hv.1).1, hv.2.le⟩)
      |>.mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((contDiff_endTime _).continuous.continuousAt.eventually (eventually_lt_nhds hu')))
  have hgt : g t < δ := by
    have htm : endTime (b j) t ∈ Icc 0 (a j) := ⟨(endTime_mem ht).1, hjt.le⟩
    have h := congrArg (fun u : Y.Collar => halfLineCoord u.2)
      (B.isOpenEmbedding_outCollar.injective (hqe.trans (hgr t htm)))
    simp only [halfLineCoord_mk] at h
    rw [max_eq_left (hgraph j _ htm).1.1] at h
    exact h.symm.trans_lt hq
  have hwin : ∀ᶠ u in 𝓝[Icc 0 1] t, endTime (b j) u ∈ Icc 0 (a j) ∧
      ζ j (endTime (b j) u) < δ ∧ G.curve (Sum.inr (i j)) u =
        B.outCollar (x j (ζ j (endTime (b j) u)), halfLineMk (ζ j (endTime (b j) u))) := by
    filter_upwards [hin, (hg.self_of_nhdsWithin ht).continuousWithinAt.eventually
      (eventually_lt_nhds hgt)] with u hu hlt using ⟨hu, hlt, hgr u hu⟩
  obtain ⟨hta, htδ, hte⟩ := hwin.self_of_nhdsWithin ht
  let s : ℝ → EuclideanHalfSpace 1 := fun u =>
    (shrinkPartialDiffeomorph hδ).invFun (halfLineMk (ζ j (endTime (b j) u)))
  have hs : ∀ u, endTime (b j) u ∈ Icc 0 (a j) → ζ j (endTime (b j) u) < δ →
      halfLineCoord (shrinkCoord δ (s u)) = ζ j (endTime (b j) u) := fun u hu hlt => by
    have h0 := (hgraph j _ hu).1.1
    rw [show shrinkCoord δ (s u) = halfLineMk (ζ j (endTime (b j) u)) from
      (shrinkPartialDiffeomorph hδ).right_inv
        (show halfLineCoord (halfLineMk _) < δ by rwa [halfLineCoord_mk, max_eq_left h0]),
      halfLineCoord_mk, max_eq_left h0]
  have heq : ∀ᶠ u in 𝓝[Icc 0 1] t,
      G.curve (Sum.inr (i j)) u = c ((P.point j), s u) := by
    filter_upwards [hwin] with u ⟨hu, hlt, hue⟩
    rw [hcp, hue]
    conv_rhs => rw [← halfLineMk_coord (shrinkCoord δ (s u)), halfLineCoord_mk,
      max_eq_left (halfLineCoord_nonneg _), hs u hu hlt]
  have hs' : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ s (Icc 0 1) t := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun u => halfLineMk (g u)) (Icc 0 1) t :=
      ((contMDiffOn_halfLineMk (g t) (hgraph j _ hta).1.1).comp t
        ((hg.self_of_nhdsWithin ht).contMDiffWithinAt.mono inter_subset_left)
        (fun u (hu : u ∈ Icc 0 1 ∩ g ⁻¹' Ici 0) => hu.2)) |>.mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (hin.mono fun u hu => (hgraph j _ hu).1.1))
    refine ((shrinkPartialDiffeomorph hδ).contMDiffOn_invFun.contMDiffAt
      ((shrinkPartialDiffeomorph hδ).open_target.mem_nhds ?_)).comp_contMDiffWithinAt t h1
    show halfLineCoord (halfLineMk (g t)) < δ
    rwa [halfLineCoord_mk, max_eq_left (hgraph j _ hta).1.1]
  have hut : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  set w : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) s (Icc 0 1) t (1 : ℝ)
  refine ⟨j, s t, w, heq.self_of_nhdsWithin ht, (hcol j), ?_, ?_⟩
  · have hl : ContMDiffWithinAt 𝓘(ℝ) (collarModel 2) ∞ (fun u => ((P.point j), s u))
        (Icc 0 1) t := contMDiffWithinAt_const.prodMk hs'
    show mfderivWithin 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr (i j))) (Icc 0 1) t (1 : ℝ) = _
    rw [Filter.EventuallyEq.mfderivWithin_eq (f₁ := G.curve (Sum.inr (i j)))
        (f := c ∘ fun u => ((P.point j), s u)) heq (heq.self_of_nhdsWithin ht),
      mfderiv_comp_mfderivWithin t (hcd.mdifferentiable (by simp) _)
        (hl.mdifferentiableWithinAt (by simp)) hut,
      mfderivWithin_prodMk (f := fun _ : ℝ => (P.point j)) mdifferentiableWithinAt_const
        (hs'.mdifferentiableWithinAt (by simp)) hut, mfderivWithin_const]
    rfl
  · -- the height grows with the time counted from the end
    have hH : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (s t)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      ((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp (s t) (𝓡∂ 1).hasMFDerivAt
    have hc : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (halfLineCoord ∘ s) (Icc 0 1) t
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) s (Icc 0 1) t)) :=
      hH.comp_hasMFDerivWithinAt t (hs'.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hc' : HasDerivWithinAt (halfLineCoord ∘ s) (w 0) (Icc 0 1) t :=
      (show HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ) (F := ℝ) (halfLineCoord ∘ s)
          ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
            (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) s (Icc 0 1) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)))
          (Icc 0 1) t from hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc).hasDerivWithinAt
    let F : ℝ → ℝ := fun z => 2 * δ * collarProfile (z / (2 * δ))
    have hF := ((differentiable_collarProfile (halfLineCoord (s t) / (2 * δ))).hasDerivAt.comp
      (halfLineCoord (s t)) ((hasDerivAt_id _).div_const (2 * δ))).const_mul (2 * δ)
    have hgF : g =ᶠ[𝓝[Icc 0 1] t] F ∘ (halfLineCoord ∘ s) := hwin.mono fun u ⟨hu, hlt, _⟩ =>
      (hs u hu hlt).symm.trans (halfLineCoord_shrinkCoord hδ (s u))
    have hd1 : derivWithin g (Icc 0 1) t =
        2 * δ * (deriv collarProfile (halfLineCoord (s t) / (2 * δ)) * (1 / (2 * δ))) * w 0 :=
      ((hF.comp_hasDerivWithinAt t hc').congr_of_eventuallyEq hgF
        (hgF.self_of_nhdsWithin ht)).derivWithin (uniqueDiffOn_Icc one_pos t ht)
    have hd2 : derivWithin g (Icc 0 1) t = derivWithin (ζ j) (Icc 0 (a j)) (endTime (b j) t) *
        if b j = 0 then 1 else -1 := by
      refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc one_pos t ht)
      refine ((((hζ j).differentiableOn (by simp)) _ hta).hasDerivWithinAt.comp t
        (hasDerivAt_endTime _ t).hasDerivWithinAt
        (fun u (hu : u ∈ endTime (b j) ⁻¹' Icc 0 (a j)) => hu)).mono_of_mem_nhdsWithin hin
    have hpos : (0 : ℝ) < 2 * δ *
        (deriv collarProfile (halfLineCoord (s t) / (2 * δ)) * (1 / (2 * δ))) :=
      mul_pos (by linarith) (mul_pos (deriv_collarProfile_pos _) (by positivity))
    have hζ' := (hgraph j _ hta).2.2.1
    have hb : (if P.starts j then (1 : ℝ) else -1) = if b j = 0 then 1 else -1 := by
      rw [← hsign j]; by_cases h : b j = 0 <;> simp [h]
    rw [hb]
    refine pos_of_mul_pos_right ?_ hpos.le
    calc (0 : ℝ) < derivWithin (ζ j) (Icc 0 (a j)) (endTime (b j) t) := hζ'
      _ = (if b j = 0 then (1 : ℝ) else -1) * derivWithin g (Icc 0 1) t := by
          rw [hd2]; split_ifs <;> ring
      _ = _ := by rw [hd1]; ring

end Bordism

end Canon

end
