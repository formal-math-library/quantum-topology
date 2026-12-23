import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsRestrict
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeTable
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeView

/-!
# The picture of the snake by its seven strands

A snake picture is framed left in the plane along seven strands and consists of them and the two
squares. The levels at the bottom and at the top of the cube are crossed transversally and hold no
end of an arc, so the part in the cube is again a picture of arcs.

## Main results

* `Canon.PantsShell.IsSnakePicture.ribbon_spec`
* `Canon.PantsShell.IsSnakePicture.strand_subset`
* `Canon.PantsShell.IsSnakePicture.isOfArcs_cube`
-/

noncomputable section

open Set Function Complex Filter
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (label)
open DecoratedSurface (gradingSphere)
open Skein (RibbonPicture SpacePicture RibbonPoint closedBox)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ}
  {S : DecoratedCobordism (gradingSphere n l)
    ((DecoratedSurface.empty n).disjointUnion (gradingSphere n l))}
  {ι : S.Carrier → E3} {o d r f : ℝ → ℝ}

/-- A strand of the snake at a point: in the upper half of the plane, framed to the left, and on
one of the seven strands. -/
theorem IsSnakePicture.strand_spec (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) {q}
    (hq : q ∈ S.graph.strandsAlong (𝓡 3) ι univ) :
    ∃ (η ζ : ℂ) (a : ℝ), 0 < η.im ∧ ζ ≠ 0 ∧ 0 < a ∧ q.2.1.proj = slicePoint η ∧
      (q.2.1.2 : E3) = a • slicePoint (I * ζ) ∧
      (∀ v ∈ q.2.2, ∃ c : ℝ, 0 < c ∧ v = c • slicePoint ζ) ∧
      IsOnSnake o d r f l η ζ q.1 := by
  obtain ⟨-, -, hinj, -, -, hplane, hband, -⟩ := h.isPlanarIn
  have hcases : ∃ η ζ : ℂ, q.2.1.proj = slicePoint η ∧ slicePoint ζ ∈ q.2.2 ∧
      IsOnSnake o d r f l η ζ q.1 := by
    rcases h.strands q hq with ⟨i, w, hw, rfl⟩ | hnet | hturn
    · obtain ⟨u, he, hu⟩ := hl.isOnSnake_lane i hw
      refine ⟨_, _, he, ⟨1, mem_Ioi.2 one_pos, ?_⟩, hu⟩
      simp only [one_smul]
      rw [he, ← map_smul, Complex.real_smul]
    · rcases hnet with ⟨i, t, ht, hp, hc, hv⟩ | ⟨t, ht, hp, hc, hv⟩
      · exact ⟨_, _, hp, hv, hc ▸ hl.isOnSnake_net (slot_ne_three l i) ht⟩
      · exact ⟨_, _, hp, hv, hc ▸ hl.isOnSnake_cap ht⟩
    · rcases hturn with ⟨i, t, ht, hp, hc, hv⟩ | ⟨t, ht, hp, hc, hv⟩
      · have him := im_shellArc_pos (slot_ne_three l i) t
        rw [neg_fderiv_turn_slicePoint (ne_zero_of_im_ne_zero him.ne')] at hv
        exact ⟨_, _, hp, hv, hc ▸ (hl.isOnSnake_net (slot_ne_three l i) ht).turn him.ne'⟩
      · have him := im_shellCap_pos ht
        rw [neg_fderiv_turn_slicePoint (ne_zero_of_im_ne_zero him.ne')] at hv
        exact ⟨_, _, hp, hv, hc ▸ (hl.isOnSnake_cap ht).turn him.ne'⟩
  obtain ⟨η, ζ, hp, hv, hon⟩ := hcases
  obtain ⟨e, t, ht, -, rfl⟩ := hq
  obtain ⟨a₁, ha₁, hv₁⟩ := hv
  obtain ⟨a₂, ha₂, hb⟩ := hband e t ht
  set v : E3 := differential (collarModel 2) (𝓡 3) ι (S.graph.curve e t) (S.graph.velocity e t)
  have hv₁ : a₁ • v = slicePoint ζ := hv₁
  have hv0 : v ≠ 0 := fun e0 ↦ (S.graph.linearIndependent_band e ht).ne_zero 0
    (hinj _ (e0.trans (differential (collarModel 2) (𝓡 3) ι _).map_zero.symm))
  have hvζ : v = a₁⁻¹ • slicePoint ζ := by
    rw [← hv₁, inv_smul_smul₀ (ne_of_gt ha₁)]
  refine ⟨η, ζ, a₂ * a₁⁻¹, ?_, fun e0 ↦ hv0 (by rw [hvζ, e0, map_zero, smul_zero]),
    mul_pos ha₂ (inv_pos.2 ha₁), hp, ?_, ?_, hon⟩
  · have hmem : S.graph.curve e t ∈ S.graph.image := .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
    have := (hplane _ hmem).2
    rw [show ι (S.graph.curve e t) = slicePoint η from hp] at this
    simpa using this
  · refine hb.trans ?_
    rw [hvζ, mul_smul]
    congr 1
    ext i
    fin_cases i <;> simp [planeFraming]
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨c * a₁⁻¹, mul_pos hc (inv_pos.2 ha₁), by
      show c • v = _
      rw [hvζ, smul_smul]⟩

/-- The ribbons are read off the strands. -/
theorem mem_ribbons_map_ofGraph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 2) ∞ M] {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (T : EmbeddedRibbonGraph κ Coupon (collarModel 2) M) (g : M → E3)
    {x : RibbonPoint κ (𝓡 3) E3} :
    x ∈ ((RibbonPicture.ofGraph T).map g : SpacePicture κ Coupon).ribbons ↔
      ∃ q ∈ T.strandsAlong (𝓡 3) g univ, x.framed = q.2.1 ∧ x.colour = q.1 ∧
        x.direction.proj = q.2.1.proj ∧ (x.direction.2 : E3) ∈ q.2.2 := by
  have hu : (RibbonPicture.ofGraph T).restrict univ = RibbonPicture.ofGraph T := by
    simp [RibbonPicture.restrict, RibbonPicture.ribbons, RibbonPicture.coupons,
      RibbonPicture.ofGraph]
    rfl
  conv_lhs => rw [← hu, T.ribbons_map_restrict_ofGraph g univ]
  rfl

/-- A ribbon point of the snake. -/
theorem IsSnakePicture.ribbon_spec (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) {x}
    (hx : x ∈ ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).ribbons) :
    ∃ (η ζ : ℂ) (a c : ℝ), 0 < η.im ∧ ζ ≠ 0 ∧ 0 < a ∧ 0 < c ∧
      x.framed = ⟨slicePoint η, a • slicePoint (I * ζ)⟩ ∧
      x.direction = ⟨slicePoint η, c • slicePoint ζ⟩ ∧ IsOnSnake o d r f l η ζ x.colour := by
  obtain ⟨q, hq, hf, hc, hd, hv⟩ := (mem_ribbons_map_ofGraph _ _).1 hx
  obtain ⟨η, ζ, a, him, hζ, ha, hp, hb, hray, hon⟩ := h.strand_spec hl hq
  obtain ⟨c, hc0, hvc⟩ := hray _ hv
  exact ⟨η, ζ, a, c, him, hζ, ha, hc0, hf.trans (Bundle.TotalSpace.ext hp (heq_of_eq hb)),
    Bundle.TotalSpace.ext (hd.trans hp) (heq_of_eq hvc), hc ▸ hon⟩

/-- The coupons of the snake. -/
theorem IsSnakePicture.coupons_map (h : IsSnakePicture S ι) :
    ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).coupons =
    {((fun p ↦ slicePoint (shellSquare p.1)), label l (-l) n),
      ((fun p ↦ slicePoint (turnSlice (shellSquare (EmbeddedRibbonGraph.turnOver p.1)))),
        turnedLabel l n)} := by
  show _ '' range _ = _
  rw [← range_comp]
  have e : range (fun c ↦ ((fun p ↦ ι (S.graph.coupon c p.1)), S.graph.label c)) =
      Prod.swap '' S.graph.couponsAlong ι :=
    range_comp Prod.swap fun c ↦
      (S.graph.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ ι (S.graph.coupon c p))
  exact e.trans (by rw [h.coupons_eq, image_pair]; rfl)

/-- Turned over and upside down the square is flat. -/
theorem turnSlice_shellSquare_turnOver {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    turnSlice (shellSquare (EmbeddedRibbonGraph.turnOver p)) =
      planePos (19 / 10 - 3 / 10 * p.1) (2 * sphereHeight + 1 / 10 + 1 / 5 * p.2) := by
  have hp' : EmbeddedRibbonGraph.turnOver p ∈ Icc (0 : ℝ × ℝ) 1 := by
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    exact ⟨⟨a1, sub_nonneg.2 b2⟩, b1, sub_le_self _ a2⟩
  rw [shellSquare_of_mem hp', turnSlice_planePos, EmbeddedRibbonGraph.turnOver]
  congr 1
  ring

/-- The squares lie inside the cube, away from its bottom and top. -/
theorem IsSnakePicture.coupon_bounds (h : IsSnakePicture S ι) (c : Fin S.graph.numCoupons)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ∃ η : ℂ, ι (S.graph.coupon c p) = slicePoint η ∧ 0 < η.im ∧ laneOf η < 8 ∧
      Real.log ‖η‖ ∈ Ioo (-sphereHeight) (3 * sphereHeight) := by
  have hc : ((fun p : Icc (0 : ℝ × ℝ) 1 ↦ ι (S.graph.coupon c p)), S.graph.label c) ∈
      ((RibbonPicture.ofGraph S.graph).map ι :
        SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).coupons :=
    ⟨_, ⟨c, rfl⟩, rfl⟩
  rw [h.coupons_map] at hc
  obtain ⟨hH, -⟩ := sphereHeight_mem
  have hp' := hp
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp'
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
  have hu : (0 : ℝ) < 19 / 10 - 3 / 10 * p.1 := by linarith
  rcases hc with hc | hc
  · refine ⟨_, congrFun (congrArg Prod.fst hc) ⟨p, hp⟩, ?_, ?_, ?_⟩ <;>
      rw [shellSquare_of_mem hp]
    · exact im_planePos_pos hu _
    · rw [laneOf_planePos]; linarith
    · rw [log_norm_planePos]; constructor <;> linarith
  · refine ⟨_, congrFun (congrArg Prod.fst hc) ⟨p, hp⟩, ?_, ?_, ?_⟩ <;>
      rw [turnSlice_shellSquare_turnOver hp]
    · exact im_planePos_pos hu _
    · rw [laneOf_planePos]; linarith
    · rw [log_norm_planePos]; constructor <;> linarith

/-- The picture covers what the graph covers. -/
theorem points_map_ofGraph :
    ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).points =
      ι '' S.graph.image := by
  rw [RibbonPicture.points_map, RibbonPicture.points_ofGraph]

/-- All seven strands are covered by ribbons. -/
theorem IsSnakePicture.strand_subset (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f)
    (hl0 : l ≠ 0) {k : Fin 7} {w : ℝ} (hw : w ∈ Icc (snakeSpan k).1 (snakeSpan k).2) :
    slicePoint (planePos (snakeLane o d r f k w) w) ∈
      ((RibbonPicture.ofGraph S.graph).map ι :
        SpacePicture (UnrolledWeightModule n)
          (CouponColour (UnrolledWeightModule n))).ribbonSet := by
  set F := ((RibbonPicture.ofGraph S.graph).map ι :
    SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))) with hF
  obtain ⟨hι, hinj, -⟩ := h.isPlanarIn
  have hne : (snakeSpan k).1 < (snakeSpan k).2 := by
    have := snakeLow_lt
    have := lt_snakeHigh
    have := sphereHeight_mem.1
    obtain ⟨hk0, hk1⟩ := peakHeight_mem
    fin_cases k <;> simp [snakeSpan] <;> linarith
  set g := fun v ↦ slicePoint (planePos (snakeLane o d r f k v) v)
  have hg : ContinuousOn g (Icc (snakeSpan k).1 (snakeSpan k).2) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ planePos p.1 p.2 :=
      (contDiff_planePos contDiff_fst contDiff_snd).continuous
    exact slicePoint.continuous.comp_continuousOn
      (hc.comp_continuousOn ((hl.continuousOn_snakeLane k).prodMk continuousOn_id))
  have hsub : g '' Ioo (snakeSpan k).1 (snakeSpan k).2 ⊆ F.ribbonSet := by
    rintro _ ⟨v, hv, rfl⟩
    have hmem : g v ∈ F.points := by
      rw [hF, points_map_ofGraph, h.image_eq]
      rcases hl.strand_covered (n := n) hl0 (Ioo_subset_Icc_self hv) with ⟨hv', i, hi⟩ | hnet
      · exact .inl (mem_iUnion.2 ⟨i, v, hv', hi⟩)
      · exact .inr ⟨_, hnet, rfl⟩
    refine hmem.resolve_right fun hc ↦ hl.strand_notMem hv ?_
    rw [hF, h.coupons_map, biUnion_pair] at hc
    rcases hc with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact .inl ⟨p.1, p.2, slicePoint_injective hp⟩
    · refine .inr ⟨_, ⟨EmbeddedRibbonGraph.turnOver p.1, ?_, rfl⟩, slicePoint_injective hp⟩
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := p.2
      exact ⟨⟨a1, sub_nonneg.2 b2⟩, b1, sub_le_self _ a2⟩
  have hclosed : IsClosed F.ribbonSet :=
    ((RibbonPicture.isOfArcs_ofGraph S.graph).map hι hinj).isClosed_ribbonSet
  refine hclosed.closure_subset_iff.2 hsub (ContinuousOn.image_closure ?_ ⟨w, ?_, rfl⟩)
  · rwa [closure_Ioo hne.ne]
  · rwa [closure_Ioo hne.ne]

/-- Where a curve of the snake has a height, it changes at the rate of the strand. -/
theorem hasDerivWithinAt_log_norm_slicePoint {γ : ℝ → E3} {η ζ : ℂ} {c t : ℝ}
    (hγ : HasDerivWithinAt γ (c • slicePoint ζ) (Icc 0 1) t) (ht : γ t = slicePoint η)
    (him : η.im ≠ 0) (ht' : t ∈ Icc (0 : ℝ) 1) (hplane : ∀ s ∈ Icc (0 : ℝ) 1, γ s 1 = 0) :
    HasDerivWithinAt (fun s ↦ Real.log ‖γ s‖) (c * (ζ / η).re) (Icc 0 1) t := by
  have hs : HasDerivWithinAt (fun s ↦ sliceCoord (γ s)) (c • ζ) (Icc 0 1) t := by
    have := sliceCoord.hasFDerivAt.comp_hasDerivWithinAt t hγ
    simpa [Function.comp_def] using this
  have e : ∀ s ∈ Icc (0 : ℝ) 1, Real.log ‖γ s‖ = (Complex.log (sliceCoord (γ s))).re :=
    fun s hs' ↦ by
      conv_lhs => rw [← slicePoint_sliceCoord (hplane s hs'), norm_slicePoint]
      exact (log_re _).symm
  have ht0 : sliceCoord (γ t) = η := by rw [ht]; simp
  have hl := reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (hs.clog_real (by rw [ht0]; exact mem_slitPlane_iff.2 (.inr him)))
  refine (hl.congr_deriv ?_).congr e (e t ht')
  simp [ht0, Complex.real_smul, mul_div_assoc]

/-- The part of the snake in the cube, read in it, is a picture of arcs. -/
theorem IsSnakePicture.isOfArcs_cube (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) :
    (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))).IsOfArcs := by
  set F := ((RibbonPicture.ofGraph S.graph).map ι :
    SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))) with hF
  obtain ⟨hι, hinj, -, -, -, hplane, -, -⟩ := h.isPlanarIn
  set T := S.graph
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  set b : T.Strand → ℝ → TangentBundle (𝓡 3) E3 :=
    fun e ↦ tangentMap (collarModel 2) (𝓡 3) ι ∘ T.band e with hbdef
  have hdom : ∀ e, Icc (0 : ℝ) 1 ⊆ T.domain e := by
    rintro (i | i)
    exacts [subset_univ _, subset_rfl]
  have hb : ∀ e, ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (b e) (Icc 0 1) := fun e ↦
    (hι.contMDiff_tangentMap le_rfl).comp_contMDiffOn ((T.contMDiffOn_band e).mono (hdom e))
  have hP : F.ribbons = ⋃ e, RibbonPicture.strandRibbon (b e) (Icc 0 1) (T.strandColour e) := by
    show _ '' (RibbonPicture.ofGraph T).ribbons = _
    rw [RibbonPicture.ribbons_ofGraph, image_iUnion]
    refine iUnion_congr fun e ↦ ?_
    rw [← RibbonPicture.image_strandRibbon hι ((T.contMDiffOn_band e).mono (hdom e))]
    congr 1
    rcases e with i | i
    · exact Skein.framedPoints_univ (c := T.loopColour i) ⟨T.contMDiffOn_band (Sum.inl i),
        fun t _ ↦ T.linearIndependent_band (Sum.inl i) (mem_univ t)⟩
        (T.isFramedLinkBand.periodic i)
    · rfl
  -- at every point of an arc: its place and the rate of its height
  have hspec : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∃ (η ζ : ℂ) (c : ℝ), 0 < η.im ∧ 0 < c ∧
      (b e t).proj = slicePoint η ∧ laneOf η < 8 ∧
      HasDerivWithinAt (fun s ↦ Real.log ‖(b e s).proj‖) (c * (ζ / η).re) (Icc 0 1) t ∧
      ((ζ / η).re = 0 →
        Real.log ‖η‖ = peakHeight ∨ Real.log ‖η‖ = 2 * sphereHeight - peakHeight) := by
    intro e t ht
    have hd : ((b e t, ⟨(b e t).proj, (1 : ℝ) • ((tangentMapWithin 𝓘(ℝ) (𝓡 3)
        (fun u ↦ (b e u).proj) (Icc 0 1) ⟨t, (1 : ℝ)⟩).2 : E3)⟩, T.strandColour e) :
        RibbonPoint (UnrolledWeightModule n) (𝓡 3) E3) ∈ F.ribbons := by
      rw [hP]
      exact mem_iUnion.2 ⟨e, t, ht, 1, one_pos, rfl⟩
    obtain ⟨η, ζ, a, c, him, -, -, hc, hf', hdir, ⟨k, hk, hlane, -, -⟩, h0, -⟩ :=
      h.ribbon_spec hl hd
    have hp : (b e t).proj = slicePoint η := congrArg Bundle.TotalSpace.proj hf'
    have hcurve : ContDiffWithinAt ℝ ∞ (fun u ↦ (b e u).proj) (Icc 0 1) t :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        (((Bundle.contMDiff_proj (n := ∞) (IB := 𝓡 3) (TangentSpace (𝓡 3) : E3 → Type _)
          ).comp_contMDiffOn (hb e)) t ht)
    have hv : derivWithin (fun u ↦ (b e u).proj) (Icc 0 1) t = c • slicePoint ζ := by
      have := congrArg (fun z : TangentBundle (𝓡 3) E3 ↦ (z.2 : E3)) hdir
      simp only [tangentMapWithin] at this
      rw [mfderivWithin_eq_fderivWithin] at this
      exact fderivWithin_derivWithin.symm.trans ((one_smul ℝ _).symm.trans this)
    refine ⟨η, ζ, c, him, hc, hp, ?_, hasDerivWithinAt_log_norm_slicePoint
      (hv ▸ (hcurve.differentiableWithinAt (by simp)).hasDerivWithinAt) hp him.ne' ht
      (fun s hs ↦ (hplane _ (.inl (mem_iUnion.2 ⟨e, s, hdom e hs, rfl⟩))).1), h0⟩
    rw [← hlane]
    exact (hl.snakeLane_bounds hk).2
  -- no end of an arc at the levels
  have hends : ∀ i : Fin T.numEdges, ∀ s : Fin 2,
      Real.log ‖(b (.inr i) ((s : ℕ) : ℝ)).proj‖ ≠ -sphereHeight - 1 ∧
        Real.log ‖(b (.inr i) ((s : ℕ) : ℝ)).proj‖ ≠ 3 * sphereHeight + 1 := by
    intro i s
    have hnorm : ∀ (w : ℝ) (x : UnitSphere 2), Real.log ‖leftShell w x.1‖ = w := fun w x ↦ by
      rw [norm_leftShell _ (norm_eq_of_mem_sphere _), Real.log_exp]
    have := snakeLow_lt
    have := lt_snakeHigh
    rcases he : T.endpoint (i, s) with ⟨c, p⟩ | e
    · obtain ⟨-, -, hp, -⟩ := T.attached i s c p he
      have hpp : (T.label c).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := by
        have key : ∀ (m : ℕ) (j : Fin m), (((j : ℕ) + 1 : ℝ) / (m + 1)) ∈ Icc (0 : ℝ) 1 := by
          intro m j
          refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
          have : (j : ℕ) + 1 ≤ m := j.2
          have : ((j : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast this
          linarith
        rcases p with j | j
        · exact ⟨⟨(key _ j).1, le_rfl⟩, (key _ j).2, zero_le_one⟩
        · exact ⟨⟨(key _ j).1, zero_le_one⟩, (key _ j).2, le_rfl⟩
      obtain ⟨η, hη, -, -, h1, h2⟩ := h.coupon_bounds c hpp
      have : (b (.inr i) ((s : ℕ) : ℝ)).proj = slicePoint η := (congrArg ι hp).trans hη
      rw [this, norm_slicePoint]
      constructor <;> linarith
    · have hm := S.isMarkedEnd i s e he
      rcases hp : S.endEquiv e with p | p <;> rw [hp] at hm
      · obtain ⟨⟨-, hf', -⟩, -⟩ := hm
        have : (b (.inr i) ((s : ℕ) : ℝ)).proj =
            leftShell snakeLow (Subtype.val ((gradingSphere n l).point p).proj) := by
          refine (congrArg ι hf').trans ((h.inCollar_eq _ 0).trans ?_)
          rw [show (gradingSphere n l).identityCylinder.bordism.inCollar
              (((gradingSphere n l).point p).proj, 0) = (((gradingSphere n l).point p).proj, 0)
            from (gradingSphere n l).identityBordism_inFace _]
          exact congrArg (leftShell · _) (shellHeight_zero _ _)
        have hn := hnorm snakeLow ((gradingSphere n l).point p).proj
        rw [this]
        constructor <;> intro e' <;> linarith [hn.symm.trans e']
      · obtain ⟨⟨-, hf', -⟩, -⟩ := hm
        rcases hx : (((DecoratedSurface.empty n).disjointUnion (gradingSphere n l)).point p).proj
          with x | x
        · exact (IsEmpty.false (α := (ClosedOrientedManifold.empty 2).carrier) x).elim
        rw [hx] at hf'
        have : (b (.inr i) ((s : ℕ) : ℝ)).proj = leftShell snakeHigh (Subtype.val x) := by
          refine (congrArg ι hf').trans ((h.outCollar_eq _ 0).trans ?_)
          rw [show (gradingSphere n l).identityCylinder.bordism.outCollar (x, 0) = (x, 1)
            from (gradingSphere n l).identityBordism_outFace _]
          exact congrArg (leftShell · _) (shellHeight_one _ _)
        have hn := hnorm snakeHigh x
        rw [this]
        constructor <;> intro e' <;> linarith [hn.symm.trans e']
  -- a closed strand stays between the turning points
  have hloop : ∀ i : Fin T.numLoops, ∀ t ∈ Icc (0 : ℝ) 1,
      Real.log ‖(b (.inl i) t).proj‖ ∈ Icc peakHeight (2 * sphereHeight - peakHeight) := by
    intro i
    set g := fun s ↦ Real.log ‖(b (.inl i) s).proj‖
    have hper : Periodic g 1 := fun s ↦ by
      show Real.log ‖ι (T.loop i (s + 1)).proj‖ = Real.log ‖ι (T.loop i s).proj‖
      rw [T.isFramedLinkBand.periodic i s]
    have hne : ∀ s, (b (.inl i) s).proj ≠ 0 := fun s e0 ↦ by
      have := (hplane _ (.inl (mem_iUnion.2 ⟨.inl i, s, mem_univ s, rfl⟩))).2
      rw [show ι (T.curve (.inl i) s) = 0 from e0] at this
      simp at this
    have hdiff : ∀ s, DifferentiableAt ℝ g s := fun s ↦ by
      have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E3) ∞ fun u ↦ (b (.inl i) u).proj :=
        hι.comp ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2) (TangentSpace _)).comp
          (T.isFramedLinkBand.smooth i))
      exact (((contMDiff_iff_contDiff.1 hc).differentiable (by simp) s).norm ℝ (hne s)).log
        (norm_ne_zero_iff.2 (hne s))
    have hcont : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hdiff s).continuousAt
    have hext : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s = 0 →
        g s = peakHeight ∨ g s = 2 * sphereHeight - peakHeight := fun s hs e0 ↦ by
      obtain ⟨η, ζ, c, -, hc, hp, -, hd, h0⟩ := hspec (.inl i) s hs
      have := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hd
        (hdiff s).hasDerivAt.hasDerivWithinAt
      rw [e0, mul_eq_zero] at this
      show Real.log ‖(b (.inl i) s).proj‖ = _ ∨ Real.log ‖(b (.inl i) s).proj‖ = _
      rw [hp, norm_slicePoint]
      exact h0 (this.resolve_left hc.ne')
    have hbdd : ∀ x, ∃ y ∈ Icc (0 : ℝ) 1, g x = g y := fun x ↦ by
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos x
      exact ⟨y, Ico_subset_Icc_self hy, e⟩
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      hcont.continuousOn
    obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      hcont.continuousOn
    have h0 := hext t₀ ht₀ (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x ↦ by
      obtain ⟨y, hy, e⟩ := hbdd x
      exact e ▸ hmin hy))
    have h1 := hext t₁ ht₁ (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x ↦ by
      obtain ⟨y, hy, e⟩ := hbdd x
      exact e ▸ hmax hy))
    intro t ht
    exact ⟨le_trans (by rcases h0 with e | e <;> rw [e]; linarith) (hmin ht),
      le_trans (hmax ht) (by rcases h1 with e | e <;> rw [e]; linarith)⟩
  refine RibbonPicture.isOfArcs_map_restrict hb (fun e e' s hs t ht he ↦
    congrArg (tangentMap (collarModel 2) (𝓡 3) ι)
    (T.band_eq_of_curve_eq (hdom e hs) (hdom e' ht) (hinj he))) hP isOpen_range_snakeChart
    contMDiffOn_snakeInv (fun p ⟨z, hz⟩ q ⟨z', hz'⟩ e ↦ by
      rw [← hz, ← hz', snakeInv_snakeChart, snakeInv_snakeChart] at e
      rw [← hz, ← hz', e]) (image_subset_range _ _) fun e ↦ ?_
  obtain ⟨A, hA, hA'⟩ := exists_finset_intervals (h := fun s ↦ Real.log ‖(b e s).proj‖)
    (show -sphereHeight - 1 < 3 * sphereHeight + 1 by linarith)
    (fun t ht ↦ by
      obtain ⟨η, ζ, c, -, -, -, -, hd, -⟩ := hspec e t ht
      exact hd.continuousWithinAt)
    fun t ht hlevel ↦ by
      have hint : t ∈ Ioo (0 : ℝ) 1 := by
        rcases e with i | i
        · obtain ⟨h1, h2⟩ := hloop i t ht
          rcases hlevel with e' | e' <;> linarith
        · refine ⟨ht.1.lt_of_ne fun e' ↦ ?_, ht.2.lt_of_ne fun e' ↦ ?_⟩
          · subst e'
            simpa using hlevel.elim (fun e' ↦ (hends i 0).1 (by simpa using e'))
              fun e' ↦ (hends i 0).2 (by simpa using e')
          · subst e'
            simpa using hlevel.elim (fun e' ↦ (hends i 1).1 (by simpa using e'))
              fun e' ↦ (hends i 1).2 (by simpa using e')
      obtain ⟨η, ζ, c, -, hc, hp, -, hd, h0⟩ := hspec e t ht
      refine ⟨hint, ?_⟩
      rw [(hd.hasDerivAt (Icc_mem_nhds hint.1 hint.2)).deriv]
      refine mul_ne_zero hc.ne' fun e0 ↦ ?_
      rw [hp, norm_slicePoint] at hlevel
      rcases hlevel with e' | e' <;> rcases h0 e0 with e'' | e'' <;> linarith
  refine ⟨A, hA, Set.ext fun t ↦ ?_⟩
  rw [← hA']
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro ht
  obtain ⟨η, ζ, c, him, -, hp, hu, -, -⟩ := hspec e t ht
  rw [hp, norm_slicePoint]
  exact slicePoint_mem_cube_iff him hu.le

end Canon.PantsShell

end
