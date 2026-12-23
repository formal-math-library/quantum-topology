import Canon.Other.Proofs.Lemmas.Knot.Chain.Closure
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.ChartShift
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# A common push for graphs that agree with drawings in a cube

Graphs that are one picture outside a cube and drawings inside it have one push to their positive
sides which near the cube is, in its coordinates, the upward translation.

## Main statements

* `Canon.Skein.RibbonLinking.exists_pushOff`.
-/

noncomputable section

open Set Filter Function CategoryTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

section Drawing

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- A point of a word picture lies in a region that shows vertical strands or an elementary
tangle. -/
lemma exists_region {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ}
    (h : IsWordPicture P w s a b) {z : V} (hz : z ∈ P.points) (hy : z 1 ∈ Icc a b) :
    ∃ U a' b', z ∈ U ∧ a ≤ a' ∧ b' ≤ b ∧ ((∃ e, IsVertical (P.restrict U) e a' b') ∨
      ∃ g, IsElementary (P.restrict U) a' b' g) := by
  induction w generalizing s a with
  | nil => exact ⟨_, a, b, hy, le_rfl, le_rfl, .inl ⟨_, h⟩⟩
  | cons x w ih =>
    obtain ⟨c, hc, ⟨p, q, -, -, -, hwall, hl, he, hr⟩, hw⟩ := h
    rcases le_total (z 1) c with hle | hle
    · obtain ⟨hp, hq⟩ := hwall z hz ⟨hy.1, hle⟩
      rcases lt_or_gt_of_ne hp with h | h
      · refine ⟨_, a, c, ?_, le_rfl, hc.2.le, .inl ⟨_, hl⟩⟩
        exact ⟨⟨hy.1, hle⟩, h⟩
      rcases lt_or_gt_of_ne hq with h' | h'
      · refine ⟨_, a, c, ?_, le_rfl, hc.2.le, .inr ⟨_, he⟩⟩
        exact ⟨⟨hy.1, hle⟩, h, h'⟩
      · refine ⟨_, a, c, ?_, le_rfl, hc.2.le, .inl ⟨_, hr⟩⟩
        exact ⟨⟨hy.1, hle⟩, h'⟩
    · obtain ⟨U, a', b', hU, ha, hb, hreg⟩ := ih hw ⟨hle, hy.2⟩
      exact ⟨U, a', b', hU, hc.1.le.trans ha, hb, hreg⟩

variable {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}

/-- A drawing lies in the closed cube. -/
lemma points_subset_closedBox (h : IsDrawing P d) : P.points ⊆ closedBox := fun z hz i => by
  obtain ⟨h0, h1, h2⟩ := h.1 z hz
  fin_cases i
  exacts [h0.le, h1, h2.le]

/-- The ribbons of a drawing are framed to the left. -/
lemma isFramedLeft_of_isDrawing (h : IsDrawing P d) {x : RibbonPoint κ (𝓡 3) V}
    (hx : x ∈ P.ribbons) : IsFramedLeft x := by
  obtain ⟨U, a, b, hU, -, -, hreg⟩ :=
    exists_region h.2.1 (.inl ⟨x, hx, rfl⟩) (abs_le.1 (h.1 _ (.inl ⟨x, hx, rfl⟩)).2.1)
  have hx' : x ∈ (P.restrict U).ribbons := ⟨hx, hU⟩
  rcases hreg with ⟨e, -, γ, hs, -⟩ | ⟨g, hg⟩
  · exact (hs.2.2.2 x hx').1
  cases g with
  | crossing =>
    obtain ⟨-, γ, m, -, hs, -⟩ := hg
    exact (hs.2.2.2 x hx').1
  | cup =>
    obtain ⟨-, γ, m, -, hs, -⟩ := hg
    exact (hs.2.2.2 x hx').1
  | cap =>
    obtain ⟨-, γ, m, -, hs, -⟩ := hg
    exact (hs.2.2.2 x hx').1
  | coupon =>
    obtain ⟨c, r, k, γ, -, -, -, -, -, hs, -⟩ := hg
    exact (hs.2.2.2 x hx').1

/-- The coupons of a drawing are flat and lie strictly between the levels. -/
lemma exists_flatCoupon_of_isDrawing (h : IsDrawing P d)
    {c : (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel κ Coupon} (hc : c ∈ P.coupons) :
    ∃ c₀ r k, 0 < r ∧ 0 < k ∧ -1 < c₀ 1 ∧ c₀ 1 + k < 1 ∧
      c.1 = fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c₀ r k p := by
  have hz : c.1 ⟨0, by simp⟩ ∈ P.points := .inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self _⟩)
  obtain ⟨U, a, b, hU, ha', hb', hreg⟩ := exists_region h.2.1 hz (abs_le.1 (h.1 _ hz).2.1)
  have hc' : c ∈ (P.restrict U).coupons := ⟨hc, _, hU⟩
  rcases hreg with ⟨e, he, -⟩ | ⟨g, hg⟩
  · exact (he.le hc').elim
  cases g with
  | coupon =>
    obtain ⟨c₀, r, k, γ, hr, hk, ha, hb, hP, -⟩ := hg
    refine ⟨c₀, r, k, hr, hk, ha'.trans_lt ha, hb.trans_le hb', ?_⟩
    rw [show c = _ from hP.le hc']
  | _ => exact (hg.1.le hc').elim

end Drawing

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [RightRigidCategory W]
  {φ : V → V} {K : RibbonPicture W (CouponColour W) (𝓡 3) V}
  {P P' : SpacePicture W (CouponColour W)}
  {T S : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}

/-- A parameter of a strand can be moved into the unit interval. -/
lemma exists_unit_param (T : Tangle W (CouponColour W)) (e : T.Strand) {t : ℝ}
    (ht : t ∈ T.domain e) :
    ∃ u ∈ Icc (0 : ℝ) 1, T.band e u = T.band e t ∧ T.curve e u = T.curve e t ∧
      speed T e u = speed T e t := by
  rcases e with i | i
  · have hp : ∀ {α : Type} {f : ℝ → α}, Periodic f 1 → f (Int.fract t) = f t := fun hf => by
      rw [Int.fract]
      simpa using hf.sub_int_mul_eq (x := t) ⌊t⌋
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      hp (T.isFramedLinkBand.periodic i), hp (periodic_curve T i), hp (periodic_speed T i)⟩
  · exact ⟨t, ht, rfl, rfl, rfl⟩

/-- Over the cube a strand is a ribbon of the drawing moved by the chart. -/
lemma exists_drawn (hT : GraphAgreesWith φ K P T) (hinj : Injective φ) {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (hx : T.1.curve e t ∈ φ '' closedBox) :
    ∃ x ∈ P.ribbons, T.1.curve e t = φ x.framed.proj ∧
      framing T.1 e t = fderiv ℝ φ x.framed.proj x.framed.2 ∧
      speed T.1 e t = fderiv ℝ φ x.framed.proj x.direction.2 ∧ T.1.strandColour e = x.colour := by
  have hmem : ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
      RibbonPoint W (𝓡 3) V) ∈ (RibbonPicture.ofGraph T.1).ribbons :=
    ⟨e, t, ht, 1, one_pos, rfl⟩
  rw [hT.2.1] at hmem
  rcases hmem with hK | ⟨x, hx', hxe⟩
  · exact absurd hx (Set.disjoint_left.1 hT.1 (.inl ⟨_, hK, rfl⟩))
  have h1 := congrArg RibbonPoint.framed hxe
  have h2 := congrArg RibbonPoint.direction hxe
  have hp : x.direction.proj = x.framed.proj := hinj <|
    (congrArg Bundle.TotalSpace.proj h2).trans (congrArg Bundle.TotalSpace.proj h1).symm
  refine ⟨x, hx', (congrArg Bundle.TotalSpace.proj h1).symm, ?_, ?_,
    (congrArg RibbonPoint.colour hxe).symm⟩
  · have := congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) h1
    simp only [tangentMap, mfderiv_eq_fderiv] at this
    exact this.symm
  · have := congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) h2
    simp only [tangentMap, mfderiv_eq_fderiv, hp, one_smul] at this
    exact this.symm

/-- Off the cube a strand of one graph runs as one of the other. -/
lemma exists_same (hT : GraphAgreesWith φ K P T) (hP : P.points ⊆ closedBox)
    (hS : GraphAgreesWith φ K P' S) {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (hx : T.1.curve e t ∉ φ '' closedBox) :
    ∃ e' : S.1.Strand, ∃ u ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ S.1.curve e' u = T.1.curve e t ∧
      framing S.1 e' u = framing T.1 e t ∧ r • speed S.1 e' u = speed T.1 e t ∧
      S.1.strandColour e' = T.1.strandColour e := by
  have hmem : ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
      RibbonPoint W (𝓡 3) V) ∈ (RibbonPicture.ofGraph T.1).ribbons :=
    ⟨e, t, ht, 1, one_pos, rfl⟩
  rw [hT.2.1] at hmem
  have hK : ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
      RibbonPoint W (𝓡 3) V) ∈ (RibbonPicture.ofGraph S.1).ribbons := by
    rw [hS.2.1]
    exact Or.inl (hmem.resolve_right fun ⟨x, hx', hxe⟩ => hx ⟨x.framed.proj,
      hP (.inl ⟨x, hx', rfl⟩), congrArg (fun y : RibbonPoint W (𝓡 3) V => y.framed.proj) hxe⟩)
  obtain ⟨e', t', ht', r, hr, he'⟩ := hK
  obtain ⟨u, hu, hb, hc, hs⟩ := exists_unit_param S.1 e' ht'
  refine ⟨e', u, hu, r, hr, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact (congrArg (fun y : RibbonPoint W (𝓡 3) V => y.framed.proj) he').symm
  · show ((S.1.band e' u).2 : V) = _
    rw [hb]
    exact (congrArg (fun y : RibbonPoint W (𝓡 3) V => (y.framed.2 : V)) he').symm
  · rw [hs]
    have := congrArg (fun y : RibbonPoint W (𝓡 3) V => (y.direction.2 : V)) he'
    simp only [one_smul] at this
    exact this.symm
  · exact (congrArg RibbonPoint.colour he').symm

/-- A coupon is one of the drawing moved by the chart, or one of the outside. -/
lemma coupon_cases (hT : GraphAgreesWith φ K P T) (c : Fin T.1.numCoupons) :
    (∃ x ∈ P.coupons, T.1.label c = x.2 ∧
      ∀ (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1), T.1.coupon c q = φ (x.1 ⟨q, hq⟩)) ∨
    ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c) ∈ K.coupons ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' closedBox) := by
  have hmem : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c) :
      (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel W (CouponColour W)) ∈
      (RibbonPicture.ofGraph T.1).coupons := mem_range_self c
  rw [hT.2.1] at hmem
  rcases hmem with hK | ⟨x, hx, hxe⟩
  · exact .inr ⟨hK, fun q hq => Set.disjoint_left.1 hT.1
      (.inr (mem_iUnion₂.2 ⟨_, hK, ⟨q, hq⟩, rfl⟩))⟩
  · simp only [Prod.mk.injEq] at hxe
    exact .inl ⟨x, hx, hxe.2.symm, fun q hq => (congrFun hxe.1 ⟨q, hq⟩).symm⟩

/-! ### The coordinates of a chart -/

/-- The cube with half side `r`. -/
def box (r : ℝ) : Set V := {z | ∀ j, |z j| ≤ r}

lemma box_mono {r r' : ℝ} (h : r ≤ r') : box r ⊆ box r' := fun _ hz j => (hz j).trans h

lemma isCompact_box (r : ℝ) : IsCompact (box r) := by
  convert (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := -r) (b := r)).image
    (PiLp.continuous_toLp 2 _)
  ext z
  exact ⟨fun hz => ⟨z.ofLp, fun j _ => abs_le.1 (hz j), rfl⟩,
    fun ⟨f, hf, e⟩ j => e ▸ abs_le.2 (hf j trivial)⟩

variable {o : ManifoldOrientation (𝓡 3) V}

/-- The coordinates of a chart are smooth on its image. -/
lemma contDiffAt_invFun (hφ : IsPositiveEmbedding o φ) {x : V} (hx : x ∈ range φ) :
    ContDiffAt ℝ ∞ (invFun φ) x := by
  obtain ⟨p, rfl⟩ := hx
  let h := hφ.1.toOpenPartialHomeomorph
  have hl : h.symm (φ p) = p := h.left_inv (x := p) trivial
  have hsmooth := FrameParity.contDiff_of_isPositiveEmbedding hφ
  have hd : ContDiffAt ℝ ∞ h.symm (φ p) := h.contDiffAt_symm
    (f₀' := (LinearEquiv.ofInjectiveEndo _
      (FrameParity.injective_fderiv hφ p)).toContinuousLinearEquiv)
    (by rw [hφ.1.toOpenPartialHomeomorph_target]; exact mem_range_self p)
    (by
      rw [hl]
      exact (hsmooth.differentiable (by simp) p).hasFDerivAt)
    (by rw [hl]; exact hsmooth.contDiffAt)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hφ.1.isOpen_range.mem_nhds (mem_range_self p)] with y hy
  obtain ⟨y', rfl⟩ := hy
  rw [leftInverse_invFun hφ.1.injective y']
  exact (h.left_inv (x := y') trivial).symm

lemma continuousOn_invFun (hφ : IsPositiveEmbedding o φ) :
    ContinuousOn (invFun φ) (range φ) := fun _ hx =>
  (contDiffAt_invFun hφ hx).continuousAt.continuousWithinAt

/-- A linear map multiplies triple products by its determinant. -/
lemma triple_comp (A : V →L[ℝ] V) (a b c : V) : triple (A a) (A b) (A c) =
    (Matrix.of fun i j => A (EuclideanSpace.single j 1) i).det * triple a b c := by
  have h : ∀ (v : V) i, A v i = ∑ j, v j * A (EuclideanSpace.single j 1) i := fun v i => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [map_sum]
  simp only [triple_def, Matrix.det_fin_three, Matrix.of_apply]
  rw [h a 0, h a 1, h a 2, h b 0, h b 1, h b 2, h c 0, h c 1, h c 2]
  simp only [Fin.sum_univ_three]
  ring

/-- One on the cube of half side `1 + δ`, zero off that of `1 + 2 δ`. -/
def boxBump (δ : ℝ) (z : V) : ℝ :=
  ∏ j, Real.smoothTransition ((1 + 2 * δ - z j) / δ) *
    Real.smoothTransition ((1 + 2 * δ + z j) / δ)

/-- The bump carried to space by the chart. -/
def chartBump (φ : V → V) (δ : ℝ) : V → ℝ := (range φ).indicator (boxBump δ ∘ invFun φ)

lemma chartBump_mem_Icc (φ : V → V) (δ : ℝ) (x : V) : chartBump φ δ x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ range φ
  · rw [chartBump, indicator_of_mem hx, Function.comp_apply, boxBump]
    refine ⟨Finset.prod_nonneg fun j _ => mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _), Finset.prod_le_one (fun j _ => mul_nonneg
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) fun j _ =>
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · simp [chartBump, indicator_of_notMem hx]

variable {δ : ℝ}

lemma chartBump_eq_one (hinj : Injective φ) (hδ : 0 < δ) {z : V} (hz : z ∈ box (1 + δ)) :
    chartBump φ δ (φ z) = 1 := by
  rw [chartBump, indicator_of_mem (mem_range_self z), Function.comp_apply,
    leftInverse_invFun hinj z,
    boxBump]
  refine Finset.prod_eq_one fun j _ => ?_
  obtain ⟨l, r⟩ := abs_le.1 (hz j)
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), one_mul]

lemma chartBump_eq_zero (hinj : Injective φ) (hδ : 0 < δ) {x : V}
    (hx : x ∉ φ '' box (1 + 2 * δ)) : chartBump φ δ x = 0 := by
  by_cases hr : x ∈ range φ
  swap
  · exact indicator_of_notMem hr _
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨j, hj⟩ := not_forall.1 fun hz => hx ⟨z, hz, rfl⟩
  rw [chartBump, indicator_of_mem (mem_range_self z), Function.comp_apply,
    leftInverse_invFun hinj z,
    boxBump]
  refine Finset.prod_eq_zero (Finset.mem_univ j) (mul_eq_zero.2 ?_)
  rcases lt_abs.1 (not_le.1 hj) with h | h
  · exact .inl (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · exact .inr (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

lemma contDiff_chartBump_smul (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × V → G}
    (hF : ∀ p : ℝ × V, p.2 ∈ range φ → ContDiffAt ℝ 1 F p) :
    ContDiff ℝ 1 fun p : ℝ × V => chartBump φ δ p.2 • F p := contDiff_iff_contDiffAt.2 fun p => by
  by_cases hp : p.2 ∈ range φ
  · have hb : ContDiff ℝ 1 (boxBump δ) := contDiff_prod fun j _ =>
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hc : ContDiffAt ℝ 1 (boxBump δ ∘ invFun φ) p.2 :=
      hb.contDiffAt.comp _ ((contDiffAt_invFun hφ hp).of_le (by simp))
    refine ((hc.comp p contDiffAt_snd).smul (hF p hp)).congr_of_eventuallyEq ?_
    filter_upwards [(hφ.1.isOpen_range.preimage continuous_snd).mem_nhds hp] with y hy
    simp [chartBump, indicator_of_mem (show y.2 ∈ range φ from hy)]
  · have hcl : IsClosed (φ '' box (1 + 2 * δ)) :=
      ((isCompact_box _).image hφ.1.continuous).isClosed
    refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
      (fun h => hp (image_subset_range _ _ h))] with y hy
    rw [chartBump_eq_zero hφ.1.injective hδ hy, zero_smul]

/-- The vertical field of the chart. -/
def chartUp (φ : V → V) (x : V) : V :=
  fderiv ℝ φ (invFun φ x) (EuclideanSpace.single 2 1)

/-- Over the cube the vertical field of a positive chart is positive at a graph that is a drawing
there. -/
lemma chartUp_pos_of_mem (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {s t : List (TangleEnd W)} {d : SlicedTangle W (CouponColour W) s t} (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) :
    (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, T.1.curve e u ∈ φ '' closedBox →
      0 < triple (speed T.1 e u) (framing T.1 e u) (chartUp φ (T.1.curve e u))) ∧
    ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∈ φ '' closedBox →
      0 < triple ((ownPlacement T.1).squareDeriv c q (1, 0))
        ((ownPlacement T.1).squareDeriv c q (0, 1)) (chartUp φ (T.1.coupon c q)) := by
  have hdet := LinkingForm.det_fderiv_pos hφ
  have hinv : ∀ p, invFun φ (φ p) = p := leftInverse_invFun hφ.1.injective
  refine ⟨fun e u hu hx => ?_, fun c q hq hx => ?_⟩
  · obtain ⟨x, hxP, hc, hf, hs, -⟩ := exists_drawn hT hφ.1.injective
      (by rcases e with i | i; exacts [trivial, hu]) hx
    rw [hf, hs, chartUp, hc, hinv]
    refine lt_of_lt_of_eq (mul_pos (hdet _) ?_) (triple_comp _ _ _ _).symm
    obtain ⟨hfl, hpos⟩ := isFramedLeft_of_isDrawing hd hxP
    have key : ∀ a b : V, b 2 = 0 → 0 < a 0 * b 1 - a 1 * b 0 →
        0 < triple a b (EuclideanSpace.single 2 1) := fun a b e h => by
      simp [triple_def, e]
      linarith
    exact key _ _ hfl hpos
  · rcases coupon_cases hT c with ⟨x, hxP, -, hxe⟩ | ⟨-, hK⟩
    swap
    · exact absurd hx (hK q hq)
    obtain ⟨c₀, r, k, hr, hk, -, -, hfun⟩ := exists_flatCoupon_of_isDrawing hd hxP
    have heq : EqOn (T.1.coupon c) (φ ∘ flatCoupon c₀ r k) (Icc 0 1) := fun p hp => by
      rw [hxe p hp, hfun, Function.comp_apply]
    have hflat : DifferentiableAt ℝ (flatCoupon c₀ r k) q :=
      (RibbonExamples.contDiff_flatCoupon c₀ r k).differentiable (by simp) q
    have hφd := (FrameParity.contDiff_of_isPositiveEmbedding hφ).differentiable (by simp)
      (flatCoupon c₀ r k q)
    have hsd : ∀ w, (ownPlacement T.1).squareDeriv c q w =
        fderiv ℝ φ (flatCoupon c₀ r k q)
          ((r * w.1) • EuclideanSpace.single 0 1 + (k * w.2) • EuclideanSpace.single 1 1) :=
        fun w => by
      show fderivWithin ℝ (T.1.coupon c) (Icc 0 1) q w = _
      rw [fderivWithin_congr heq (heq hq), (hφd.comp q hflat).fderivWithin
        (PlacedFamily.uniqueDiffOn_square q hq), fderiv_comp q hφd hflat,
        ← RibbonExamples.differential_flatCoupon c₀ r k q w, differential, mfderiv_eq_fderiv]
      rfl
    rw [hsd, hsd, chartUp, heq hq, Function.comp_apply, hinv, triple_comp]
    refine mul_pos (hdet _) ?_
    simp [triple_def]
    positivity

/-- Off the cube a field that is positive at one graph is positive at the other. -/
lemma isPositive_outside {N : V → V} (hN : (ownPlacement S.1).IsPositiveField N)
    (hT : GraphAgreesWith φ K P T) (hP : P.points ⊆ closedBox) (hS : GraphAgreesWith φ K P' S) :
    (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, T.1.curve e u ∉ φ '' closedBox →
      0 < triple (speed T.1 e u) (framing T.1 e u) (N (T.1.curve e u))) ∧
    ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' closedBox →
      0 < triple ((ownPlacement T.1).squareDeriv c q (1, 0))
        ((ownPlacement T.1).squareDeriv c q (0, 1)) (N (T.1.coupon c q)) := by
  refine ⟨fun e u hu hx => ?_, fun c q hq hx => ?_⟩
  · obtain ⟨e', u', hu', r, hr, hc, hf, hs, -⟩ :=
      exists_same hT hP hS (by rcases e with i | i; exacts [trivial, hu]) hx
    have := hN.core e' u' hu'
    rw [ownPlacement_coreVelocity e' hu'] at this
    rw [← hc, ← hf, ← hs, show triple (r • speed S.1 e' u') (framing S.1 e' u') (N _) =
      r * triple (speed S.1 e' u') (framing S.1 e' u') (N (S.1.curve e' u')) by
        simp [triple_def]; ring]
    exact mul_pos hr this
  · rcases coupon_cases hT c with ⟨x, hxP, -, hxe⟩ | ⟨hK, -⟩
    · exact absurd ⟨_, hP (.inr (mem_iUnion₂.2 ⟨x, hxP, mem_range_self _⟩)), (hxe q hq).symm⟩ hx
    obtain ⟨c', hc'⟩ : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c) :
        (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel W (CouponColour W)) ∈
        (RibbonPicture.ofGraph S.1).coupons := by
      rw [hS.2.1]
      exact Or.inl hK
    simp only [Prod.mk.injEq] at hc'
    have heq : EqOn (T.1.coupon c) (S.1.coupon c') (Icc 0 1) :=
      fun p hp => (congrFun hc'.1 ⟨p, hp⟩).symm
    have := hN.square c' q hq
    have hsd : (ownPlacement T.1).squareDeriv c q = (ownPlacement S.1).squareDeriv c' q :=
      fderivWithin_congr heq (heq hq)
    rw [hsd, heq hq]
    exact this

/-- Graphs that are one picture outside a cube and drawings inside it have a common push to their
positive sides that is the upward translation of the coordinates near the cube. -/
theorem exists_pushOff (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {n : ℕ}
    {s t : List (TangleEnd W)} {d : Fin n → SlicedTangle W (CouponColour W) s t}
    {P : Fin n → SpacePicture W (CouponColour W)}
    {T : Fin n → ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}
    (h : ∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) :
    ∃ Ψ : ℝ → V → V, ContDiff ℝ 1 (uncurry Ψ) ∧ (∀ i, (ownPlacement (T i).1).IsPushOff Ψ) ∧
      ∃ δ > 0, ∀ ε, ∀ z ∈ box (1 + δ), Ψ ε (φ z) = φ (lift ε z) := by
  obtain ⟨N, hN, hNpos⟩ : ∃ N : V → V, ContDiff ℝ 1 N ∧ ∀ i,
      (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, (T i).1.curve e u ∉ φ '' closedBox →
        0 < triple (speed (T i).1 e u) (framing (T i).1 e u) (N ((T i).1.curve e u))) ∧
      ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (T i).1.coupon c q ∉ φ '' closedBox →
        0 < triple ((ownPlacement (T i).1).squareDeriv c q (1, 0))
          ((ownPlacement (T i).1).squareDeriv c q (0, 1)) (N ((T i).1.coupon c q)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, contDiff_const, fun i => i.elim0⟩
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨N, hN, hpos⟩ := (constFamily (T := (T i₀).1)).exists_positiveField (T i₀).2
    replace hN : ContDiff ℝ 1 (uncurry N) := hN.of_le (by simp)
    exact ⟨N 0, hN.comp (contDiff_const.prodMk contDiff_id), fun i => isPositive_outside
      (hpos 0 (left_mem_Icc.2 zero_le_one)) (h i).2 (points_subset_closedBox (h i).1) (h i₀).2⟩
  have hsm := FrameParity.contDiff_of_isPositiveEmbedding hφ
  have hinj := hφ.1.injective
  have hX : ContinuousOn (chartUp φ) (range φ) :=
    ((hsm.continuous_fderiv (by simp)).comp_continuousOn (continuousOn_invFun hφ)).clm_apply
      continuousOn_const
  have hup := fun i => chartUp_pos_of_mem hφ (h i).1 (h i).2
  -- where the vertical field is not positive, compact and off the cube
  let badCore : ∀ i, (T i).1.Strand → Set ℝ := fun i e => {u | u ∈ Icc (0 : ℝ) 1 ∧
    (T i).1.curve e u ∈ φ '' box 2 ∧
      triple (speed (T i).1 e u) (framing (T i).1 e u) (chartUp φ ((T i).1.curve e u)) ≤ 0}
  let badSquare : ∀ i, Fin (T i).1.numCoupons → Set (ℝ × ℝ) := fun i c => {q |
    q ∈ Icc (0 : ℝ × ℝ) 1 ∧ (T i).1.coupon c q ∈ φ '' box 2 ∧
      triple ((ownPlacement (T i).1).squareDeriv c q (1, 0))
        ((ownPlacement (T i).1).squareDeriv c q (0, 1)) (chartUp φ ((T i).1.coupon c q)) ≤ 0}
  have hbox : IsClosed (φ '' box 2) := ((isCompact_box 2).image hφ.1.continuous).isClosed
  let Bad : Set V :=
    ⋃ i, (⋃ e, (T i).1.curve e '' badCore i e) ∪ ⋃ c, (T i).1.coupon c '' badSquare i c
  have hBad : IsCompact Bad := by
    refine isCompact_iUnion fun i => (isCompact_iUnion fun e => ?_).union
      (isCompact_iUnion fun c => ?_)
    · have hcc : ContinuousOn ((T i).1.curve e) (Icc 0 1) :=
        ((ownPlacement_isEmbedded (T := (T i).1)).smooth_core e).continuousOn
      have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (T i).1.curve e ⁻¹' (φ '' box 2)) :=
        hcc.preimage_isClosed_of_isClosed isClosed_Icc hbox
      have hf : ContinuousOn (fun u => triple (speed (T i).1 e u) (framing (T i).1 e u)
          (chartUp φ ((T i).1.curve e u))) (Icc (0 : ℝ) 1 ∩ (T i).1.curve e ⁻¹' (φ '' box 2)) :=
        PlacedFamily.continuousOn_triple
          ((((ownPlacement_isEmbedded (T := (T i).1)).continuousOn_coreVelocity e).congr
            fun u hu => (ownPlacement_coreVelocity e hu).symm).mono inter_subset_left)
          (((contDiffOn_framing (T i).1 e).continuousOn.mono (by
            rcases e with j | j
            exacts [subset_univ _, subset_rfl])).mono inter_subset_left)
          (hX.comp (hcc.mono inter_subset_left) fun u hu => image_subset_range _ _ hu.2)
      refine IsCompact.image_of_continuousOn ?_ (hcc.mono fun u hu => hu.1)
      refine isCompact_Icc.of_isClosed_subset ?_ fun u hu => hu.1
      refine (congrArg IsClosed (Set.ext fun u => ?_)).mp
        (hf.preimage_isClosed_of_isClosed hcl (isClosed_Iic (a := (0 : ℝ))))
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    · have hsq := (ownPlacement_isEmbedded (T := (T i).1)).smooth_square c
      have hcl : IsClosed (Icc (0 : ℝ × ℝ) 1 ∩ (T i).1.coupon c ⁻¹' (φ '' box 2)) :=
        hsq.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hbox
      have hD : ∀ w : ℝ × ℝ, ContinuousOn (fun q => (ownPlacement (T i).1).squareDeriv c q w)
          (Icc 0 1) := fun w =>
        (hsq.continuousOn_fderivWithin PlacedFamily.uniqueDiffOn_square le_rfl).clm_apply
          continuousOn_const
      have hf : ContinuousOn (fun q => triple ((ownPlacement (T i).1).squareDeriv c q (1, 0))
          ((ownPlacement (T i).1).squareDeriv c q (0, 1)) (chartUp φ ((T i).1.coupon c q)))
          (Icc (0 : ℝ × ℝ) 1 ∩ (T i).1.coupon c ⁻¹' (φ '' box 2)) :=
        PlacedFamily.continuousOn_triple ((hD _).mono inter_subset_left)
          ((hD _).mono inter_subset_left)
          (hX.comp (hsq.continuousOn.mono inter_subset_left) fun q hq =>
            image_subset_range _ _ hq.2)
      refine IsCompact.image_of_continuousOn ?_ (hsq.continuousOn.mono fun u hu => hu.1)
      refine isCompact_Icc.of_isClosed_subset ?_ fun u hu => hu.1
      refine (congrArg IsClosed (Set.ext fun u => ?_)).mp
        (hf.preimage_isClosed_of_isClosed hcl (isClosed_Iic (a := (0 : ℝ))))
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hS : IsCompact (box 2 ∩ φ ⁻¹' Bad) :=
    (isCompact_box 2).inter_right (hBad.isClosed.preimage hφ.1.continuous)
  obtain ⟨m, hm, hm'⟩ := hS.exists_forall_le' (a := (1 : ℝ)) (f := fun z : V => ‖z.ofLp‖)
    (by fun_prop) fun z hz => by
    by_contra hle
    have hzb : z ∈ closedBox := fun j => (norm_le_pi_norm z.ofLp j).trans (not_lt.1 hle)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz.2
    rcases hi with hi | hi
    · obtain ⟨e, u, ⟨hu, -, hneg⟩, hue⟩ := mem_iUnion.1 hi
      exact not_lt.2 hneg ((hup i).1 e u hu ⟨z, hzb, hue.symm⟩)
    · obtain ⟨c, q, ⟨hq, -, hneg⟩, hqe⟩ := mem_iUnion.1 hi
      exact not_lt.2 hneg ((hup i).2 c q hq ⟨z, hzb, hqe.symm⟩)
  set δ := min ((m - 1) / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hoff : ∀ z ∈ box (1 + 2 * δ), φ z ∈ φ '' box 2 ∧ φ z ∉ Bad := fun z hz => by
    have h2 : z ∈ box 2 :=
      box_mono (by linarith [min_le_right ((m - 1) / 4) (1 / 2 : ℝ)]) hz
    refine ⟨⟨z, h2, rfl⟩, fun hb => ?_⟩
    have := hm' z ⟨h2, hb⟩
    have := (pi_norm_le_iff_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * δ)).2 fun j =>
      show ‖z.ofLp j‖ ≤ 1 + 2 * δ from hz j
    linarith [min_le_left ((m - 1) / 4) (1 / 2 : ℝ)]
  set ρ := chartBump φ δ
  let Ψ : ℝ → V → V := fun η x =>
    x + ρ x • (φ (lift η (invFun φ x)) - x) + (η * (1 - ρ x)) • N x
  have hρ : ContDiff ℝ 1 fun p : ℝ × V => ρ p.2 := by
    simpa only [smul_eq_mul, mul_one] using
      contDiff_chartBump_smul hφ hδ (F := fun _ => (1 : ℝ)) fun _ _ => contDiffAt_const
  have hlift : ContDiff ℝ ∞ fun p : ℝ × V => p.2 + p.1 • (EuclideanSpace.single 2 1 : V) := by
    fun_prop
  have hmove : ContDiff ℝ 1 fun p : ℝ × V => ρ p.2 • (φ (lift p.1 (invFun φ p.2)) - p.2) :=
    contDiff_chartBump_smul hφ hδ fun p hp =>
      (((hsm.comp hlift).of_le (by simp)).contDiffAt.comp p (contDiffAt_fst.prodMk
        (((contDiffAt_invFun hφ hp).of_le (by simp)).comp p contDiffAt_snd))).sub contDiffAt_snd
  have hΨ : ContDiff ℝ 1 (uncurry Ψ) :=
    (contDiff_snd.add hmove).add
      ((contDiff_fst.mul (contDiff_const.sub hρ)).smul (hN.comp contDiff_snd))
  have hfix : ∀ x, ρ x • (φ (invFun φ x) - x) = 0 := fun x => by
    by_cases hx : x ∈ range φ
    · rw [invFun_eq hx, sub_self, smul_zero]
    · rw [show ρ x = 0 from indicator_of_notMem hx _, zero_smul]
  have hzero : ∀ x, Ψ 0 x = x := fun x => by simp [Ψ, lift, hfix]
  have hderiv : ∀ x, deriv (fun η => Ψ η x) 0 = ρ x • chartUp φ x + (1 - ρ x) • N x := fun x => by
    have h1 : HasDerivAt (fun η : ℝ => lift η (invFun φ x)) (EuclideanSpace.single 2 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 (1 : ℝ) : V)).const_add
        (invFun φ x)).congr_deriv (one_smul ℝ _)
    have h2 : HasDerivAt (fun η => φ (lift η (invFun φ x))) (chartUp φ x) 0 :=
      ((hsm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq 0 h1 (by simp [lift])
    have h3 : HasDerivAt (fun η : ℝ => (η * (1 - ρ x)) • N x) ((1 - ρ x) • N x) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (1 - ρ x)).smul_const (N x)).congr_deriv (by rw [one_mul])
    exact ((((h2.sub_const x).const_smul (ρ x)).const_add x).add h3).deriv
  have hlin : ∀ a b u v : V, ∀ r : ℝ, triple a b (r • u + (1 - r) • v) =
      r * triple a b u + (1 - r) * triple a b v := fun a b u v r => by
    simp [triple_def]; ring
  have hconv : ∀ {a b x : V}, (x ∉ Bad → x ∈ φ '' box 2 → 0 < triple a b (chartUp φ x)) →
      (x ∉ φ '' closedBox → 0 < triple a b (N x)) →
      0 < triple a b (deriv (fun η => Ψ η x) 0) := fun {a b x} h1 h2 => by
    rw [hderiv, hlin]
    obtain ⟨ρ0, ρ1⟩ := chartBump_mem_Icc φ δ x
    rcases ρ0.eq_or_lt with h0 | h0
    · have hx : x ∉ φ '' closedBox := fun ⟨z, hz, e⟩ => by
        rw [← e, chartBump_eq_one hinj hδ (box_mono (by linarith) hz)] at h0
        exact zero_ne_one h0
      simpa [← h0, ρ] using h2 hx
    have hx : x ∈ φ '' box (1 + 2 * δ) := by
      by_contra hx
      exact h0.ne' (chartBump_eq_zero hinj hδ hx)
    obtain ⟨z, hz, rfl⟩ := hx
    have hup0 := h1 (hoff z hz).2 (hoff z hz).1
    rcases ρ1.eq_or_lt with h1' | h1'
    · simpa [ρ, h1'] using hup0
    refine add_pos (mul_pos h0 hup0) (mul_pos (sub_pos.2 h1') (h2 fun ⟨w, hw, e⟩ => ?_))
    rw [← e, chartBump_eq_one hinj hδ (box_mono (by linarith) hw)] at h1'
    exact lt_irrefl _ h1'
  refine ⟨Ψ, hΨ, fun i => ⟨hΨ, hzero, ⟨fun e u hu => ?_, fun c q hq => ?_⟩⟩, δ, hδ,
    fun ε z hz => ?_⟩
  · rw [ownPlacement_coreVelocity e hu]
    show 0 < triple _ (framing (T i).1 e u) (deriv (fun η => Ψ η ((T i).1.curve e u)) 0)
    refine hconv (fun hb hx => not_le.1 fun hle => hb ?_) ((hNpos i).1 e u hu)
    exact mem_iUnion.2 ⟨i, .inl (mem_iUnion.2 ⟨e, u, ⟨hu, hx, hle⟩, rfl⟩)⟩
  · refine hconv (fun hb hx => not_le.1 fun hle => hb ?_) ((hNpos i).2 c q hq)
    exact mem_iUnion.2 ⟨i, .inr (mem_iUnion.2 ⟨c, q, ⟨hq, hx, hle⟩, rfl⟩)⟩
  · simp [Ψ, ρ, chartBump_eq_one hinj hδ hz, leftInverse_invFun hinj z]

end Canon.Skein.RibbonLinking
