import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventLegs
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StripPieces

/-!
# Segments of inscribed polygons in strips at coupons

The segments of an inscribed polygon in the band of a strip have the names of their strands: all
their nodes are on these, at a vertex the name goes on in the same direction, and a segment at a
place of the coupon has the name of the leg to this place.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.segmentName`: the strand of a segment.
* `Canon.Skein.RibbonLevel.Strands.Family.IsSegmentInBand`: the segment stays in the band.
* `Canon.Skein.RibbonLevel.Strands.Family.IsStripPolygon`: a polygon with short enough pieces.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

lemma centredPlace_inl_lt {l : CouponLabel κ Coupon} {i j : Fin l.bottom.length} (h : i < j) :
    (centredPlace l (.inl i)).1 < (centredPlace l (.inl j)).1 := by
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [centredPlace, CouponLabel.portPoint, Sum.elim_inl]
  gcongr

lemma centredPlace_inr_lt {l : CouponLabel κ Coupon} {i j : Fin l.top.length} (h : i < j) :
    (centredPlace l (.inr i)).1 < (centredPlace l (.inr j)).1 := by
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [centredPlace, CouponLabel.portPoint, Sum.elim_inr]
  gcongr

namespace Strands.Family

variable {K : Strands κ Coupon} (F : K.Family) (s : ℝ) {c : Fin K.numCoupons}
  (Z : CouponStrip (K.label c)) (N : ℕ)

/-- The segment stays in the band. -/
def IsSegmentInBand (k : Fin (K.shape N).numSegments) : Prop :=
  F.IsPieceInBand s Z N ((K.pieceEquiv N).symm k).1 ((K.pieceEquiv N).symm k).2

/-- The name of a segment: that of the strand through the middle of its piece. -/
def segmentName (k : Fin (K.shape N).numSegments) : Option Z.Strand :=
  F.pieceName s Z N ((K.pieceEquiv N).symm k).1 ((K.pieceEquiv N).symm k).2

/-- The polygon is admissible and so fine that no piece changes its height by `g`, this being
small against the spacing of the places. -/
structure IsStripPolygon (g : ℝ) : Prop where
  isRibbon : F.IsRibbon s
  isStrip : F.IsStrip s c Z
  isAdmissible : (F.polygon N s).IsAdmissible
  height_near : ∀ e (j : Fin (N + 1)), ∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true),
    ∀ t' ∈ Icc (pieceParam N j false) (pieceParam N j true),
      |(F.curve e s t).1 1 - (F.curve e s t').1 1| < g
  spacing : ∀ p q : (K.label c).Port,
    (centredPlace (K.label c) p).2 = (centredPlace (K.label c) q).2 →
    (centredPlace (K.label c) p).1 < (centredPlace (K.label c) q).1 →
      4 * g / Z.boxHeight < (centredPlace (K.label c) q).1 - (centredPlace (K.label c) p).1

variable {F s Z N} {g : ℝ} (h : F.IsStripPolygon s Z N g) {k k' : Fin (K.shape N).numSegments}

@[simp]
lemma segmentName_segment (e : K.Curve) (j : Fin (N + 1)) :
    F.segmentName s Z N (K.segment N e j) = F.pieceName s Z N e j := by
  simp [segmentName, segment]

@[simp]
lemma isSegmentInBand_segment (e : K.Curve) (j : Fin (N + 1)) :
    F.IsSegmentInBand s Z N (K.segment N e j) ↔ F.IsPieceInBand s Z N e j := by
  simp [IsSegmentInBand, segment]

/-- The data of a segment as a piece. -/
lemma exists_piece (k : Fin (K.shape N).numSegments) : ∃ e j, K.segment N e j = k :=
  K.exists_segment_eq N k

lemma pieceParam_mem_piece (j : Fin (N + 1)) (b : Bool) :
    pieceParam N j b ∈ Icc (pieceParam N j false) (pieceParam N j true) := by
  cases b
  exacts [left_mem_Icc.2 (pieceParam_lt N j).le, right_mem_Icc.2 (pieceParam_lt N j).le]

include h

/-- A segment with a node near the middle height stays in the band. -/
lemma isSegmentInBand_of_node {b : Bool} {x : ℝ} (hx : x + g ≤ Z.radius)
    (hk : |(F.polygon N s).pos ((K.shape N).node k b) 1 - Z.centre 1| < x) :
    F.IsSegmentInBand s Z N k := by
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [polygon_pos h.isRibbon] at hk
  rw [isSegmentInBand_segment]
  intro t ht
  have h1 := h.height_near e j t ht _ (pieceParam_mem_piece j b)
  have h2 := abs_sub_le ((F.curve e s t).1 1) ((F.curve e s (pieceParam N j b)).1 1) (Z.centre 1)
  linarith

/-- The two ends of a segment differ little in height. -/
lemma abs_node_sub_lt (b b' : Bool) :
    |(F.polygon N s).pos ((K.shape N).node k b) 1 -
      (F.polygon N s).pos ((K.shape N).node k b') 1| < g := by
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [polygon_pos h.isRibbon, polygon_pos h.isRibbon]
  exact h.height_near e j _ (pieceParam_mem_piece j b) _ (pieceParam_mem_piece j b')

variable (hk : F.IsSegmentInBand s Z N k)
include hk

lemma abs_node_lt (b : Bool) :
    |(F.polygon N s).pos ((K.shape N).node k b) 1 - Z.centre 1| < Z.radius := by
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [isSegmentInBand_segment] at hk
  rw [polygon_pos h.isRibbon]
  exact hk _ (pieceParam_mem_piece j b)

/-- A node of a segment in the band is a vertex or the coupon. -/
lemma node_cases (b : Bool) :
    (∃ v, (K.shape N).node k b = .inl v) ∨ (K.shape N).node k b = .inr (.inl c) := by
  have hy := abs_lt.1 (abs_node_lt h hk b)
  have hy' : (F.polygon N s).pos ((K.shape N).node k b) 1 ∈
      Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) := ⟨by linarith, by linarith⟩
  have hI := h.isStrip.band_subset hy'
  rcases hn : (K.shape N).node k b with v | c' | i | i
  · exact Or.inl ⟨v, rfl⟩
  · refine Or.inr (congrArg (fun d => Sum.inr (Sum.inl d)) (by_contra fun hne => ?_))
    rw [hn] at hy'
    exact h.isStrip.coupon_notMem c' hne hy'
  all_goals simp [hn, Layout.pos] at hI

/-- All nodes of a segment in the band are on its strand. -/
lemma exists_onStrand :
    ∃ ℓ, F.segmentName s Z N k = some ℓ ∧
      ∀ b, Z.OnStrand ((F.polygon N s).pos ((K.shape N).node k b)) ℓ := by
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [isSegmentInBand_segment] at hk
  obtain ⟨ℓ, hn, hon⟩ := exists_pieceName h.isRibbon h.isStrip hk
  refine ⟨ℓ, by simpa using hn, fun b => ?_⟩
  rw [polygon_pos h.isRibbon]
  set u := pieceParam N j false
  set v := pieceParam N j true
  have hcl : IsClosed (Icc u v ∩ (fun w => (F.curve e s w).1) ⁻¹'
      {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z ℓ}) :=
    (continuous_fst.comp_continuousOn ((continuous_fst.comp_continuousOn
      (continuousOn_data F s e)).mono (piece_subset N j))).preimage_isClosed_of_isClosed
      isClosed_Icc (CouponStrip.isClosed_onStrand ℓ)
  have hsub : Ioo u v ⊆ Icc u v ∩ (fun w => (F.curve e s w).1) ⁻¹'
      {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z ℓ} := fun w hw =>
    ⟨Ioo_subset_Icc_self hw, (hk w (Ioo_subset_Icc_self hw)).le,
      hon w (Ioo_subset_Icc_self hw) (piece_interior h.isRibbon h.isStrip hw)⟩
  have := (closure_minimal hsub hcl)
    (by rw [closure_Ioo (pieceParam_lt N j).ne]; exact pieceParam_mem_piece j b)
  exact this.2.2

/-- A vertex of a leg is framed along the coupon, to the left. -/
lemma leg_frame {p : (K.label c).Port} (hp : F.segmentName s Z N k = some (.inr p)) {b : Bool}
    (hb : (F.polygon N s).pos ((K.shape N).node k b) ≠ Z.centre) :
    (F.polygon N s).frame k b 1 = 0 ∧ (F.polygon N s).frame k b 2 = 0 ∧
      0 < (F.polygon N s).frame k b 0 * frameSign ((K.label c).portEnd p) := by
  obtain ⟨ℓ, hn, hon⟩ := exists_onStrand h hk
  obtain rfl : ℓ = .inr p := Option.some.inj (hn.symm.trans hp)
  have hon' := hon b
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [isSegmentInBand_segment] at hk
  rw [polygon_pos h.isRibbon] at hb hon'
  rw [polygon_frame h.isRibbon]
  have hm := pieceParam_mem_piece j b
  obtain ⟨h1, h2⟩ := abs_lt.1 (hk _ hm)
  obtain ⟨ℓ', hℓ', hfr⟩ := h.isStrip.exists_strand e _ (piece_subset N j hm)
    ⟨by linarith, by linarith⟩
  exact hfr p (CouponStrip.onStrand_unique (hk _ hm).le hb hℓ' hon')

/-- A segment in the band is not horizontal. -/
lemma dir_ne_zero : (F.polygon N s).dir k 1 ≠ 0 := by
  obtain ⟨e, j, rfl⟩ := exists_piece k
  rw [isSegmentInBand_segment] at hk
  rw [Layout.dir_apply_one, polygon_pos h.isRibbon, polygon_pos h.isRibbon, sub_ne_zero]
  rcases height_mono h.isStrip hk with ⟨-, hm⟩ | ⟨-, hm⟩
  · exact (hm (pieceParam_mem_piece j false) (pieceParam_mem_piece j true)
      (pieceParam_lt N j)).ne'
  · exact (hm (pieceParam_mem_piece j false) (pieceParam_mem_piece j true)
      (pieceParam_lt N j)).ne

/-- Two segments of one name in the band share no height inside. -/
lemma segment_eq_of_height (hk' : F.IsSegmentInBand s Z N k')
    (hn : F.segmentName s Z N k = F.segmentName s Z N k') {y : ℝ}
    (hy : ((F.polygon N s).pos ((K.shape N).node k false) 1 - y) *
      ((F.polygon N s).pos ((K.shape N).node k true) 1 - y) < 0)
    (hy' : ((F.polygon N s).pos ((K.shape N).node k' false) 1 - y) *
      ((F.polygon N s).pos ((K.shape N).node k' true) 1 - y) < 0) : k = k' := by
  have inner : ∀ (e : K.Curve) (j : Fin (N + 1)),
      ((F.curve e s (pieceParam N j false)).1 1 - y) *
        ((F.curve e s (pieceParam N j true)).1 1 - y) < 0 →
      ∃ t ∈ Ioo (pieceParam N j false) (pieceParam N j true), (F.curve e s t).1 1 = y := by
    intro e j hy
    have hc : ContinuousOn (fun t => (F.curve e s t).1 1)
        (Icc (pieceParam N j false) (pieceParam N j true)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn
        (continuous_fst.comp_continuousOn ((continuous_fst.comp_continuousOn
          (continuousOn_data F s e)).mono (piece_subset N j)))
    rcases mul_neg_iff.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' (pieceParam_lt N j).le hc ⟨by linarith, by linarith⟩
    · exact intermediate_value_Ioo (pieceParam_lt N j).le hc ⟨by linarith, by linarith⟩
  obtain ⟨e, j, rfl⟩ := exists_piece k
  obtain ⟨e', j', rfl⟩ := exists_piece k'
  rw [isSegmentInBand_segment] at hk hk'
  simp only [segmentName_segment] at hn
  simp only [polygon_pos h.isRibbon] at hy hy'
  obtain ⟨t, ht, hty⟩ := inner e j hy
  obtain ⟨t', ht', hty'⟩ := inner e' j' hy'
  obtain ⟨rfl, rfl⟩ := piece_eq_of_height h.isRibbon h.isStrip hk hk' hn ht ht'
    (hty.trans hty'.symm)
  rfl

omit hk

/-- At a vertex in the band the segments go on in one direction with one name. -/
lemma vertex_segments {v : Fin (K.shape N).numVertices}
    (h₀ : F.IsSegmentInBand s Z N ((K.shape N).segmentAt v true))
    (h₁ : F.IsSegmentInBand s Z N ((K.shape N).segmentAt v false)) :
    F.segmentName s Z N ((K.shape N).segmentAt v true) =
        F.segmentName s Z N ((K.shape N).segmentAt v false) ∧
      (0 < (F.polygon N s).dir ((K.shape N).segmentAt v true) 1 ↔
        0 < (F.polygon N s).dir ((K.shape N).segmentAt v false) 1) := by
  have hv := fun b => (K.shape N).node_segmentAt v b
  have hne : ∀ n, n ≠ .inl v → (F.polygon N s).pos n ≠ (F.polygon N s).pos (.inl v) :=
    fun n hn e => hn (h.isAdmissible.pos_injective e)
  have hcentre : (F.polygon N s).pos (.inl v) ≠ Z.centre := fun e =>
    hne (.inr (.inl c)) (by simp) ((show (F.polygon N s).pos (.inr (.inl c)) = Z.centre from
      h.isStrip.centre_eq).trans e.symm)
  obtain ⟨ℓ₀, hn₀, hon₀⟩ := exists_onStrand h h₀
  obtain ⟨ℓ₁, hn₁, hon₁⟩ := exists_onStrand h h₁
  have a₀ := hon₀ true
  have a₁ := hon₁ false
  have hy := (abs_node_lt h h₀ true).le
  rw [hv] at a₀ a₁ hy
  refine ⟨by rw [hn₀, hn₁, CouponStrip.onStrand_unique hy hcentre a₀ a₁], ?_⟩
  obtain ⟨e, j, hej⟩ := exists_piece ((K.shape N).segmentAt v true)
  obtain ⟨e', j', hej'⟩ := exists_piece ((K.shape N).segmentAt v false)
  rw [← hej, isSegmentInBand_segment] at h₀
  rw [← hej', isSegmentInBand_segment] at h₁
  have p₀ : (F.curve e s (pieceParam N j true)).1 = (F.polygon N s).pos (.inl v) := by
    rw [← polygon_pos h.isRibbon, hej, hv]
  have p₁ : (F.curve e' s (pieceParam N j' false)).1 = (F.polygon N s).pos (.inl v) := by
    rw [← polygon_pos h.isRibbon, hej', hv]
  obtain ⟨-, hvel⟩ := h.isRibbon.eq_velocity (pieceParam_mem N j true) (pieceParam_mem N j' false)
    (p₀.trans p₁.symm) fun c' e'' =>
      hne (.inr (.inl c')) (by simp) (p₀.symm.trans e'').symm
  have key : ∀ (e : K.Curve) (j : Fin (N + 1)) (b : Bool), F.IsPieceInBand s Z N e j →
      (0 < (F.polygon N s).dir (K.segment N e j) 1 ↔
        0 < F.velocity e s (pieceParam N j b) 1) := by
    intro e j b hj
    rw [Layout.dir_apply_one, polygon_pos h.isRibbon, polygon_pos h.isRibbon]
    rcases height_mono h.isStrip hj with ⟨hp, hm⟩ | ⟨hp, hm⟩
    · have := hm (pieceParam_mem_piece j false) (pieceParam_mem_piece j true) (pieceParam_lt N j)
      exact iff_of_true (sub_pos.2 this) (hp _ (pieceParam_mem_piece j b))
    · have := hm (pieceParam_mem_piece j false) (pieceParam_mem_piece j true) (pieceParam_lt N j)
      exact iff_of_false (not_lt.2 (sub_nonpos.2 this.le)) (hp _ (pieceParam_mem_piece j b)).not_gt
  rw [← hej, ← hej', key e j true h₀, key e' j' false h₁, hvel]

/-- A segment at a place of the coupon runs along a leg to a place on the same side. -/
lemma exists_leg (hg : g ≤ Z.radius / 2) (p : (K.label c).Port) :
    F.IsSegmentInBand s Z N ((K.shape N).segmentAtStop (.inl ⟨c, p⟩)) ∧
      ∃ q σ, F.segmentName s Z N ((K.shape N).segmentAtStop (.inl ⟨c, p⟩)) = some (.inr q) ∧
        q.isRight = p.isRight ∧ 0 < σ ∧ σ < 2 * g / Z.boxHeight ∧
        (F.polygon N s).outward (.inl ⟨c, p⟩) = !₂[Z.legOffset q σ, Z.legRise q σ, 0] := by
  set P := F.polygon N s
  set k := (K.shape N).segmentAtStop (.inl ⟨c, p⟩)
  set b := stopArrives (label := (K.shape N).label) (K.shape N).bottom (K.shape N).top
    (.inl ⟨c, p⟩)
  have hnode : (K.shape N).node k b = .inr (.inl c) := (K.shape N).node_segmentAtStop _
  have hc : P.pos ((K.shape N).node k b) = Z.centre := by rw [hnode]; exact h.isStrip.centre_eq
  have hband : F.IsSegmentInBand s Z N k := isSegmentInBand_of_node h (x := Z.radius / 2)
    (by linarith) (b := b) (by rw [hc]; simpa using half_pos Z.radius_pos)
  refine ⟨hband, ?_⟩
  have hout : P.outward (.inl ⟨c, p⟩) = P.pos ((K.shape N).node k (!b)) - Z.centre := by
    rw [Layout.outward_eq, ← hc]
    show (if b = true then -P.dir k else P.dir k) = _
    cases b <;> simp [Layout.dir]
  obtain ⟨ℓ, hn, hon⟩ := exists_onStrand h hband
  have hcb := hon b
  rw [hc] at hcb
  rcases ℓ with i | q
  · have := Z.lt_abs_other i (Z.centre 1) ⟨by linarith [Z.radius_pos], by linarith [Z.radius_pos]⟩
    rw [← show Z.centre = Z.other i (Z.centre 1) from hcb] at this
    simp at this
    linarith [Z.halfWidth_pos]
  obtain ⟨σ, hσ, hpt⟩ := hon (!b)
  have hout' : P.outward (.inl ⟨c, p⟩) = !₂[Z.legOffset q σ, Z.legRise q σ, 0] := by
    rw [hout, hpt, add_sub_cancel_left]
  have hsign : bif p.isRight then 0 < Z.legRise q σ else Z.legRise q σ < 0 := by
    rcases p with i | i
    · have := h.isAdmissible.outward_bottom c i
      rw [show (F.polygon N s).outward (.inl ⟨c, .inl i⟩) = _ from hout'] at this
      simpa using this
    · have := h.isAdmissible.outward_top c i
      rw [show (F.polygon N s).outward (.inl ⟨c, .inr i⟩) = _ from hout'] at this
      simpa using this
  have hlt : |Z.legRise q σ| < g := by
    have h1 := abs_node_sub_lt h (k := k) (!b) b
    rw [hc, hpt] at h1
    simpa using h1
  simp only [CouponStrip.legRise, CouponStrip.side_eq] at hsign hlt
  refine ⟨q, σ, hn, ?_, ?_, ?_, hout'⟩
  · have := mul_nonneg Z.boxHeight_pos.le hσ.1
    cases hp : p.isRight <;> cases hq : q.isRight <;> simp_all <;> linarith
  · refine hσ.1.lt_of_ne fun h0 => ?_
    cases hp : p.isRight <;> simp [hp, ← h0] at hsign
  · rw [abs_mul, abs_mul, abs_of_pos Z.boxHeight_pos, abs_of_nonneg hσ.1] at hlt
    rw [lt_div_iff₀ Z.boxHeight_pos]
    split_ifs at hlt <;> norm_num at hlt <;> linarith

/-- A segment at a place of the coupon has the name of the leg to it. -/
lemma segmentName_stop (hg : g ≤ Z.radius / 2) (p : (K.label c).Port) :
    F.segmentName s Z N ((K.shape N).segmentAtStop (.inl ⟨c, p⟩)) = some (.inr p) := by
  choose hband q σ hname hside hσ0 hσ hout using exists_leg h hg
  have h2 : ∀ r : (K.label c).Port, |(centredPlace (K.label c) r).1| * σ r ≤ g / Z.boxHeight :=
    fun r => by
      have h3 : |(centredPlace (K.label c) r).1| * σ r ≤ 1 / 2 * σ r :=
        mul_le_mul_of_nonneg_right (abs_centredPlace_lt _ r).le (hσ0 r).le
      have h4 := hσ r
      rw [mul_div_assoc] at h4
      linarith
  -- legs on one side are in their order
  have order : ∀ a a' : (K.label c).Port, a ≠ a' → a.isRight = a'.isRight →
      (F.polygon N s).outward (.inl ⟨c, a⟩) 0 / |(F.polygon N s).outward (.inl ⟨c, a⟩) 1| <
        (F.polygon N s).outward (.inl ⟨c, a'⟩) 0 / |(F.polygon N s).outward (.inl ⟨c, a'⟩) 1| →
      q a ≠ q a' →
      (centredPlace (K.label c) (q a)).1 < (centredPlace (K.label c) (q a')).1 := by
    intro a a' _ hs' hlt hne
    have e : ∀ r : (K.label c).Port, (F.polygon N s).outward (.inl ⟨c, r⟩) 0 /
        |(F.polygon N s).outward (.inl ⟨c, r⟩) 1| =
        2 * Z.boxWidth / Z.boxHeight * ((centredPlace (K.label c) (q r)).1 * (2 - σ r)) := by
      intro r
      have habs : |(centredPlace (K.label c) (q r)).2| = 1 / 2 := by
        rw [CouponStrip.side_eq]; split_ifs <;> norm_num
      simp only [hout r, CouponStrip.legOffset, CouponStrip.legRise]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_mul, abs_mul, abs_of_pos Z.boxHeight_pos, abs_of_pos (hσ0 r), habs]
      field_simp [(hσ0 r).ne', Z.boxHeight_pos.ne']
    rw [e, e] at hlt
    have hlt' := lt_of_mul_lt_mul_left hlt
      (div_nonneg (mul_nonneg zero_le_two Z.boxWidth_pos.le) Z.boxHeight_pos.le)
    by_contra hle
    have hgt := (not_lt.1 hle).lt_of_ne fun e' => hne (centredPlace_injective _
      (Prod.ext e' (by simp [CouponStrip.side_eq, hside, hs'])).symm)
    have hsp := h.spacing (q a') (q a) (by simp [CouponStrip.side_eq, hside, hs']) hgt
    have b1 : |(centredPlace (K.label c) (q a)).1 * σ a| ≤ g / Z.boxHeight := by
      rw [abs_mul, abs_of_pos (hσ0 a)]
      exact (mul_le_mul_of_nonneg_right (abs_centredPlace_lt _ (q a)).le (hσ0 a).le).trans
        (by rw [mul_div_assoc] at *; linarith [hσ a, h2 a])
    have b2 : |(centredPlace (K.label c) (q a')).1 * σ a'| ≤ g / Z.boxHeight := by
      rw [abs_mul, abs_of_pos (hσ0 a')]
      exact (mul_le_mul_of_nonneg_right (abs_centredPlace_lt _ (q a')).le (hσ0 a').le).trans
        (by rw [mul_div_assoc] at *; linarith [hσ a', h2 a'])
    have := abs_le.1 b1
    have := abs_le.1 b2
    rw [mul_div_assoc] at hsp
    linarith
  -- different places give different names
  have qne : ∀ a a' : (K.label c).Port, a.isRight = a'.isRight → q a = q a' → a = a' := by
    intro a a' hs' he
    have heq : (K.shape N).segmentAtStop (.inl ⟨c, a⟩) =
        (K.shape N).segmentAtStop (.inl ⟨c, a'⟩) := by
      set δ := min (|(F.polygon N s).outward (.inl ⟨c, a⟩) 1|)
        (|(F.polygon N s).outward (.inl ⟨c, a'⟩) 1|) / 2
      set y := if a.isRight then Z.centre 1 + δ else Z.centre 1 - δ
      have hne1 : ∀ r : (K.label c).Port, (F.polygon N s).outward (.inl ⟨c, r⟩) 1 ≠ 0 := by
        rintro (i | i)
        exacts [(h.isAdmissible.outward_bottom c i).ne, (h.isAdmissible.outward_top c i).ne']
      have hδ : 0 < δ := half_pos (lt_min (abs_pos.2 (hne1 a)) (abs_pos.2 (hne1 a')))
      have between : ∀ r : (K.label c).Port, r.isRight = a.isRight →
          δ < |(F.polygon N s).outward (.inl ⟨c, r⟩) 1| →
          ((F.polygon N s).pos ((K.shape N).node ((K.shape N).segmentAtStop (.inl ⟨c, r⟩))
              false) 1 - y) *
            ((F.polygon N s).pos ((K.shape N).node ((K.shape N).segmentAtStop (.inl ⟨c, r⟩))
              true) 1 - y) < 0 := by
        intro r hr hlt
        have hnode := (K.shape N).node_segmentAtStop (Sum.inl ⟨c, r⟩)
        have hcc : (F.polygon N s).pos ((K.shape N).stopNode (.inl ⟨c, r⟩)) 1 = Z.centre 1 :=
          congrArg (fun z : Point => z 1) h.isStrip.centre_eq
        have hs := hne1 r
        have hsg : bif a.isRight then 0 < (F.polygon N s).outward (.inl ⟨c, r⟩) 1
            else (F.polygon N s).outward (.inl ⟨c, r⟩) 1 < 0 := by
          rw [← hr]
          rcases r with i | i
          exacts [h.isAdmissible.outward_bottom c i, h.isAdmissible.outward_top c i]
        rw [Layout.outward_eq] at hlt hsg
        cases hb : stopArrives (label := (K.shape N).label) (K.shape N).bottom (K.shape N).top
            (.inl ⟨c, r⟩) <;> rw [hb] at hlt hsg hnode <;>
          simp [Layout.dir] at hlt hsg <;> rw [hnode] at hlt hsg ⊢ <;>
          cases ha : a.isRight <;> simp [ha, y, hcc] at hsg ⊢ <;>
          rcases lt_abs.1 hlt with hlt | hlt <;> nlinarith [hcc]
      refine segment_eq_of_height h (hband a) (hband a') ?_ (between a rfl ?_)
        (between a' hs'.symm ?_)
      · rw [hname a, hname a', he]
      · exact (half_lt_self (lt_min (abs_pos.2 (hne1 a)) (abs_pos.2 (hne1 a')))).trans_le
          (min_le_left _ _)
      · exact (half_lt_self (lt_min (abs_pos.2 (hne1 a)) (abs_pos.2 (hne1 a')))).trans_le
          (min_le_right _ _)
    rcases a with i | i <;> rcases a' with i' | i' <;> simp at hs'
    · exact congrArg Sum.inl (h.isAdmissible.below_injective (.inr c) heq)
    · exact congrArg Sum.inr (h.isAdmissible.above_injective (.inr c) heq)
  rw [hname p]
  refine congrArg (fun r => some (Sum.inr r)) ?_
  rcases p with i | i
  · have hq : ∀ j, ∃ j', q (.inl j) = .inl j' := fun j => by
      have := hside (.inl j)
      cases hqj : q (.inl j) <;> simp [hqj] at this ⊢
    choose f hf using hq
    have hmono : StrictMono f := fun a a' haa => by
      have hne : q (.inl a) ≠ q (.inl a') := fun e =>
        haa.ne (Sum.inl_injective (qne _ _ rfl e))
      have hrat : (F.polygon N s).outward (.inl ⟨c, .inl a⟩) 0 /
          |(F.polygon N s).outward (.inl ⟨c, .inl a⟩) 1| <
          (F.polygon N s).outward (.inl ⟨c, .inl a'⟩) 0 /
            |(F.polygon N s).outward (.inl ⟨c, .inl a'⟩) 1| := by
        rw [abs_of_neg (h.isAdmissible.outward_bottom c a),
          abs_of_neg (h.isAdmissible.outward_bottom c a')]
        exact h.isAdmissible.order_bottom c haa
      have h3 := order _ _ (fun e => haa.ne (Sum.inl_injective e)) rfl hrat hne
      rw [hf, hf] at h3
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with e | e
      · exact hne (by rw [hf, hf, e])
      · exact (centredPlace_inl_lt e).not_gt h3
    rw [hf, le_antisymm (hmono.le_id i) (hmono.id_le i)]
    rfl
  · have hq : ∀ j, ∃ j', q (.inr j) = .inr j' := fun j => by
      have := hside (.inr j)
      cases hqj : q (.inr j) <;> simp [hqj] at this ⊢
    choose f hf using hq
    have hmono : StrictMono f := fun a a' haa => by
      have hne : q (.inr a) ≠ q (.inr a') := fun e =>
        haa.ne (Sum.inr_injective (qne _ _ rfl e))
      have hrat : (F.polygon N s).outward (.inl ⟨c, .inr a⟩) 0 /
          |(F.polygon N s).outward (.inl ⟨c, .inr a⟩) 1| <
          (F.polygon N s).outward (.inl ⟨c, .inr a'⟩) 0 /
            |(F.polygon N s).outward (.inl ⟨c, .inr a'⟩) 1| := by
        rw [abs_of_pos (h.isAdmissible.outward_top c a),
          abs_of_pos (h.isAdmissible.outward_top c a')]
        exact h.isAdmissible.order_top c haa
      have h3 := order _ _ (fun e => haa.ne (Sum.inr_injective e)) rfl hrat hne
      rw [hf, hf] at h3
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with e | e
      · exact hne (by rw [hf, hf, e])
      · exact (centredPlace_inr_lt e).not_gt h3
    rw [hf, le_antisymm (hmono.le_id i) (hmono.id_le i)]
    rfl

end Strands.Family

end Canon.Skein.RibbonLevel

end
