import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedLayouts

/-!
# Layouts with turned legs have one word

Between the two layouts the words of the turns from the angle at a height to whole turns commute
with all slabs: with passing vertices near a coupon as both follow the turned legs, at the coupon
as whole turns round it cancel, and elsewhere as the layouts agree and these words are empty.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsTurned.wordIsotopic_word`
-/

noncomputable section

open Set Real AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L L' : Layout S}

/-- With the same heights of all nodes the lower and upper nodes are the same. -/
theorem lowNode_congr (hn : ∀ n, L'.pos n 1 = L.pos n 1) (k : Fin S.numSegments) :
    L'.lowNode k = L.lowNode k ∧ L'.highNode k = L.highNode k := by
  simp only [lowNode, highNode, dir_one_congr hn, and_self]

/-- With the same heights of all nodes the same segments go on upwards from a height. -/
theorem across_iff_congr (hn : ∀ n, L'.pos n 1 = L.pos n 1) {c : ℝ} (k : Fin S.numSegments) :
    (L.pos (L.lowNode k) 1 ≤ c ∧ c < L.pos (L.highNode k) 1) ↔
      (L'.pos (L'.lowNode k) 1 ≤ c ∧ c < L'.pos (L'.highNode k) 1) := by
  rw [(lowNode_congr hn k).1, (lowNode_congr hn k).2, hn, hn]

section Transport

variable {ι : Type w} [Fintype ι] {R : Reference ι} {e : ι → TangleEnd κ}
  {strand : Fin S.numSegments → Option ι} {φ : ℝ → ℝ} {lo hi m c : ℝ}

/-- Slabs of a passing vertex in two layouts that follow one family commute with the transports
between them. -/
theorem IsFollowing.wordIsotopic_slabWord_transport (hF : L.IsFollowing R e strand φ lo hi)
    (hF' : L'.IsFollowing R e strand (fun _ => m) lo hi) (hL : L.IsAdmissible)
    (hL' : L'.IsAdmissible) (hs : L.HasSlopes) (hn : ∀ n, L'.pos n 1 = L.pos n 1)
    {a : S.EventNode} {p q : ℝ} {x : TangleEnd κ} {k₀ k₁ : Fin S.numSegments}
    (hS : L.IsSlab a p q) (hq : q < 1) (hp' : p ∈ Icc lo hi) (hq' : q ∈ Icc lo hi)
    (hfp : ∀ b, L.height b ≠ p) (hfq : ∀ b, L.height b ≠ q)
    (hfp' : ∀ b, L'.height b ≠ p) (hfq' : ∀ b, L'.height b ≠ q)
    (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩) :
    WordIsotopic (L.endsAt p) (L'.endsAt q)
      (L.slabWord p q a ++ R.transport e (fun i => L.acrossLevel q (hF.segmentOf hq' hfq i))
        (fun i => L'.acrossLevel q (hF'.segmentOf hq' hfq' i)) (φ q) m)
      (R.transport e (fun i => L.acrossLevel p (hF.segmentOf hp' hfp i))
        (fun i => L'.acrossLevel p (hF'.segmentOf hp' hfp' i)) (φ p) m ++ L'.slabWord p q a) := by
  have hh : ∀ b, L'.height b = L.height b := fun b => by rw [height_eq, height_eq, hn]
  have hS' : L'.IsSlab a p q := ⟨hS.neg_one_le, hS.le_one, by rw [hh]; exact hS.lt_height,
    by rw [hh]; exact hS.height_lt, fun b hb => hS.eq_of_mem b (by rw [← hh]; exact hb)⟩
  have hs' : L'.HasSlopes := fun k => by rw [dir_one_congr hn]; exact hs k
  have k₁' := hF.wordIsotopic_slabWord_pass hL hs hS hq hp' hq' hfp hfq he
  have k₂ := hF'.wordIsotopic_slabWord_pass hL' hs' hS' hq hp' hq' hfp' hfq'
    ((eventAt_congr hn a).trans he)
  have mp := hF.segmentOf_mem hp' hfp
  have mq := hF.segmentOf_mem hq' hfq
  have mp' := hF'.segmentOf_mem hp' hfp'
  have mq' := hF'.segmentOf_mem hq' hfq'
  have main := R.wordIsotopic_follows_transport (Coupon := Coupon) (e := e) mp mq mp' mq'
  rw [← hF.endsAt_eq hL hp' hfp, ← hF'.endsAt_eq hL' hq' hfq'] at main
  have tq := R.isPath_transport (Coupon := Coupon) (e := e) mq mq'
  rw [← hF.endsAt_eq hL hq' hfq, ← hF'.endsAt_eq hL' hq' hfq'] at tq
  have tp := R.isPath_transport (Coupon := Coupon) (e := e) mp mp'
  rw [← hF.endsAt_eq hL hp' hfp, ← hF'.endsAt_eq hL' hp' hfp'] at tp
  exact ((k₁'.appendRight tq).trans main).trans (k₂.symm.appendLeft tp)

omit [Fintype ι] in
/-- Where two layouts that follow one family agree their named levels are the same. -/
theorem IsFollowing.acrossLevel_congr (hF : L.IsFollowing R e strand φ lo hi)
    {ψ : ℝ → ℝ} (hF' : L'.IsFollowing R e strand ψ lo hi) (hn : ∀ n, L'.pos n 1 = L.pos n 1)
    (hc : c ∈ Icc lo hi) (hf : ∀ b, L.height b ≠ c) (hf' : ∀ b, L'.height b ≠ c)
    (same : ∀ k : L.Across c, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b) :
    (fun i => L'.acrossLevel c (hF'.segmentOf hc hf' i)) =
      fun i => L.acrossLevel c (hF.segmentOf hc hf i) := by
  funext i
  rw [hF'.segmentOf_eq hc hf' (k := ⟨_, (across_iff_congr hn _).1 (hF.segmentOf hc hf i).2⟩)
    (hF.strand_segmentOf hc hf i)]
  exact levelPoint_congr (same _) c c

end Transport

namespace FollowsTurns

variable {c : Fin S.numCoupons} {W : ℝ} {hW : L'.IsOpenBy c W} {n : ℕ} {f : Fin n → TangleEnd κ}
  {leg : Fin n → Fin S.numSegments} {I : Set ℝ} {φ : ℝ → ℝ} {m : ℤ}
  (hf : L.FollowsTurns L' hW f leg I φ m)

open Classical in
/-- The word of turning the legs from the angle at a height to whole turns. -/
def word (y : ℝ) : List (Slice κ Coupon) :=
  if h : y ∈ I ∧ (∀ b, L.height b ≠ y) ∧ ∀ b, L'.height b ≠ y then
    (hW.reference f).transport (Sum.elim (L'.crossingEnd (L'.height (.inr c))) f)
      (fun i => L.acrossLevel y
        ((hf.choose_spec.2.2 y y (by simp [h.1])).1.segmentOf (left_mem_Icc.2 le_rfl) h.2.1 i))
      (fun i => L'.acrossLevel y
        ((hf.choose_spec.2.2 y y (by simp [h.1])).2.segmentOf (left_mem_Icc.2 le_rfl) h.2.2 i))
      (φ y) m
  else []

/-- The word of the turns on any interval round the height. -/
theorem word_eq {lo hi y : ℝ} (hI : Icc lo hi ⊆ I) (hy : y ∈ Icc lo hi)
    (h₁ : ∀ b, L.height b ≠ y) (h₂ : ∀ b, L'.height b ≠ y) :
    hf.word y = (hW.reference f).transport (Sum.elim (L'.crossingEnd (L'.height (.inr c))) f)
      (fun i => L.acrossLevel y ((hf.choose_spec.2.2 lo hi hI).1.segmentOf hy h₁ i))
      (fun i => L'.acrossLevel y ((hf.choose_spec.2.2 lo hi hI).2.segmentOf hy h₂ i)) (φ y) m := by
  rw [word, dif_pos ⟨hI hy, h₁, h₂⟩]
  rfl

/-- Two slabs of a passing vertex commute with the turns. -/
theorem wordIsotopic_slabWord (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) (hs : L.HasSlopes)
    (hn : ∀ n, L'.pos n 1 = L.pos n 1) {a : S.EventNode} {p q : ℝ} {x : TangleEnd κ}
    {k₀ k₁ : Fin S.numSegments} (hS : L.IsSlab a p q) (hq : q < 1) (hI : Icc p q ⊆ I)
    (hfp : ∀ b, L.height b ≠ p) (hfq : ∀ b, L.height b ≠ q)
    (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩) :
    WordIsotopic (L.endsAt p) (L'.endsAt q) (L.slabWord p q a ++ hf.word q)
      (hf.word p ++ L'.slabWord p q a) := by
  have hh : ∀ b, L'.height b = L.height b := fun b => by rw [height_eq, height_eq, hn]
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  rw [hf.word_eq hI (left_mem_Icc.2 pq) hfp fun b => by rw [hh]; exact hfp b,
    hf.word_eq hI (right_mem_Icc.2 pq) hfq fun b => by rw [hh]; exact hfq b]
  exact IsFollowing.wordIsotopic_slabWord_transport _ _ hL hL' hs hn hS hq _ _ _ _ _ _ he

/-- Where the layouts agree and the angle is of whole turns, or there are no legs, the word of
the turns is empty. -/
theorem wordIsotopic_word_nil (hL : L.IsAdmissible) (hn : ∀ n, L'.pos n 1 = L.pos n 1) {y : ℝ}
    (hfy : ∀ b, L.height b ≠ y)
    (same : ∀ k : L.Across y, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b)
    (hφ : φ y = m ∨ n = 0) :
    WordIsotopic (L.endsAt y) (L.endsAt y) (hf.word y) [] := by
  by_cases hy : y ∈ I
  swap
  · rw [word, dif_neg fun h => hy h.1]
    exact .refl rfl
  have hh : ∀ b, L'.height b = L.height b := fun b => by rw [height_eq, height_eq, hn]
  have hfy' : ∀ b, L'.height b ≠ y := fun b => by rw [hh]; exact hfy b
  have hI : Icc y y ⊆ I := by simp [hy]
  have hF := (hf.choose_spec.2.2 y y hI).1
  have hF' := (hf.choose_spec.2.2 y y hI).2
  rw [hf.word_eq hI (left_mem_Icc.2 le_rfl) hfy hfy', hF.endsAt_eq hL (left_mem_Icc.2 le_rfl) hfy,
    hF.acrossLevel_congr hF' hn (left_mem_Icc.2 le_rfl) hfy hfy' same]
  set R := hW.reference f
  have mx := hF.segmentOf_mem (left_mem_Icc.2 le_rfl) hfy
  rcases hφ with e | rfl
  · rw [e]
    rw [e] at mx
    exact R.wordIsotopic_transport_self mx
  · have const : ∀ θ, R.level θ = R.level (φ y) := fun θ => funext fun i => by
      rcases i with k | j
      exacts [rfl, j.elim0]
    have sx := isPath_lineMap (Coupon := Coupon)
      (e := Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) (R.convex_near _)
      (R.isLevel_near _) mx (R.level_mem _)
    have along := R.wordIsotopic_along_of_const (Coupon := Coupon)
      (e := Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) (t := (m : ℝ)) const
    have back := wordIsotopic_lineMap_back (Coupon := Coupon)
      (e := Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) (R.convex_near _)
      (R.isLevel_near _) mx (R.level_mem _)
    have my := hF'.segmentOf_mem (left_mem_Icc.2 le_rfl) hfy'
    rw [hF.acrossLevel_congr hF' hn (left_mem_Icc.2 le_rfl) hfy hfy' same] at my
    have sy := isPath_lineMap (Coupon := Coupon)
      (e := Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) (R.convex_near _)
      (R.isLevel_near _) (R.level_mem _) my
    have k := (along.appendRight sy).appendLeft sx
    simp only [Reference.transport, List.nil_append] at k ⊢
    erw [const (m : ℝ)] at k ⊢
    exact k.trans back

end FollowsTurns

/-- A segment whose vertices stay keeps its nodes and framings. -/
theorem same_of_vertex_eq (hb : L'.bottom = L.bottom) (ht : L'.top = L.top)
    (hc : L'.coupon = L.coupon) {k : Fin S.numSegments}
    (hv : ∀ v b, S.node k b = .inl v → L'.vertex v = L.vertex v) (b : Bool) :
    L'.pos (S.node k b) = L.pos (S.node k b) ∧ L'.frame k b = L.frame k b := by
  refine ⟨?_, ?_⟩
  · rcases hn : S.node k b with v | c | i | j <;> simp only [pos, hb, ht, hc]
    rw [hv v b hn]
  · have stop : L'.stopFrame = L.stopFrame := by
      funext a
      rcases a with p | i | j <;> simp only [stopFrame, hb, ht]
    cases b
    · rcases ht' : S.tail k with v | a <;> simp only [frame, ht', Sum.elim_inl, Sum.elim_inr, stop]
      rw [hv v false (by simp [Shape.node, ht'])]
    · rcases hh' : S.head k with v | a <;> simp only [frame, hh', Sum.elim_inl, Sum.elim_inr, stop]
      rw [hv v true (by simp [Shape.node, hh'])]

namespace IsTurned

variable {turns : Fin S.numCoupons → ℤ} {g : ℝ} {radius width : Fin S.numCoupons → ℝ}
  {angle : Fin S.numCoupons → ℝ → ℝ} (h : L.IsTurned L' turns g radius width angle)
include h

/-- The two layouts have one height function. -/
theorem height_eq' : L'.height = L.height :=
  funext fun a => by rw [height_eq, height_eq, h.pos_one]

theorem pos_one' : ∀ n, L'.pos n 1 = L.pos n 1 := fun n => (h.pos_one n).symm

/-- The bands round different coupons are apart. -/
theorem eq_of_mem_band {c c' : Fin S.numCoupons} {y : ℝ}
    (hc : |y - L'.height (.inr c)| < radius c) (hc' : |y - L'.height (.inr c')| < radius c') :
    c = c' := by
  by_contra hne
  have := abs_sub_le (L'.height (.inr c)) y (L'.height (.inr c'))
  rw [abs_sub_comm _ y] at this
  linarith [h.apart c c' hne]

/-- A slab holds no two intervals in which there are vertices or coupons. -/
theorem not_two {a : S.EventNode} {p q x : ℝ} (hS : L'.IsSlab a p q) (hp : p ≤ x)
    (hq : x + 2 * g ≤ q) (h₁ : ∃ b, L'.height b ∈ Ioo x (x + g))
    (h₂ : ∃ b, L'.height b ∈ Ioo (x + g) (x + g + g)) : False := by
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂⟩ := h₂
  have e₁ := hS.eq_of_mem b₁ ⟨by linarith [hb₁.1], by linarith [hb₁.2, h.gap_pos]⟩
  have e₂ := hS.eq_of_mem b₂ ⟨by linarith [hb₂.1, h.gap_pos], by linarith [hb₂.2]⟩
  rw [e₁] at hb₁
  rw [e₂] at hb₂
  linarith [hb₁.2, hb₂.1]

theorem not_two_below {c : Fin S.numCoupons} (hne : (S.label c).bottom ≠ []) {a : S.EventNode}
    {p q x : ℝ} (hS : L'.IsSlab a p q) (hp : p ≤ x) (hq : x + 2 * g ≤ q)
    (hx : L'.height (.inr c) - radius c ≤ x) (hx' : x + 2 * g ≤ L'.height (.inr c)) : False :=
  h.not_two hS hp hq (h.dense_below c hne x ⟨hx, by linarith [h.gap_pos]⟩)
    (h.dense_below c hne (x + g) ⟨by linarith [h.gap_pos], by linarith⟩)

theorem not_two_above {c : Fin S.numCoupons} (hne : (S.label c).top ≠ []) {a : S.EventNode}
    {p q x : ℝ} (hS : L'.IsSlab a p q) (hp : p ≤ x) (hq : x + 2 * g ≤ q)
    (hx : L'.height (.inr c) ≤ x) (hx' : x + 2 * g ≤ L'.height (.inr c) + radius c) : False :=
  h.not_two hS hp hq (h.dense_above c hne x ⟨hx, by linarith [h.gap_pos]⟩)
    (h.dense_above c hne (x + g) ⟨by linarith [h.gap_pos], by linarith⟩)

open Classical in
/-- The words of the turns still to be made from a height on. -/
def word (y : ℝ) : List (Slice κ Coupon) :=
  if hb : ∃ c, y ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c)) then
    (h.follows_below hb.choose).word y
  else if ha : ∃ c, y ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) then
    (h.follows_above ha.choose).word y
  else []

theorem word_below {c : Fin S.numCoupons} {y : ℝ}
    (hy : y ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c))) :
    h.word y = (h.follows_below c).word y := by
  have hex : ∃ c, y ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c)) := ⟨c, hy⟩
  rw [word, dif_pos hex]
  have key : ∀ d, d = c → (h.follows_below d).word y = (h.follows_below c).word y := by
    rintro d rfl; rfl
  exact key _ (h.eq_of_mem_band (y := y)
    (abs_sub_lt_iff.2 ⟨by linarith [hex.choose_spec.2, h.gap_lt hex.choose, h.gap_pos],
      by linarith [hex.choose_spec.1]⟩)
    (abs_sub_lt_iff.2 ⟨by linarith [hy.2, h.gap_lt c, h.gap_pos], by linarith [hy.1]⟩))

theorem word_above {c : Fin S.numCoupons} {y : ℝ}
    (hy : y ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c)) :
    h.word y = (h.follows_above c).word y := by
  have near : ∀ {d}, y ∈ Ioo (L'.height (.inr d)) (L'.height (.inr d) + radius d) →
      |y - L'.height (.inr d)| < radius d := fun {d} hd =>
    abs_sub_lt_iff.2 ⟨by linarith [hd.2], by linarith [hd.1, h.gap_lt d, h.gap_pos]⟩
  have hno : ¬∃ d, y ∈ Ioo (L'.height (.inr d) - radius d) (L'.height (.inr d)) := by
    rintro ⟨d, hd⟩
    obtain rfl := h.eq_of_mem_band (near hy)
      (abs_sub_lt_iff.2 ⟨by linarith [hd.2, h.gap_lt d, h.gap_pos], by linarith [hd.1]⟩)
    linarith [hy.1, hd.2]
  have hex : ∃ c, y ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) := ⟨c, hy⟩
  rw [word, dif_neg hno, dif_pos hex]
  have key : ∀ d, d = c → (h.follows_above d).word y = (h.follows_above c).word y := by
    rintro d rfl; rfl
  exact key _ (h.eq_of_mem_band (near hex.choose_spec) (near hy))

theorem word_outside {y : ℝ} (hy : ∀ c, y ∉ Ioo (L'.height (.inr c) - radius c)
    (L'.height (.inr c)) ∧ y ∉ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c)) :
    h.word y = [] := by
  rw [word, dif_neg fun ⟨c, hc⟩ => (hy c).1 hc, dif_neg fun ⟨c, hc⟩ => (hy c).2 hc]

/-- A slab beyond the halves of the bands meets only segments on which the layouts agree. -/
theorem same_of_slab {a : S.EventNode} {p q : ℝ} (hS : L'.IsSlab a p q)
    (hout : ∀ c, ¬(L'.height (.inr c) - radius c < p ∧ q < L'.height (.inr c)) ∧
      ¬(L'.height (.inr c) < p ∧ q < L'.height (.inr c) + radius c))
    {k : Fin S.numSegments} (hl : L'.pos (L'.lowNode k) 1 ≤ q)
    (hu : p ≤ L'.pos (L'.highNode k) 1) (b : Bool) :
    L'.pos (S.node k b) = L.pos (S.node k b) ∧ L'.frame k b = L.frame k b := by
  refine same_of_vertex_eq h.bottom_eq.symm h.top_eq.symm h.coupon_eq.symm (fun v b' hv => ?_) b
  by_contra hne
  obtain ⟨c, hd, hact⟩ := h.vertex_eq v (Ne.symm hne)
  have hg := h.gap_pos
  have span : ∀ b'', |L'.height (.inl v) - L'.pos (S.node k b'') 1| < g := fun b'' => by
    have := h.short k
    rw [dir_apply_one] at this
    rw [L'.height_eq, show Shape.eventNode (Sum.inl v) = S.node k b' from hv.symm]
    cases b' <;> cases b'' <;> simp_all [abs_sub_comm]
  obtain ⟨z, hz, hzv⟩ : ∃ z ∈ Icc p q, |z - L'.height (.inl v)| < g := by
    obtain ⟨s₀, s₀'⟩ := abs_lt.1 (show |L'.height (.inl v) - L'.pos (L'.lowNode k) 1| < g
      from span _)
    obtain ⟨s₁, s₁'⟩ := abs_lt.1 (show |L'.height (.inl v) - L'.pos (L'.highNode k) 1| < g
      from span _)
    refine ⟨max p (min q (L'.height (.inl v))), ⟨le_max_left _ _,
      max_le (hS.lt_height.le.trans hS.height_lt.le) (min_le_left _ _)⟩, ?_⟩
    rcases le_total q (L'.height (.inl v)) with hq | hq
    · rw [min_eq_left hq, max_eq_right (hS.lt_height.le.trans hS.height_lt.le), abs_lt]
      constructor <;> linarith
    · rw [min_eq_right hq]
      rcases le_total p (L'.height (.inl v)) with hp | hp
      · rw [max_eq_right hp, sub_self, abs_zero]; exact hg
      · rw [max_eq_left hp, abs_lt]; constructor <;> linarith
  rw [abs_lt] at hzv
  split_ifs at hact with hside
  · rw [abs_of_neg (sub_neg.2 hside)] at hd
    by_cases hq : L'.height (.inr c) ≤ q
    · exact h.not_two_below hact hS hz.1 (by linarith [hd.1]) (by linarith [hd.2])
        (by linarith [hd.1])
    · have hp : p ≤ L'.height (.inr c) - radius c :=
        not_lt.1 fun hp => (hout c).1 ⟨hp, not_le.1 hq⟩
      exact h.not_two_below hact hS hp (by linarith [hd.2, hz.2]) le_rfl
        (by linarith [h.gap_lt c])
  · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hside))] at hd
    by_cases hp : p ≤ L'.height (.inr c)
    · exact h.not_two_above hact hS hp (by linarith [hd.1, hz.2]) le_rfl
        (by linarith [h.gap_lt c])
    · have hq : L'.height (.inr c) + radius c ≤ q :=
        not_lt.1 fun hq => (hout c).2 ⟨not_le.1 hp, hq⟩
      exact h.not_two_above hact hS hz.1 (by linarith [hd.2]) (by linarith [hd.1])
        (by linarith [hd.2])

/-- No turns are left at the start of such a slab, unless it is that of a coupon with legs below. -/
theorem wordIsotopic_word_start (hL : L.IsAdmissible) {a : S.EventNode} {p q : ℝ}
    (hS : L'.IsSlab a p q) (hfp : ∀ b, L.height b ≠ p)
    (hout : ∀ c, ¬(L'.height (.inr c) - radius c < p ∧ q < L'.height (.inr c)) ∧
      ¬(L'.height (.inr c) < p ∧ q < L'.height (.inr c) + radius c))
    (ha : ∀ c, a = .inr c → (S.label c).bottom = []) :
    WordIsotopic (L.endsAt p) (L.endsAt p) (h.word p) [] := by
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have same : ∀ k : L.Across p, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    have hk := (across_iff_congr h.pos_one' k.1).1 k.2
    h.same_of_slab hS hout (hk.1.trans pq) hk.2.le
  by_cases hb : ∃ c, p ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c))
  · obtain ⟨c, hc⟩ := hb
    rw [h.word_below hc]
    have hq : L'.height (.inr c) ≤ q := not_lt.1 fun hq => (hout c).1 ⟨hc.1, hq⟩
    have hac := (hS.eq_of_mem (.inr c) ⟨hc.2.le, hq⟩).symm
    exact (h.follows_below c).wordIsotopic_word_nil hL h.pos_one' hfp same
      (.inr (by rw [ha c hac]; rfl))
  by_cases hb' : ∃ c, p ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c)
  · obtain ⟨c, hc⟩ := hb'
    rw [h.word_above hc]
    have hq : L'.height (.inr c) + radius c ≤ q := not_lt.1 fun hq => (hout c).2 ⟨hc.1, hq⟩
    refine (h.follows_above c).wordIsotopic_word_nil hL h.pos_one' hfp same ?_
    by_cases hact : (S.label c).top = []
    · exact .inr (by rw [hact]; rfl)
    · refine .inl (h.angle_turns c p ?_)
      rw [abs_of_pos (sub_pos.2 hc.1)]
      by_contra hlt
      exact h.not_two_above hact hS le_rfl (by linarith [h.gap_pos]) hc.1.le
        (by linarith [h.gap_pos])
  rw [h.word_outside fun c => ⟨fun hc => hb ⟨c, hc⟩, fun hc => hb' ⟨c, hc⟩⟩]
  exact .refl rfl

/-- No turns are left at the end of such a slab, unless it is that of a coupon with legs above. -/
theorem wordIsotopic_word_end (hL : L.IsAdmissible) {a : S.EventNode} {p q : ℝ}
    (hS : L'.IsSlab a p q) (hfq : ∀ b, L.height b ≠ q)
    (hout : ∀ c, ¬(L'.height (.inr c) - radius c < p ∧ q < L'.height (.inr c)) ∧
      ¬(L'.height (.inr c) < p ∧ q < L'.height (.inr c) + radius c))
    (ha : ∀ c, a = .inr c → (S.label c).top = []) :
    WordIsotopic (L.endsAt q) (L.endsAt q) (h.word q) [] := by
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have same : ∀ k : L.Across q, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    have hk := (across_iff_congr h.pos_one' k.1).1 k.2
    h.same_of_slab hS hout hk.1 (pq.trans hk.2.le)
  by_cases hb : ∃ c, q ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c)
  · obtain ⟨c, hc⟩ := hb
    rw [h.word_above hc]
    have hp : p ≤ L'.height (.inr c) := not_lt.1 fun hp => (hout c).2 ⟨hp, hc.2⟩
    have hac := (hS.eq_of_mem (.inr c) ⟨hp, hc.1.le⟩).symm
    exact (h.follows_above c).wordIsotopic_word_nil hL h.pos_one' hfq same
      (.inr (by rw [ha c hac]; rfl))
  by_cases hb' : ∃ c, q ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c))
  · obtain ⟨c, hc⟩ := hb'
    rw [h.word_below hc]
    have hp : p ≤ L'.height (.inr c) - radius c := not_lt.1 fun hp => (hout c).1 ⟨hp, hc.2⟩
    refine (h.follows_below c).wordIsotopic_word_nil hL h.pos_one' hfq same ?_
    by_cases hact : (S.label c).bottom = []
    · exact .inr (by rw [hact]; rfl)
    · refine .inl (h.angle_turns c q ?_)
      rw [abs_of_neg (sub_neg.2 hc.2)]
      by_contra hlt
      exact h.not_two_below hact hS hp (by linarith [h.gap_pos]) le_rfl
        (by linarith [h.gap_pos, h.gap_lt c])
  rw [h.word_outside fun c => ⟨fun hc => hb' ⟨c, hc⟩, fun hc => hb ⟨c, hc⟩⟩]
  exact .refl rfl

/-- At the slab of a coupon the path to it turns the word left at its start into whole turns
round the cluster. -/
theorem exists_turned_below (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) {c : Fin S.numCoupons}
    {p q : ℝ} (hS : L'.IsSlab (.inr c) p q) (hfp : ∀ b, L.height b ≠ p)
    (hout : ∀ d, ¬(L'.height (.inr d) - radius d < p ∧ q < L'.height (.inr d)) ∧
      ¬(L'.height (.inr d) < p ∧ q < L'.height (.inr d) + radius d)) :
    let b := Cluster.belowEnd (L'.crossingEnd (L'.height (.inr c))) (L'.eventAt (.inr c)).event
    let B := L'.belowPath (.inr c) (L'.eventAt (.inr c)) (L'.slabCut (.inr c) p q)
    ∃ R : Reference
        (L'.Crossing (L'.height (.inr c)) ⊕ Fin (L'.eventAt (.inr c)).event.src.length),
      (∀ θ, R.level θ = ((L'.slabCluster (.inr c) p q).turn θ).belowLevel) ∧
      WordIsotopic (levelEnds b (B p)) (levelEnds b (R.level (turns c)))
        (h.word p ++ levelWord b B p (L'.height (.inr c)))
        (levelWord b B p (L'.height (.inr c)) ++ R.along b 0 (turns c)) := by
  intro b B
  set δ := L'.slabCut (.inr c) p q with hδdef
  have hcut : L'.IsCutSize (.inr c) (L'.eventAt (.inr c)) p q δ :=
    (hL'.isSlabSize_epsilon hS).2 δ ⟨(hL'.isSlabSize_epsilon hS).1, le_rfl⟩
  have hg := h.gap_pos
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have hW := h.isOpenBy c
  have near_p : (S.label c).bottom ≠ [] → L'.height (.inr c) - 2 * g ≤ p := fun hne => by
    by_contra hlt
    exact h.not_two_below hne hS (x := L'.height (.inr c) - 2 * g) (not_le.1 hlt).le
      (by linarith [hS.height_lt]) (by linarith [h.gap_lt c]) (by linarith)
  have hcont : Continuous B := continuous_belowPath fun j =>
    (L'.exists_end_below _ j).elim fun k hk => hS.isSloped hL' _ k hk
  have memB : (S.label c).bottom ≠ [] → ∀ s ∈ Icc p (L'.height (.inr c)),
      B s ∈ (hW.reference (S.label c).bottom.get).near 0 := fun hne s hs => by
    have := near_p hne
    have ht : min s (L'.height (.inr c) - δ) ∈ Icc p (L'.height (.inr c)) :=
      ⟨le_min hs.1 (by linarith [hcut.lt_below]), (min_le_left _ _).trans hs.2⟩
    exact h.mem_below c s _ (by linarith [ht.1]) (min_le_left _ _) hs.2
      ((min_le_right _ _).trans_lt (by linarith [hcut.pos]))
      (fun j => hS.reaches_below hL' j ht) fun k =>
      hS.reaches_crossing k ⟨hs.1, hs.2.trans hS.height_lt.le⟩
  have hend : B (L'.height (.inr c)) = (L'.slabCluster (.inr c) p q).belowLevel :=
    (clusterAt_belowLevel hcut.pos.le).symm
  have hb : (L'.slabCluster (.inr c) p q).belowLevel ∈
      turnedSet (L'.crossingEnd (L'.height (.inr c))) (S.label c).bottom.get
        (L'.levelAt (L'.height (.inr c))) (planeCoords (L'.coupon c)) (width c) 0 := by
    by_cases hne : (S.label c).bottom = []
    · have : IsEmpty (Fin (S.label c).bottom.length) := by rw [hne]; exact Fin.isEmpty
      have e : (L'.slabCluster (.inr c) p q).belowLevel = Sum.elim (L'.levelAt (L'.height (.inr c)))
          (fun j => (planeCoords (L'.coupon c) +
              (spreadLegs (S.label c).bottom.get (width c) j).1,
            (spreadLegs (S.label c).bottom.get (width c) j).2)) := by
        funext i
        rcases i with k | j
        exacts [rfl, (IsEmpty.false (show Fin (S.label c).bottom.length from j)).elim]
      rw [e]
      exact spreadLegs_mem_turnedSet hW.pos hW.isLeft hW.lt_abs
    · rw [← hend]
      exact memB hne _ (right_mem_Icc.2 hS.lt_height.le)
  let R : Reference
      (L'.Crossing (L'.height (.inr c)) ⊕ Fin (L'.eventAt (.inr c)).event.src.length) :=
    turnReference (L'.crossingEnd (L'.height (.inr c))) (S.label c).bottom.get
      (L'.levelAt (L'.height (.inr c))) (planeCoords (L'.coupon c)) (width c) hW.pos.le
      (L'.slabCluster (.inr c) p q).below hW.injective hb
  have hR : ∀ θ, R.level θ = ((L'.slabCluster (.inr c) p q).turn θ).belowLevel := fun θ =>
    funext fun i => by rcases i with k | j <;> rfl
  refine ⟨R, hR, ?_⟩
  have e₀ : R.level 0 = B (L'.height (.inr c)) := by rw [hR, hend, Cluster.turn_zero]
  have em : R.level (turns c) = R.level 0 := by
    rw [hR, hR, Cluster.turn_zero]
    exact congrArg _ (by
      simpa using (L'.slabCluster (.inr c) p q).periodic_turn.int_mul_eq (turns c))
  have same : ∀ k : L.Across p, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    have hk := (across_iff_congr h.pos_one' k.1).1 k.2
    h.same_of_slab hS hout (hk.1.trans pq) hk.2.le
  have hfp' : ∀ b, L'.height b ≠ p := by rw [h.height_eq']; exact hfp
  have hends : L.endsAt p = L'.endsAt p := by
    rw [endsAt, endsAt, ← levelEnds_comp (L'.acrossEnd p)
      (Equiv.subtypeEquivRight fun k => across_iff_congr h.pos_one' k)
      (hL'.isLevel_acrossLevel hfp')]
    congr 1
    · funext k; simp [acrossEnd, segmentEnd, dir_one_congr h.pos_one']
    · funext k; exact (levelPoint_congr (same k) p p).symm
  have hstart : L'.endsAt p = levelEnds b (B p) := by
    rw [endsAt, ← levelEnds_comp _ (belowEquiv hL' hS) (hL'.isLevel_acrossLevel hfp'),
      funext (acrossEnd_belowEquiv hL' hS), ← funext (belowPath_start hL' hS hcut.lt_below)]
  have pB := isPath_levelWord (Coupon := Coupon) (e := b) hS.lt_height.le hcont.continuousOn
    hcut.isLevel_below
  simp only [← e₀] at pB
  by_cases hne : (S.label c).bottom = []
  · have const : ∀ θ, R.level θ = R.level 0 := fun θ => by
      have : IsEmpty (Fin (S.label c).bottom.length) := by rw [hne]; exact Fin.isEmpty
      funext i
      rcases i with k | j
      exacts [rfl, (IsEmpty.false (show Fin (S.label c).bottom.length from j)).elim]
    have w := h.wordIsotopic_word_start hL hS hfp hout fun d hd => by
      obtain rfl := Sum.inr_injective hd; exact hne
    rw [hends, hstart] at w
    have k₁ := w.appendRight pB
    have k₂ := (R.wordIsotopic_along_of_const (Coupon := Coupon) (e := b) (t := (turns c : ℝ))
      const).appendLeft pB
    rw [List.nil_append] at k₁
    rw [List.append_nil] at k₂
    rw [em] at k₂ ⊢
    exact k₁.trans k₂.symm
  · have hp := near_p hne
    have hband : p ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c)) :=
      ⟨by linarith [h.gap_lt c], hS.lt_height⟩
    have hI : Icc p p ⊆ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c)) := by
      simp [hband.1, hband.2]
    obtain ⟨hF, hF'⟩ := (h.follows_below c).choose_spec.2.2 p p hI
    have mp : (p : ℝ) ∈ Icc p p := left_mem_Icc.2 le_rfl
    have lev : (fun i => L'.acrossLevel p (hF'.segmentOf mp hfp' i)) = B p := by
      funext i
      have hi : (h.follows_below c).choose (belowEquiv hL' hS i).1 = some i := by
        refine (congrArg _ (coe_belowEquiv hL' hS i)).trans ?_
        rcases i with k | j
        exacts [(h.follows_below c).choose_spec.1 k, (h.follows_below c).choose_spec.2.1 j]
      rw [hF'.segmentOf_eq mp hfp' (k := belowEquiv hL' hS i) hi]
      exact (belowPath_start hL' hS hcut.lt_below i).symm
    have cong := hF.acrossLevel_congr hF' h.pos_one' mp hfp hfp' same
    have hz : angle c p = 0 := h.angle_zero c p (abs_le.2 ⟨by linarith, by linarith [hS.lt_height]⟩)
    rw [h.word_below hband, (h.follows_below c).word_eq hI mp hfp hfp', ← cong, lev, hz]
    have hy : B p ∈ R.near 0 := memB hne p (left_mem_Icc.2 hS.lt_height.le)
    have hym : B p ∈ R.near (turns c) := by
      have e : R.near (turns c) = R.near 0 :=
        (congrArg R.near (mul_one _).symm).trans (periodic_turnedSet.int_mul_eq (turns c))
      rw [e]
      exact hy
    have chg := (hW.reference (S.label c).bottom.get).wordIsotopic_transport_change
      (Coupon := Coupon) (e := b) (R' := R) rfl (s := 0) (t := (turns c : ℝ)) hy hym
    have str := R.wordIsotopic_path_to_level (Coupon := Coupon) (e := b) (s := 0)
      hS.lt_height.le hcont.continuousOn (memB hne) e₀.symm
    rw [← e₀] at str
    have push := R.wordIsotopic_transport_push (Coupon := Coupon) (e := b) em hy hym
    rw [em] at push ⊢
    have k₁ := chg.appendRight pB
    have k₂ := str.appendLeft (R.isPath_transport (Coupon := Coupon) (e := b) hy hym)
    have al := R.isPath_along (Coupon := Coupon) (e := b) 0 (turns c : ℝ)
    rw [em] at al
    exact ((k₁.trans k₂).trans push).trans (str.symm.appendRight al)

/-- At the slab of a coupon the path from it turns whole turns round the cluster into the word
left at its end. -/
theorem exists_turned_above (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) {c : Fin S.numCoupons}
    {p q : ℝ} (hS : L'.IsSlab (.inr c) p q) (hq1 : q < 1) (hfq : ∀ b, L.height b ≠ q)
    (hout : ∀ d, ¬(L'.height (.inr d) - radius d < p ∧ q < L'.height (.inr d)) ∧
      ¬(L'.height (.inr d) < p ∧ q < L'.height (.inr d) + radius d)) :
    let b := Cluster.aboveEnd (L'.crossingEnd (L'.height (.inr c))) (L'.eventAt (.inr c)).event
    let A := L'.abovePath (.inr c) (L'.eventAt (.inr c)) (L'.slabCut (.inr c) p q)
    ∃ R : Reference
        (L'.Crossing (L'.height (.inr c)) ⊕ Fin (L'.eventAt (.inr c)).event.tgt.length),
      (∀ θ, R.level θ = ((L'.slabCluster (.inr c) p q).turn θ).aboveLevel) ∧
      WordIsotopic (levelEnds b (R.level 0)) (levelEnds b (A q))
        (levelWord b A (L'.height (.inr c)) q ++ h.word q)
        (R.along b 0 (turns c) ++ levelWord b A (L'.height (.inr c)) q) := by
  intro b A
  set δ := L'.slabCut (.inr c) p q with hδdef
  have hcut : L'.IsCutSize (.inr c) (L'.eventAt (.inr c)) p q δ :=
    (hL'.isSlabSize_epsilon hS).2 δ ⟨(hL'.isSlabSize_epsilon hS).1, le_rfl⟩
  have hg := h.gap_pos
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have hW := h.isOpenBy c
  have near_q : (S.label c).top ≠ [] → q ≤ L'.height (.inr c) + 2 * g := fun hne => by
    by_contra hlt
    exact h.not_two_above hne hS (x := L'.height (.inr c)) hS.lt_height.le (not_le.1 hlt).le
      le_rfl (by linarith [h.gap_lt c])
  have hcont : Continuous A := continuous_abovePath fun j =>
    (L'.exists_end_above _ j).elim fun k hk => hS.isSloped hL' _ k hk
  have memA : (S.label c).top ≠ [] → ∀ s ∈ Icc (L'.height (.inr c)) q,
      A s ∈ (hW.reference (S.label c).top.get).near 0 := fun hne s hs => by
    have := near_q hne
    have ht : max s (L'.height (.inr c) + δ) ∈ Icc (L'.height (.inr c)) q :=
      ⟨hs.1.trans (le_max_left _ _), max_le hs.2 (by linarith [hcut.lt_above])⟩
    exact h.mem_above c s _ hs.1 (le_max_left _ _) (by linarith [ht.2])
      ((lt_add_of_pos_right _ hcut.pos).trans_le (le_max_right _ _))
      (fun j => hS.reaches_above hL' j ht) fun k =>
      hS.reaches_crossing k ⟨hS.lt_height.le.trans hs.1, hs.2⟩
  have hend : A (L'.height (.inr c)) = (L'.slabCluster (.inr c) p q).aboveLevel :=
    (clusterAt_aboveLevel hcut.pos.le).symm
  have hb : (L'.slabCluster (.inr c) p q).aboveLevel ∈
      turnedSet (L'.crossingEnd (L'.height (.inr c))) (S.label c).top.get
        (L'.levelAt (L'.height (.inr c))) (planeCoords (L'.coupon c)) (width c) 0 := by
    by_cases hne : (S.label c).top = []
    · have : IsEmpty (Fin (S.label c).top.length) := by rw [hne]; exact Fin.isEmpty
      have e : (L'.slabCluster (.inr c) p q).aboveLevel = Sum.elim (L'.levelAt (L'.height (.inr c)))
          (fun j => (planeCoords (L'.coupon c) + (spreadLegs (S.label c).top.get (width c) j).1,
            (spreadLegs (S.label c).top.get (width c) j).2)) := by
        funext i
        rcases i with k | j
        exacts [rfl, (IsEmpty.false (show Fin (S.label c).top.length from j)).elim]
      rw [e]
      exact spreadLegs_mem_turnedSet hW.pos hW.isLeft hW.lt_abs
    · rw [← hend]
      exact memA hne _ (left_mem_Icc.2 hS.height_lt.le)
  let R : Reference
      (L'.Crossing (L'.height (.inr c)) ⊕ Fin (L'.eventAt (.inr c)).event.tgt.length) :=
    turnReference (L'.crossingEnd (L'.height (.inr c))) (S.label c).top.get
      (L'.levelAt (L'.height (.inr c))) (planeCoords (L'.coupon c)) (width c) hW.pos.le
      (L'.slabCluster (.inr c) p q).above hW.injective hb
  have hR : ∀ θ, R.level θ = ((L'.slabCluster (.inr c) p q).turn θ).aboveLevel := fun θ =>
    funext fun i => by rcases i with k | j <;> rfl
  refine ⟨R, hR, ?_⟩
  have e₀ : R.level 0 = A (L'.height (.inr c)) := by rw [hR, hend, Cluster.turn_zero]
  have em : R.level (turns c) = R.level 0 := by
    rw [hR, hR, Cluster.turn_zero]
    exact congrArg _ (by
      simpa using (L'.slabCluster (.inr c) p q).periodic_turn.int_mul_eq (turns c))
  have same : ∀ k : L.Across q, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    have hk := (across_iff_congr h.pos_one' k.1).1 k.2
    h.same_of_slab hS hout hk.1 (pq.trans hk.2.le)
  have hfq' : ∀ b, L'.height b ≠ q := by rw [h.height_eq']; exact hfq
  have hends : L.endsAt q = L'.endsAt q := by
    rw [endsAt, endsAt, ← levelEnds_comp (L'.acrossEnd q)
      (Equiv.subtypeEquivRight fun k => across_iff_congr h.pos_one' k)
      (hL'.isLevel_acrossLevel hfq')]
    congr 1
    · funext k; simp [acrossEnd, segmentEnd, dir_one_congr h.pos_one']
    · funext k; exact (levelPoint_congr (same k) q q).symm
  have hfinish : L'.endsAt q = levelEnds b (A q) := by
    rw [endsAt, ← levelEnds_comp _ (aboveEquiv hL' hS hq1) (hL'.isLevel_acrossLevel hfq'),
      funext (acrossEnd_aboveEquiv hL' hS hq1), ← funext (abovePath_end hL' hS hq1 hcut.lt_above)]
  have pA := isPath_levelWord (Coupon := Coupon) (e := b) hS.height_lt.le hcont.continuousOn
    hcut.isLevel_above
  simp only [← e₀] at pA
  by_cases hne : (S.label c).top = []
  · have const : ∀ θ, R.level θ = R.level 0 := fun θ => by
      have : IsEmpty (Fin (S.label c).top.length) := by rw [hne]; exact Fin.isEmpty
      funext i
      rcases i with k | j
      exacts [rfl, (IsEmpty.false (show Fin (S.label c).top.length from j)).elim]
    have w := h.wordIsotopic_word_end hL hS hfq hout fun d hd => by
      obtain rfl := Sum.inr_injective hd; exact hne
    rw [hends, hfinish] at w
    have k₁ := w.appendLeft pA
    have al := R.wordIsotopic_along_of_const (Coupon := Coupon) (e := b) (t := (turns c : ℝ)) const
    rw [em] at al
    have k₂ := al.appendRight pA
    rw [List.nil_append] at k₂
    rw [List.append_nil] at k₁
    exact k₁.trans k₂.symm
  · have hq := near_q hne
    have hband : q ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) :=
      ⟨hS.height_lt, by linarith [h.gap_lt c]⟩
    have hI : Icc q q ⊆ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) := by
      simp [hband.1, hband.2]
    obtain ⟨hF, hF'⟩ := (h.follows_above c).choose_spec.2.2 q q hI
    have mq : (q : ℝ) ∈ Icc q q := left_mem_Icc.2 le_rfl
    have lev : (fun i => L'.acrossLevel q (hF'.segmentOf mq hfq' i)) = A q := by
      funext i
      have hi : (h.follows_above c).choose (aboveEquiv hL' hS hq1 i).1 = some i := by
        refine (congrArg _ (coe_aboveEquiv hL' hS hq1 i)).trans ?_
        rcases i with k | j
        exacts [(h.follows_above c).choose_spec.1 k, (h.follows_above c).choose_spec.2.1 j]
      rw [hF'.segmentOf_eq mq hfq' (k := aboveEquiv hL' hS hq1 i) hi]
      exact (abovePath_end hL' hS hq1 hcut.lt_above i).symm
    have cong := hF.acrossLevel_congr hF' h.pos_one' mq hfq hfq' same
    have hz : angle c q = 0 :=
      h.angle_zero c q (abs_le.2 ⟨by linarith [hS.height_lt], by linarith⟩)
    rw [h.word_above hband, (h.follows_above c).word_eq hI mq hfq hfq', ← cong, lev, hz]
    have hy : A q ∈ R.near 0 := memA hne q (right_mem_Icc.2 hS.height_lt.le)
    have hym : A q ∈ R.near (turns c) := by
      have e : R.near (turns c) = R.near 0 :=
        (congrArg R.near (mul_one _).symm).trans (periodic_turnedSet.int_mul_eq (turns c))
      rw [e]
      exact hy
    have chg := (hW.reference (S.label c).top.get).wordIsotopic_transport_change
      (Coupon := Coupon) (e := b) (R' := R) rfl (s := 0) (t := (turns c : ℝ)) hy hym
    have str := R.wordIsotopic_path_from_level (Coupon := Coupon) (e := b) (s := 0)
      hS.height_lt.le hcont.continuousOn (memA hne) e₀.symm
    rw [← e₀] at str
    have pull := R.wordIsotopic_transport_pull (Coupon := Coupon) (e := b) em hy hym
    have k₁ := chg.appendLeft pA
    have k₂ := str.appendRight (R.isPath_transport (Coupon := Coupon) (e := b) hy hym)
    have al := R.isPath_along (Coupon := Coupon) (e := b) 0 (turns c : ℝ)
    rw [em] at al
    exact ((k₁.trans k₂).trans pull).trans (str.symm.appendLeft al)

/-- Words of turns commute with all slabs. -/
theorem wordIsotopic_slabWord (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) (hs : L.HasSlopes)
    (a : S.EventNode) (p q : ℝ) (hS : L.IsSlab a p q) (hq : q < 1) (hfp : ∀ b, L.height b ≠ p)
    (hfq : ∀ b, L.height b ≠ q) :
    WordIsotopic (L.endsAt p) (L'.endsAt q) (L.slabWord p q a ++ h.word q)
      (h.word p ++ L'.slabWord p q a) := by
  have hh := h.height_eq'
  have hS' : L'.IsSlab a p q := ⟨hS.neg_one_le, hS.le_one, by rw [hh]; exact hS.lt_height,
    by rw [hh]; exact hS.height_lt, fun b hb => hS.eq_of_mem b (by rw [← hh]; exact hb)⟩
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have pass : ∀ d I, Icc p q ⊆ I → I ⊆ Ioo (L'.height (.inr d) - radius d)
      (L'.height (.inr d) + radius d) → L'.height (.inr d) ∉ I →
      ∃ x k₀ k₁, L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ := fun d I h₁ h₂ hno => by
    have ha := h₁ ⟨hS'.lt_height.le, hS'.height_lt.le⟩
    have hnear : |L'.height a - L'.height (.inr d)| < radius d :=
      abs_sub_lt_iff.2 ⟨by linarith [(h₂ ha).2], by linarith [(h₂ ha).1]⟩
    rcases a with v | c
    · rw [← eventAt_congr h.pos_one']
      exact h.pass v d hnear
    · obtain rfl := h.eq_of_mem_band hnear
        (show |L'.height (.inr c) - L'.height (.inr c)| < radius c by
          rw [sub_self, abs_zero]; linarith [h.gap_lt c, h.gap_pos])
      exact absurd ha hno
  by_cases hlow : ∃ d, L'.height (.inr d) - radius d < p ∧ q < L'.height (.inr d)
  · obtain ⟨d, hd₁, hd₂⟩ := hlow
    have hI : Icc p q ⊆ Ioo (L'.height (.inr d) - radius d) (L'.height (.inr d)) :=
      Icc_subset_Ioo hd₁ hd₂
    obtain ⟨x, k₀, k₁, he⟩ := pass d _ hI
      (Ioo_subset_Ioo_right (by linarith [h.gap_lt d, h.gap_pos]))
      fun e => e.2.false
    rw [h.word_below (hI (left_mem_Icc.2 pq)), h.word_below (hI (right_mem_Icc.2 pq))]
    exact (h.follows_below d).wordIsotopic_slabWord hL hL' hs h.pos_one' hS hq hI hfp hfq he
  by_cases hhigh : ∃ d, L'.height (.inr d) < p ∧ q < L'.height (.inr d) + radius d
  · obtain ⟨d, hd₁, hd₂⟩ := hhigh
    have hI : Icc p q ⊆ Ioo (L'.height (.inr d)) (L'.height (.inr d) + radius d) :=
      Icc_subset_Ioo hd₁ hd₂
    obtain ⟨x, k₀, k₁, he⟩ := pass d _ hI
      (Ioo_subset_Ioo_left (by linarith [h.gap_lt d, h.gap_pos]))
      fun e => e.1.false
    rw [h.word_above (hI (left_mem_Icc.2 pq)), h.word_above (hI (right_mem_Icc.2 pq))]
    exact (h.follows_above d).wordIsotopic_slabWord hL hL' hs h.pos_one' hS hq hI hfp hfq he
  have hout : ∀ d, ¬(L'.height (.inr d) - radius d < p ∧ q < L'.height (.inr d)) ∧
      ¬(L'.height (.inr d) < p ∧ q < L'.height (.inr d) + radius d) := fun d =>
    ⟨fun hd => hlow ⟨d, hd⟩, fun hd => hhigh ⟨d, hd⟩⟩
  obtain ⟨cong, ep, eq⟩ := hL'.wordIsotopic_slabWord_congr hL h.pos_one hS' hq
    (by rcases a with v | c
        · obtain ⟨b, hb⟩ : ∃ b, S.node (S.segmentAt v true) b = Shape.eventNode (.inl v) :=
            ⟨true, by simp [Shape.segmentAt, Shape.node, Shape.eventNode]⟩
          rw [← hb]
          by_contra hne
          have hd : L'.dir (S.segmentAt v true) 1 ≠ 0 := by
            rw [dir_one_congr h.pos_one']; exact hs _
          obtain ⟨hl, hu⟩ : L'.pos (L'.lowNode (S.segmentAt v true)) 1 ≤ q ∧
              p ≤ L'.pos (L'.highNode (S.segmentAt v true)) 1 := by
            have hv : L'.pos (S.node (S.segmentAt v true) b) 1 = L'.height (.inl v) := by
              rw [hb, ← L'.height_eq]
            have hlt := L'.pos_lowNode_lt_highNode hd
            rcases L'.nodes_cases _ hd with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> cases b <;>
              simp only [e₀, e₁] at hv <;> constructor <;>
              linarith [hS'.lt_height, hS'.height_lt]
          exact hne (h.same_of_slab hS' hout hl hu b).1.symm
        · change L.coupon c = L'.coupon c
          rw [h.coupon_eq])
    fun k hl hu b => ⟨(h.same_of_slab hS' hout hl hu b).1.symm,
      (h.same_of_slab hS' hout hl hu b).2.symm⟩
  rcases a with v | c
  · have wp := h.wordIsotopic_word_start hL hS' hfp hout fun d hd => by simp at hd
    have wq := h.wordIsotopic_word_end hL hS' hfq hout fun d hd => by simp at hd
    rw [← ep, ← eq] at cong
    have k₁ := wq.appendLeft (hL.isPath_slabWord hS hq)
    have k₂ := wp.appendRight cong.isPath_left
    rw [List.append_nil] at k₁
    rw [List.nil_append] at k₂
    rw [← eq]
    exact (k₁.trans cong.symm).trans k₂.symm
  · obtain ⟨R, hR, ht⟩ := h.exists_turned_below hL hL' hS' hfp hout
    obtain ⟨R', hR', ht'⟩ := h.exists_turned_above hL hL' hS' hq hfq hout
    have turned := hL'.wordIsotopic_slabWord_turned hS' (turns c) R R' hR hR' ht ht'
    have cut := (hL'.isSlabSize_epsilon hS').2 _ ⟨(hL'.isSlabSize_epsilon hS').1, le_rfl⟩
    have mp : p ∈ Icc p q := left_mem_Icc.2 pq
    have mq : q ∈ Icc p q := right_mem_Icc.2 pq
    have ends := (cut.isPath_cutWord hL' hS' hq)
    have e₁ : L'.endsAt p = levelEnds
        (Cluster.belowEnd (L'.crossingEnd (L'.height (.inr c))) (L'.eventAt (.inr c)).event)
        (L'.belowPath (.inr c) (L'.eventAt (.inr c)) (L'.slabCut (.inr c) p q) p) := by
      rw [endsAt, ← levelEnds_comp _ (belowEquiv hL' hS')
        (hL'.isLevel_acrossLevel (hS'.height_ne mp hS'.lt_height.ne)),
        funext (acrossEnd_belowEquiv hL' hS'), ← funext (belowPath_start hL' hS' cut.lt_below)]
    have e₂ : L'.endsAt q = levelEnds
        (Cluster.aboveEnd (L'.crossingEnd (L'.height (.inr c))) (L'.eventAt (.inr c)).event)
        (L'.abovePath (.inr c) (L'.eventAt (.inr c)) (L'.slabCut (.inr c) p q) q) := by
      rw [endsAt, ← levelEnds_comp _ (aboveEquiv hL' hS' hq)
        (hL'.isLevel_acrossLevel (hS'.height_ne mq hS'.height_lt.ne')),
        funext (acrossEnd_aboveEquiv hL' hS' hq), ← funext (abovePath_end hL' hS' hq cut.lt_above)]
    rw [← e₁, ← e₂] at turned
    have pq' : IsPath (L'.endsAt q) (h.word q) (L'.endsAt q) := by
      by_cases hne : (S.label c).top = []
      · rw [← eq]
        exact (h.wordIsotopic_word_end hL hS' hfq hout fun d hd => by
          obtain rfl := Sum.inr_injective hd; exact hne).isPath_left
      · have hband : q ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) := by
          refine ⟨hS'.height_lt, ?_⟩
          by_contra hlt
          exact h.not_two_above hne hS' (x := L'.height (.inr c)) hS'.lt_height.le
            (by linarith [not_lt.1 hlt, h.gap_lt c, h.gap_pos]) le_rfl
            (by linarith [h.gap_lt c, h.gap_pos])
        have hfq' : ∀ b, L'.height b ≠ q := by rw [hh]; exact hfq
        have hI : Icc q q ⊆ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c) := by
          simp [hband.1, hband.2]
        obtain ⟨hF, hF'⟩ := (h.follows_above c).choose_spec.2.2 q q hI
        rw [h.word_above hband, (h.follows_above c).word_eq hI (left_mem_Icc.2 le_rfl) hfq hfq']
        nth_rw 1 [← eq]
        rw [hF.endsAt_eq hL (left_mem_Icc.2 le_rfl) hfq,
          hF'.endsAt_eq hL' (left_mem_Icc.2 le_rfl) hfq']
        exact Reference.isPath_transport _ (hF.segmentOf_mem _ hfq) (hF'.segmentOf_mem _ hfq')
    rw [ep]
    exact (cong.symm.appendRight pq').trans turned

/-- Above the last event no turns are left. -/
theorem wordIsotopic_wordFrom_last (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) {p : ℝ}
    (hp : L.IsStart p []) :
    WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p [])
      (h.word p ++ L'.wordFrom p []) := by
  have hp' : L'.IsStart p [] := hp.of_height_eq h.height_eq'
  have hbelow : ∀ b, L'.height b < p := fun b => hp'.height_lt b List.not_mem_nil
  have same : ∀ k : L.Across p, ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    same_of_vertex_eq h.bottom_eq.symm h.top_eq.symm h.coupon_eq.symm fun v b' hv => by
      by_contra hne
      obtain ⟨c, hd, hact⟩ := h.vertex_eq v (Ne.symm hne)
      have hk := (across_iff_congr h.pos_one' k.1).1 k.2
      have near : p < L'.height (.inl v) + g := by
        have hs := abs_lt.1 (h.short k.1)
        rw [dir_apply_one] at hs
        have hv' : L'.pos (S.node k.1 b') 1 = L'.height (.inl v) := by rw [hv, L'.height_eq]; rfl
        have := hk.2
        unfold highNode at this
        cases b' <;> cases hd' : decide (0 < L'.dir k.1 1) <;> rw [hd'] at this <;>
          linarith [hs.1, hs.2, hv']
      have hv₁ := hbelow (.inl v)
      have hc₁ := hbelow (.inr c)
      split_ifs at hact with hside
      · rw [abs_of_neg (sub_neg.2 hside)] at hd
        linarith [hd.1, h.gap_pos]
      · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hside))] at hd
        obtain ⟨e, he⟩ := h.dense_above c hact p ⟨hc₁.le, by linarith [hd.2, h.gap_pos]⟩
        linarith [hbelow e, he.1]
  have hfp := hp.height_ne
  have w : WordIsotopic (L.endsAt p) (L.endsAt p) (h.word p) [] := by
    by_cases hb : ∃ c, p ∈ Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c))
    · obtain ⟨c, hc⟩ := hb
      linarith [hbelow (.inr c), hc.2]
    by_cases hb' : ∃ c, p ∈ Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c)
    · obtain ⟨c, hc⟩ := hb'
      rw [h.word_above hc]
      refine (h.follows_above c).wordIsotopic_word_nil hL h.pos_one' hfp same ?_
      by_cases hact : (S.label c).top = []
      · exact .inr (by rw [hact]; rfl)
      · refine .inl (h.angle_turns c p ?_)
        rw [abs_of_pos (sub_pos.2 hc.1)]
        by_contra hlt
        obtain ⟨e, he⟩ := h.dense_above c hact p ⟨hc.1.le, by linarith [h.gap_pos]⟩
        linarith [hbelow e, he.1]
    rw [h.word_outside fun c => ⟨fun hc => hb ⟨c, hc⟩, fun hc => hb' ⟨c, hc⟩⟩]
    exact .refl rfl
  -- both words are those of the segments across, which agree
  have k₁ := hp.wordIsotopic_wordFrom_nil hL
  have k₂ := hp'.wordIsotopic_wordFrom_nil hL'
  set σ : L.Across p ≃ L'.Across p :=
    Equiv.subtypeEquivRight fun k => across_iff_congr h.pos_one' k
  have hγ : Continuous fun (u : ℝ) (k : L'.Across p) =>
      L'.levelPoint k.1 (p + u * (1 - p)) (p + u * (1 - p)) :=
    continuous_pi fun k => (isFamily_const L').continuous_levelPoint
      (fun _ => dir_ne_zero_across k) (continuous_const (y := (0 : ℝ))) (by fun_prop) (by fun_prop)
  have hl : ∀ u ∈ Icc (0 : ℝ) 1,
      IsLevel fun k : L'.Across p => L'.levelPoint k.1 (p + u * (1 - p)) (p + u * (1 - p)) :=
    fun u hu => hp'.isLevel_above hL'
      ⟨by nlinarith [hu.1, hp'.lt_one], by nlinarith [hu.2, hp'.lt_one]⟩
  have rel := wordIsotopic_levelWord_relabel (Coupon := Coupon) (L'.acrossEnd p) σ zero_le_one
    hγ.continuousOn hl
  have e : (fun k => L'.acrossEnd p (σ k)) = L.acrossEnd p := funext fun k => by
    simp [σ, acrossEnd, segmentEnd, dir_one_congr h.pos_one']
  have e' : (fun (u : ℝ) (k : L.Across p) =>
      L'.levelPoint (σ k).1 (p + u * (1 - p)) (p + u * (1 - p))) =
      fun u k => L.levelPoint k.1 (p + u * (1 - p)) (p + u * (1 - p)) := funext fun u => funext
    fun k => levelPoint_congr (same k) _ _
  rw [e, e'] at rel
  have ends : L'.endsAt p = L.endsAt p := by
    rw [endsAt, endsAt, ← levelEnds_comp (L'.acrossEnd p) σ
      (hL'.isLevel_acrossLevel hp'.height_ne), e]
    congr 1
    funext k
    exact levelPoint_congr (same k) p p
  rw [ends, ← h.top_eq] at k₂
  have k₃ := (k₁.symm.trans (rel.cast ?_ ?_)).trans k₂
  · have k₄ := w.appendRight (k₃.isPath_right)
    rw [List.nil_append] at k₄
    exact k₃.trans k₄.symm
  · simp only [zero_mul, add_zero]
    exact ends
  · simp only [one_mul, add_sub_cancel]
    rw [h.top_eq]
    exact (hp'.levelEnds_top hL').2

/-- A layout with turned legs has the word of the straight one. -/
theorem wordIsotopic_word (hL : L.IsAdmissible) (hL' : L'.IsAdmissible) (hR : L'.IsRegular) :
    WordIsotopic (levelEnds S.bottom L'.bottom) (levelEnds S.top L'.top) L.word L'.word := by
  have hR' : L.IsRegular := by rw [IsRegular, ← h.height_eq']; exact hR
  have first : WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.bottom L.bottom)
      (h.word (-1)) [] := by
    rw [h.word_outside fun c => ⟨fun hc => ?_, fun hc => ?_⟩]
    · exact .refl rfl
    all_goals
      have := h.radius_lt c
      have := neg_abs_le (L'.height (.inr c))
      linarith [hc.1, hc.2, h.gap_lt c, h.gap_pos]
  rw [← h.bottom_eq, ← h.top_eq]
  exact hL.wordIsotopic_word_transport hL' hR' h.height_eq' h.top_eq.symm first h.bottom_eq.symm
    (fun a p q hS hq hfp hfq => h.wordIsotopic_slabWord hL hL' (hL.hasSlopes hR') a p q hS hq hfp
      hfq)
    fun p hp => h.wordIsotopic_wordFrom_last hL hL' hp

end IsTurned

end Layout

end Canon.Skein.RibbonLevel

end
