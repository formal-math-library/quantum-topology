import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches

/-!
# Pictures of words beside vertical strands

A picture of a word of slices on one side of the middle plane and vertical strands on the other
side show the word whiskered by the ends of these strands.

## Main results

* `Canon.Skein.IsWordPicture.beside_right`: vertical strands to the right of a word.
* `Canon.Skein.IsWordPicture.beside_left`: vertical strands to the left of a word.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.Skein

universe u v

open RibbonExamples (Space)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A B : SpacePicture κ Coupon} {a b ε : ℝ} {s s' : List (TangleEnd κ)}

/-- A strictly increasing map of the line below zero that fixes what is at most `-ε`. -/
def negativePart (ε x : ℝ) : ℝ :=
  min x (-ε) + ε / 2 * (max (x + ε) 0 / (1 + max (x + ε) 0))

/-- The map is continuous. -/
lemma continuous_negativePart : Continuous (negativePart ε) :=
  (continuous_id.min continuous_const).add (continuous_const.mul
    (((continuous_id.add continuous_const).max continuous_const).div
      (continuous_const.add ((continuous_id.add continuous_const).max continuous_const))
      fun x => (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (le_max_right (x + ε) 0))).ne'))

/-- The map fixes what is at most `-ε`. -/
lemma negativePart_of_le {x : ℝ} (hx : x ≤ -ε) : negativePart ε x = x := by
  simp [negativePart, min_eq_left hx, max_eq_right (show x + ε ≤ 0 by linarith)]

/-- The map has negative values and is strictly increasing. -/
lemma negativePart_neg_strictMono (hε : 0 < ε) :
    (∀ x, negativePart ε x < 0) ∧ StrictMono (negativePart ε) := by
  have hfrac : ∀ u : ℝ, 0 ≤ u → u / (1 + u) < 1 := fun u hu =>
    (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · rcases le_total x (-ε) with hx | hx
    · rw [negativePart_of_le hx]; linarith
    · have := hfrac _ (show (0 : ℝ) ≤ x + ε by linarith)
      rw [negativePart, min_eq_right hx, max_eq_left (by linarith)]
      nlinarith
  · rcases le_total y (-ε) with hy | hy
    · rwa [negativePart_of_le (hxy.le.trans hy), negativePart_of_le hy]
    · have hu : (0 : ℝ) ≤ y + ε := by linarith
      rcases le_or_gt x (-ε) with hx | hx
      · rw [negativePart_of_le hx, negativePart, min_eq_right hy, max_eq_left hu]
        rcases hx.lt_or_eq with hx | rfl
        · have : 0 ≤ ε / 2 * ((y + ε) / (1 + (y + ε))) :=
            mul_nonneg (by linarith) (div_nonneg hu (by linarith))
          linarith
        · have : 0 < ε / 2 * ((y + ε) / (1 + (y + ε))) :=
            mul_pos (by linarith) (div_pos (by linarith) (by linarith))
          linarith
      · rw [negativePart, negativePart, min_eq_right hy, min_eq_right hx.le, max_eq_left hu,
          max_eq_left (show (0 : ℝ) ≤ x + ε by linarith)]
        have : (x + ε) / (1 + (x + ε)) < (y + ε) / (1 + (y + ε)) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          linarith
        nlinarith

/-- The mirror image of `negativePart`. -/
def positivePart (ε x : ℝ) : ℝ := -negativePart ε (-x)

/-- A slice to the left of the middle plane with vertical strands to the right of it. -/
lemma IsSlice.beside_right {x : SlicedTangle.Slice κ Coupon} (h : IsSlice A x a b) (hε : 0 < ε)
    (hA : ∀ z ∈ A.points, z 0 ≤ -ε) (hB : ∀ z ∈ B.points, 0 < z 0)
    (hv : IsVertical (B.restrict {z | z 1 ∈ Icc a b}) s' a b) :
    IsSlice (A.union B) (x.whisker [] s') a b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  obtain ⟨hneg, hmono⟩ := negativePart_neg_strictMono hε
  have hfix : ∀ z ∈ A.points, negativePart ε (z 0) = z 0 := fun z hz =>
    negativePart_of_le (hA z hz)
  have hlt : ∀ z ∈ A.points, ∀ r,
      (z 0 < negativePart ε r ↔ z 0 < r) ∧ (negativePart ε r < z 0 ↔ r < z 0) := fun z hz r => by
    constructor <;> nth_rw 1 [← hfix z hz] <;> exact hmono.lt_iff_lt
  have hBnot : ∀ z ∈ B.points, ∀ r, negativePart ε r < z 0 := fun z hz r =>
    (hneg r).trans (hB z hz)
  have only : ∀ {U U' : Set Space}, (∀ z ∈ A.points, z ∈ U' ↔ z ∈ U) →
      (∀ z ∈ B.points, z ∉ U') → (A.union B).restrict U' = A.restrict U := fun {U U'} hU hB' => by
    rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := B)
      (Set.disjoint_left.2 hB'), (RibbonPicture.union_empty _).1, A.restrict_congr hU]
  refine ⟨fun y => negativePart ε (p y), fun y => negativePart ε (q y),
    continuous_negativePart.comp_continuousOn hp, continuous_negativePart.comp_continuousOn hq,
    fun y hy => hmono (hpq y hy), fun z hz' hy => ?_, ?_, ?_, ?_⟩
  · rw [RibbonPicture.points_union] at hz'
    rcases hz' with hz' | hz'
    · obtain ⟨h1, h2⟩ := hz z hz' hy
      exact ⟨by rw [← hfix z hz']; exact fun e => h1 (hmono.injective e),
        by rw [← hfix z hz']; exact fun e => h2 (hmono.injective e)⟩
    · exact ⟨(hBnot z hz' _).ne', (hBnot z hz' _).ne'⟩
  · show IsVertical _ ([] ++ x.left) a b
    rw [List.nil_append]
    refine (congrArg (IsVertical · x.left a b) (only ?_ ?_)).mpr hl
    · exact fun z hz' => and_congr_right fun _ => (hlt z hz' _).1
    · exact fun z hz' h' => lt_asymm h'.2 (hBnot z hz' _)
  · show IsElementary _ a b x.gen
    refine (congrArg (IsElementary · a b x.gen) (only ?_ ?_)).mpr hm
    · exact fun z hz' => and_congr_right fun _ => and_congr (hlt z hz' _).2 (hlt z hz' _).1
    · exact fun z hz' h' => lt_asymm h'.2.2 (hBnot z hz' _)
  · show IsVertical _ (x.right ++ s') a b
    have hl' : (A.union B).restrict
        {z | z 1 ∈ Icc a b ∧ negativePart ε (q (z 1)) < z 0 ∧ z 0 < 0} =
        A.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0} :=
      only (fun z hz' => and_congr_right fun _ =>
          ((and_iff_left (by linarith [hA z hz'])).trans (hlt z hz' _).2))
        fun z hz' h' => lt_asymm h'.2.2 (hB z hz')
    have hr' : (A.union B).restrict {z | z 1 ∈ Icc a b ∧ 0 < z 0} =
        B.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := A)
        (Set.disjoint_left.2 fun z hz' h' => by linarith [hA z hz', h'.2]),
        (RibbonPicture.union_empty _).2]
      exact B.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, hB z hz'⟩⟩
    rw [← hl'] at hr
    rw [← hr'] at hv
    rw [(A.union B).restrict_congr fun z hz' => ?_]
    · exact hr.append hv fun u hu v hv' _ => hu.2.2.trans hv'.2
    · rw [RibbonPicture.points_union] at hz'
      simp only [mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hq'⟩
        rcases hz' with hz' | hz'
        exacts [.inl ⟨hy, hq', by linarith [hA z hz']⟩, .inr ⟨hy, hB z hz'⟩]
      · rintro (⟨hy, hq', -⟩ | ⟨hy, h0⟩)
        exacts [⟨hy, hq'⟩, ⟨hy, (hneg _).trans h0⟩]

/-- A slice to the right of the middle plane with vertical strands to the left of it. -/
lemma IsSlice.beside_left {x : SlicedTangle.Slice κ Coupon} (h : IsSlice A x a b) (hε : 0 < ε)
    (hA : ∀ z ∈ A.points, ε ≤ z 0) (hB : ∀ z ∈ B.points, z 0 < 0)
    (hv : IsVertical (B.restrict {z | z 1 ∈ Icc a b}) s a b) :
    IsSlice (B.union A) (x.whisker s []) a b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  obtain ⟨hneg, hmono'⟩ := negativePart_neg_strictMono hε
  have hmono : StrictMono (positivePart ε) := fun u v huv => neg_lt_neg (hmono' (neg_lt_neg huv))
  have hpos : ∀ r, 0 < positivePart ε r := fun r => neg_pos.2 (hneg _)
  have hcont : Continuous (positivePart ε) := (continuous_negativePart.comp continuous_neg).neg
  have hfix : ∀ z ∈ A.points, positivePart ε (z 0) = z 0 := fun z hz => by
    rw [positivePart, negativePart_of_le (neg_le_neg (hA z hz)), neg_neg]
  have hlt : ∀ z ∈ A.points, ∀ r,
      (z 0 < positivePart ε r ↔ z 0 < r) ∧ (positivePart ε r < z 0 ↔ r < z 0) := fun z hz r => by
    constructor <;> nth_rw 1 [← hfix z hz] <;> exact hmono.lt_iff_lt
  have hBnot : ∀ z ∈ B.points, ∀ r, z 0 < positivePart ε r := fun z hz r =>
    (hB z hz).trans (hpos r)
  have only : ∀ {U U' : Set Space}, (∀ z ∈ A.points, z ∈ U' ↔ z ∈ U) →
      (∀ z ∈ B.points, z ∉ U') → (B.union A).restrict U' = A.restrict U := fun {U U'} hU hB' => by
    rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := B)
      (Set.disjoint_left.2 hB'), (RibbonPicture.union_empty _).2, A.restrict_congr hU]
  refine ⟨fun y => positivePart ε (p y), fun y => positivePart ε (q y),
    hcont.comp_continuousOn hp, hcont.comp_continuousOn hq,
    fun y hy => hmono (hpq y hy), fun z hz' hy => ?_, ?_, ?_, ?_⟩
  · rw [RibbonPicture.points_union] at hz'
    rcases hz' with hz' | hz'
    · exact ⟨(hBnot z hz' _).ne, (hBnot z hz' _).ne⟩
    · obtain ⟨h1, h2⟩ := hz z hz' hy
      exact ⟨by rw [← hfix z hz']; exact fun e => h1 (hmono.injective e),
        by rw [← hfix z hz']; exact fun e => h2 (hmono.injective e)⟩
  · show IsVertical _ (s ++ x.left) a b
    have hl' : (B.union A).restrict
        {z | z 1 ∈ Icc a b ∧ 0 < z 0 ∧ z 0 < positivePart ε (p (z 1))} =
        A.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)} :=
      only (fun z hz' => and_congr_right fun _ =>
          ((and_iff_right (by linarith [hA z hz'])).trans (hlt z hz' _).1))
        fun z hz' h' => lt_asymm h'.2.1 (hB z hz')
    have hr' : (B.union A).restrict {z | z 1 ∈ Icc a b ∧ z 0 < 0} =
        B.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := A)
        (Set.disjoint_left.2 fun z hz' h' => by linarith [hA z hz', h'.2]),
        (RibbonPicture.union_empty _).1]
      exact B.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, hB z hz'⟩⟩
    rw [← hl'] at hl
    rw [← hr'] at hv
    rw [(B.union A).restrict_congr fun z hz' => ?_]
    · exact hv.append hl fun u hu v hv' _ => hu.2.trans hv'.2.1
    · rw [RibbonPicture.points_union] at hz'
      simp only [mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hp'⟩
        rcases hz' with hz' | hz'
        exacts [.inl ⟨hy, hB z hz'⟩, .inr ⟨hy, by linarith [hA z hz'], hp'⟩]
      · rintro (⟨hy, h0⟩ | ⟨hy, -, hp'⟩)
        exacts [⟨hy, h0.trans (hpos _)⟩, ⟨hy, hp'⟩]
  · show IsElementary _ a b x.gen
    refine (congrArg (IsElementary · a b x.gen) (only ?_ ?_)).mpr hm
    · exact fun z hz' => and_congr_right fun _ => and_congr (hlt z hz' _).2 (hlt z hz' _).1
    · exact fun z hz' h' => lt_asymm h'.2.1 (hBnot z hz' _)
  · show IsVertical _ (x.right ++ []) a b
    rw [List.append_nil]
    refine (congrArg (IsVertical · x.right a b) (only ?_ ?_)).mpr hr
    · exact fun z hz' => and_congr_right fun _ => (hlt z hz' _).2
    · exact fun z hz' h' => lt_asymm h'.2 (hBnot z hz' _)

/-- A word to the left of the middle plane with vertical strands to the right of it shows the word
whiskered on the right. -/
theorem IsWordPicture.beside_right {w : List (SlicedTangle.Slice κ Coupon)} (hε : 0 < ε)
    (hA : ∀ z ∈ A.points, z 0 ≤ -ε) (hB : ∀ z ∈ B.points, 0 < z 0) (hQ : B.coupons = ∅)
    (hv : IsVertical (B.restrict {z | z 1 ∈ Icc a b}) s' a b) (h : IsWordPicture A w s a b) :
    IsWordPicture (A.union B) (w.map (SlicedTangle.Slice.whisker · [] s')) (s ++ s') a b := by
  induction w generalizing s a with
  | nil =>
    show IsVertical _ _ _ _
    have hl' : (A.union B).restrict {z | z 1 ∈ Icc a b ∧ z 0 < 0} =
        A.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := B)
        (Set.disjoint_left.2 fun z hz' h' => lt_asymm h'.2 (hB z hz')),
        (RibbonPicture.union_empty _).1]
      exact A.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, by linarith [hA z hz']⟩⟩
    have hr' : (A.union B).restrict {z | z 1 ∈ Icc a b ∧ 0 < z 0} =
        B.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := A)
        (Set.disjoint_left.2 fun z hz' h' => by linarith [hA z hz', h'.2]),
        (RibbonPicture.union_empty _).2]
      exact B.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, hB z hz'⟩⟩
    have h' : IsVertical (A.restrict {z | z 1 ∈ Icc a b}) s a b := h
    rw [← hl'] at h'
    rw [← hr'] at hv
    rw [(A.union B).restrict_congr fun z hz' => ?_]
    · exact h'.append hv fun u hu v hv' _ => hu.2.trans hv'.2
    · rw [RibbonPicture.points_union] at hz'
      simp only [mem_union, mem_ofPred_eq]
      refine ⟨fun hy => ?_, fun h => h.elim And.left And.left⟩
      rcases hz' with hz' | hz'
      exacts [.inl ⟨hy, by linarith [hA z hz']⟩, .inr ⟨hy, hB z hz'⟩]
  | cons x w ih =>
    obtain ⟨c, hc, hx, hw⟩ := h
    have h₁ := hv.restrict_slab (c := a) (d := c) le_rfl hc.2.le
    have h₂ := hv.restrict_slab (c := c) (d := b) hc.1.le le_rfl
    rw [RibbonPicture.restrict_restrict_inter hQ] at h₁ h₂
    rw [inter_eq_right.2 fun z hz => (⟨hz.1, hz.2.trans hc.2.le⟩ : z 1 ∈ Icc a b)] at h₁
    rw [inter_eq_right.2 fun z hz => (⟨hc.1.le.trans hz.1, hz.2⟩ : z 1 ∈ Icc a b)] at h₂
    refine ⟨c, hc, hx.beside_right hε hA hB h₁, ?_⟩
    rw [show (x.whisker [] s').tgt = x.tgt ++ s' by simp [SlicedTangle.Slice.tgt_whisker]]
    exact ih h₂ hw

/-- A word to the right of the middle plane with vertical strands to the left of it shows the word
whiskered on the left. -/
theorem IsWordPicture.beside_left {w : List (SlicedTangle.Slice κ Coupon)} (hε : 0 < ε)
    (hA : ∀ z ∈ A.points, ε ≤ z 0) (hB : ∀ z ∈ B.points, z 0 < 0) (hQ : B.coupons = ∅)
    (hv : IsVertical (B.restrict {z | z 1 ∈ Icc a b}) s a b) (h : IsWordPicture A w s' a b) :
    IsWordPicture (B.union A) (w.map (SlicedTangle.Slice.whisker · s [])) (s ++ s') a b := by
  induction w generalizing s' a with
  | nil =>
    show IsVertical _ _ _ _
    have hr' : (B.union A).restrict {z | z 1 ∈ Icc a b ∧ 0 < z 0} =
        A.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := B)
        (Set.disjoint_left.2 fun z hz' h' => lt_asymm h'.2 (hB z hz')),
        (RibbonPicture.union_empty _).2]
      exact A.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, by linarith [hA z hz']⟩⟩
    have hl' : (B.union A).restrict {z | z 1 ∈ Icc a b ∧ z 0 < 0} =
        B.restrict {z | z 1 ∈ Icc a b} := by
      rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty (P := A)
        (Set.disjoint_left.2 fun z hz' h' => by linarith [hA z hz', h'.2]),
        (RibbonPicture.union_empty _).1]
      exact B.restrict_congr fun z hz' => ⟨fun h => h.1, fun h => ⟨h, hB z hz'⟩⟩
    have h' : IsVertical (A.restrict {z | z 1 ∈ Icc a b}) s' a b := h
    rw [← hr'] at h'
    rw [← hl'] at hv
    rw [(B.union A).restrict_congr fun z hz' => ?_]
    · exact hv.append h' fun u hu v hv' _ => hu.2.trans hv'.2
    · rw [RibbonPicture.points_union] at hz'
      simp only [mem_union, mem_ofPred_eq]
      refine ⟨fun hy => ?_, fun h => h.elim And.left And.left⟩
      rcases hz' with hz' | hz'
      exacts [.inl ⟨hy, hB z hz'⟩, .inr ⟨hy, by linarith [hA z hz']⟩]
  | cons x w ih =>
    obtain ⟨c, hc, hx, hw⟩ := h
    have h₁ := hv.restrict_slab (c := a) (d := c) le_rfl hc.2.le
    have h₂ := hv.restrict_slab (c := c) (d := b) hc.1.le le_rfl
    rw [RibbonPicture.restrict_restrict_inter hQ] at h₁ h₂
    rw [inter_eq_right.2 fun z hz => (⟨hz.1, hz.2.trans hc.2.le⟩ : z 1 ∈ Icc a b)] at h₁
    rw [inter_eq_right.2 fun z hz => (⟨hc.1.le.trans hz.1, hz.2⟩ : z 1 ∈ Icc a b)] at h₂
    refine ⟨c, hc, hx.beside_left hε hA hB h₁, ?_⟩
    rw [show (x.whisker s []).tgt = s ++ x.tgt by simp [SlicedTangle.Slice.tgt_whisker]]
    exact ih h₂ hw

end Canon.Skein

end
