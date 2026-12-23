/-
Two readings of two coupons on the loop through two halves of a handle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.ColumnRods

/-!
# Figures on the loop

The loop, shown by the long column shifted along it, by the left strand of the paired column or
with two coupons on it.  Two coupons shown by the long column are the same two coupons in the
other order shown by the column shifted half the way round.

## Main definitions

* `BordismPresentation.ModularFunctor.shiftedPlace`, `rightPlace`: the placings.
* `BordismPresentation.ModularFunctor.outsideHeights`: the heights outside the long column.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.rod_outside_sup_id`.
* `BordismPresentation.ModularFunctor.IsHandleMap.rod_outside_sup_comp_shift`.
* `BordismPresentation.ModularFunctor.IsHandleMap.image_pairPlace_tensor`.
* `BordismPresentation.ModularFunctor.IsHandleMap.image_pairPlace_id_sup`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The long column moved by `s` along the loop. -/
def shiftedPlace (s : ℝ) : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) fun z => longHeight z + s

/-- The right half of the paired column. -/
def rightPlace : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape (1 / 16) (1 / 16) (1 / 16) (1 / 2) longHeight

/-- The heights of the loop outside the long column moved by `s`. -/
def outsideHeights (s : ℝ) : Set ℝ :=
  Icc (longHeight 2 + s) (longHeight (-1) + 4 + s)

/-- The long column is the column moved by `0`. -/
theorem shiftedPlace_zero : shiftedPlace 0 = longPlace := by
  simp [shiftedPlace, longPlace]

/-- The left half of the paired column, as a composition. -/
theorem pairPlace_comp_lHalf : pairPlace ∘ Block.tube (fun _ => Block.lHalf) = longPlace :=
  funext fun p => by
    rw [← pairPlace_leftHalf p.1 p.2.1 p.2.2]
    refine congrArg pairPlace ?_
    simp [Block.tube, Block.lHalf, Block.app_rect, Prod.ext_iff]
    ring

/-- The right half of the paired column, as a composition. -/
theorem pairPlace_comp_rHalf : pairPlace ∘ Block.tube (fun _ => Block.rHalf) = rightPlace :=
  funext fun p => by
    simp only [pairPlace, rightPlace, comp_apply, Block.tube, Block.rHalf, Block.app_rect,
      columnShape]
    refine congrArg loopCoord (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> ring

/-- The halves of the region of a column stay in it. -/
theorem tube_halves_mem_placeRegion {p : ℝ × ℝ × ℝ} (hp : p ∈ columnSlab) :
    Block.tube (fun _ => Block.lHalf) p ∈ placeRegion ∧
      Block.tube (fun _ => Block.rHalf) p ∈ placeRegion := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩ := hp
  simp only [Block.tube, Block.lHalf, Block.rHalf, Block.app_rect, placeRegion, mem_ofPred_eq,
    abs_lt, mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Every height between two heights of the long column is one. -/
theorem exists_longHeight_eq {p q t : ℝ} (hpq : p ≤ q)
    (ht : t ∈ Icc (longHeight p) (longHeight q)) : ∃ z ∈ Icc p q, longHeight z = t :=
  intermediate_value_Icc hpq contDiff_longHeight.continuous.continuousOn ht

/-- The heights of the shifted coupons, through the middle of them. -/
theorem longHeight_values : longHeight (1 / 6) = 11 / 12 ∧ longHeight (1 / 3) = 13 / 12 ∧
    longHeight (2 / 3) = 35 / 12 ∧ longHeight (5 / 6) = 37 / 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [longHeight_of_low (by constructor <;> norm_num)]; norm_num
  · rw [longHeight_of_low (by constructor <;> norm_num)]; norm_num
  · rw [longHeight_of_high (by constructor <;> norm_num)]; norm_num
  · rw [longHeight_of_high (by constructor <;> norm_num)]; norm_num

variable {C : Type u} {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The three placings are charts. -/
theorem IsHandleMap.isColumnChart_places (s : ℝ) :
    (ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂ ∘ shiftedPlace s)
        placeRegion ∧
      InjOn (loopLine X a b q j₁ j₂ ∘ shiftedPlace s) placeRegion ∧
      ∀ p ∈ placeRegion, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt Z.orientation (loopLine X a b q j₁ j₂ ∘ shiftedPlace s) p) ∧
    (ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂ ∘ pairPlace)
        placeRegion ∧
      InjOn (loopLine X a b q j₁ j₂ ∘ pairPlace) placeRegion ∧
      ∀ p ∈ placeRegion, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt Z.orientation (loopLine X a b q j₁ j₂ ∘ pairPlace) p) ∧
    (ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂ ∘ sparePlace)
        placeRegion ∧
      InjOn (loopLine X a b q j₁ j₂ ∘ sparePlace) placeRegion ∧
      ∀ p ∈ placeRegion, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt Z.orientation (loopLine X a b q j₁ j₂ ∘ sparePlace) p) := by
  have bd : ∀ (w sx sy c : ℝ), 0 < sx → 0 < sy → 0 ≤ w → sx + sy * (1 + |c - 1 / 2|) + w ≤ 1 / 4 →
      ∀ p ∈ placeRegion, |sx * (p.1 - 1 / 2)| + |sy * (p.2.1 - c) + w| < 1 / 4 := by
    intro w sx sy c hx hy hw hsum p hp
    have h1 : |sx * (p.1 - 1 / 2)| < sx := by
      rw [abs_mul, abs_of_pos hx]; exact mul_lt_of_lt_one_right hx hp.1
    have h2 : |sy * (p.2.1 - c)| ≤ sy * (1 + |c - 1 / 2|) := by
      rw [abs_mul, abs_of_pos hy]
      refine mul_le_mul_of_nonneg_left ?_ hy.le
      calc |p.2.1 - c| = |(p.2.1 - 1 / 2) - (c - 1 / 2)| := by ring_nf
        _ ≤ |p.2.1 - 1 / 2| + |c - 1 / 2| := abs_sub _ _
        _ ≤ 1 + |c - 1 / 2| := by linarith [hp.2.1]
    calc |sx * (p.1 - 1 / 2)| + |sy * (p.2.1 - c) + w|
        ≤ |sx * (p.1 - 1 / 2)| + (|sy * (p.2.1 - c)| + |w|) := by gcongr; exact abs_add_le _ _
      _ < 1 / 4 := by rw [abs_of_nonneg hw]; linarith
  refine ⟨hq.isColumnChart_loopLine hg (by norm_num) (by norm_num)
      (contDiff_longHeight.add contDiff_const) (fun z => ?_) (h₀ := s) (fun z hz => ?_)
      (bd 0 (1 / 16) (1 / 16) (1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num)),
    hq.isColumnChart_loopLine hg (by norm_num) (by norm_num) contDiff_longHeight
      exists_hasDerivAt_longHeight (h₀ := 0) (fun z hz => by simpa using longHeight_mem hz)
      (bd 0 (1 / 16) (1 / 8) (1 / 4) (by norm_num) (by norm_num) le_rfl (by norm_num)),
    hq.isColumnChart_loopLine hg (by norm_num) (by norm_num) contDiff_spareHeight
      exists_hasDerivAt_spareHeight (h₀ := 0) (fun z _ => by simpa using spareHeight_mem z)
      (bd (1 / 16) (1 / 64) (1 / 64) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_longHeight z
    exact ⟨d, hd, hd'.add_const s⟩
  · have := longHeight_mem hz
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Rods over heights in the same classes modulo four are equal. -/
theorem IsHandleMap.rod_loopLine_congr {w : ℝ} (hw : |w| < 1 / 4) {I J : Set ℝ} (V : C)
    (h₁ : ∀ t ∈ I, ∃ n : ℤ, t + n * 4 ∈ J) (h₂ : ∀ t ∈ J, ∃ n : ℤ, t + n * 4 ∈ I) :
    rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) I V =
      rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) J V := by
  have key : ∀ {I J : Set ℝ}, (∀ t ∈ I, ∃ n : ℤ, t + n * 4 ∈ J) →
      rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) I V ⊆
        rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) J V := by
    rintro I J h z ⟨t, ht, rest⟩
    obtain ⟨n, hn⟩ := h t ht
    have hz : z ∈ rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) {t} V :=
      ⟨t, rfl, rest⟩
    rw [← hq.rod_loopLine_add_period hg hw n {t} V, image_singleton] at hz
    obtain ⟨t', ht', rest'⟩ := hz
    obtain rfl : t' = t + n * 4 := ht'
    exact ⟨_, hn, rest'⟩
  exact Subset.antisymm (key h₁) (key h₂)

/-- Rods on the loop over heights in the same classes modulo four are equal. -/
theorem IsHandleMap.rod_loop_congr {I J : Set ℝ} (V : C)
    (h₁ : ∀ t ∈ I, ∃ n : ℤ, t + n * 4 ∈ J) (h₂ : ∀ t ∈ J, ∃ n : ℤ, t + n * 4 ∈ I) :
    rod (loopLine X a b q j₁ j₂) I V = rod (loopLine X a b q j₁ j₂) J V := by
  have h := hq.rod_loopLine_congr hg (w := 0) (by norm_num) V h₁ h₂
  simpa using h

/-- The axis of the shifted column. -/
theorem IsHandleMap.image_axisPoints_shiftedPlace (s : ℝ) (T : Set ℝ) (V : C) :
    pushPoint (loopLine X a b q j₁ j₂ ∘ shiftedPlace s) '' axisPoints (V, true) T =
      rod (loopLine X a b q j₁ j₂) ((fun z => longHeight z + s) '' T) V := by
  refine (image_axisPoints_place (Γ := loopLine X a b q j₁ j₂) (w := 0) (by norm_num)
    (fun z _ => ?_) (fun z _ => hq.mdifferentiableAt_loopLine hg (by norm_num) _) V).trans ?_
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_longHeight z
    exact ⟨d, hd, hd'.add_const s⟩
  · simp

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The loop with the column of one strand on it is the loop. -/
theorem IsHandleMap.rod_outside_sup_id (s : ℝ) (V : C) :
    ((rod (loopLine X a b q j₁ j₂) (outsideHeights s) V, ∅) : BordismFigure C Z.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace s)
          (columnFigure (RibbonDiagramB.id (.of (V, true)))) =
      (rod (loopLine X a b q j₁ j₂) (Ico 0 4) V, ∅) := by
  rw [columnFigure_id_point]
  refine Prod.ext ?_ ?_
  · show rod _ _ V ∪ pushPoint _ '' axisPoints _ _ = _
    rw [hq.image_axisPoints_shiftedPlace hg, ← rod_union]
    refine hq.rod_loop_congr hg V (fun t _ => ⟨-⌊t / 4⌋, ?_⟩) fun t ht => ?_
    · have h1 := Int.floor_le (t / 4)
      have h2 := Int.lt_floor_add_one (t / 4)
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have e1 := longHeight_neg_one
      have e2 := longHeight_two
      set c := longHeight (-1) + s
      have h1 := Int.floor_le ((t - c) / 4)
      have h2 := Int.lt_floor_add_one ((t - c) / 4)
      rcases le_or_gt (longHeight 2 + s) (t + -(⌊(t - c) / 4⌋ : ℝ) * 4) with h | h
      · exact ⟨-⌊(t - c) / 4⌋, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      rcases (show c ≤ t + -(⌊(t - c) / 4⌋ : ℝ) * 4 by linarith).eq_or_lt with h' | h'
      · exact ⟨-⌊(t - c) / 4⌋ + 1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      refine ⟨-⌊(t - c) / 4⌋, Or.inr ?_⟩
      push_cast
      obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := -1) (q := 2) (by norm_num)
        (t := t + -(⌊(t - c) / 4⌋ : ℝ) * 4 - s) ⟨by linarith, by linarith⟩
      refine ⟨z, ⟨hz.1.lt_of_ne fun e' => ?_, hz.2.lt_of_ne fun e' => ?_⟩, by
        show longHeight z + s = _
        linarith⟩
      · subst e'; linarith
      · subst e'; linarith
  · simp [Figure.image]

/-- The loop with two coupons on it, read in the shifted column. -/
theorem IsHandleMap.rod_outside_sup_comp (s : ℝ) (x w : C)
    (f : RibbonDiagramB.obj (.of (x, true)) ⟶ RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶ RibbonDiagramB.obj (.of (x, true))) :
    ((rod (loopLine X a b q j₁ j₂) (outsideHeights s) x, ∅) : BordismFigure C Z.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace s)
          (columnFigure ((RibbonDiagramB.coupon (.of (x, true)) (.of (w, true)) f).comp
            (RibbonDiagramB.coupon (.of (w, true)) (.of (x, true)) g))) =
      (rod (loopLine X a b q j₁ j₂) (Icc (37 / 12 + s) (59 / 12 + s)) x ∪
          rod (loopLine X a b q j₁ j₂) (Icc (13 / 12 + s) (35 / 12 + s)) w,
        (Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace s)
          ((∅, couponPair f g) : Figure C)).2) := by
  obtain ⟨v1, v2, v3, v4⟩ := longHeight_values
  have mono := strictMono_longHeight
  have m1 : longHeight (-1) < longHeight (1 / 6) := mono (by norm_num)
  have m2 : longHeight (5 / 6) < longHeight 2 := mono (by norm_num)
  rw [columnFigure_comp_coupons]
  refine Prod.ext ?_ ?_
  · show rod _ _ x ∪ pushPoint _ '' (axisPoints _ _ ∪ axisPoints _ _) = _
    rw [image_union, hq.image_axisPoints_shiftedPlace hg, hq.image_axisPoints_shiftedPlace hg,
      ← union_assoc, ← rod_union]
    refine congrArg₂ (· ∪ ·) (hq.rod_loop_congr hg x ?_ ?_) ?_
    · rintro t (ht | ⟨z, hz | hz, rfl⟩)
      · exact ⟨0, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
      · have h1 := mono hz.1
        have h2 := mono.monotone hz.2
        exact ⟨1, by push_cast; linarith [longHeight_neg_one], by push_cast; linarith⟩
      · have h1 := mono.monotone hz.1
        have h2 := mono hz.2
        exact ⟨0, by push_cast; linarith, by push_cast; linarith [longHeight_two]⟩
    · rintro t ⟨h1, h2⟩
      rcases lt_or_ge t (longHeight 2 + s) with h | h
      · obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := 5 / 6) (q := 2) (by norm_num)
          (t := t - s) ⟨by linarith, by linarith⟩
        refine ⟨0, Or.inr ⟨z, Or.inr ⟨hz.1, hz.2.lt_of_ne fun e' => ?_⟩, ?_⟩⟩
        · subst e'; linarith
        · show longHeight z + s = _
          push_cast
          linarith
      rcases le_or_gt t (longHeight (-1) + 4 + s) with h' | h'
      · exact ⟨0, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := -1) (q := 1 / 6) (by norm_num)
        (t := t - 4 - s) ⟨by linarith, by linarith⟩
      refine ⟨-1, Or.inr ⟨z, Or.inl ⟨hz.1.lt_of_ne fun e' => ?_, hz.2⟩, ?_⟩⟩
      · subst e'; linarith
      · show longHeight z + s = _
        push_cast
        linarith
    · refine congrArg (fun I => rod (loopLine X a b q j₁ j₂) I w) (Set.ext fun t => ⟨?_, ?_⟩)
      · rintro ⟨z, hz, rfl⟩
        have h1 := mono.monotone hz.1
        have h2 := mono.monotone hz.2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := 1 / 3) (q := 2 / 3) (by norm_num)
          (t := t - s) ⟨by linarith, by linarith⟩
        exact ⟨z, hz, by linarith⟩
  · exact empty_union _

/-- **Two readings of two coupons on the loop**: the same two coupons in the other order, read
half the way round. -/
theorem IsHandleMap.rod_outside_sup_comp_shift (x w : C)
    (f : RibbonDiagramB.obj (.of (x, true)) ⟶ RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶ RibbonDiagramB.obj (.of (x, true))) :
    ((rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) : BordismFigure C Z.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace 0)
          (columnFigure ((RibbonDiagramB.coupon (.of (x, true)) (.of (w, true)) f).comp
            (RibbonDiagramB.coupon (.of (w, true)) (.of (x, true)) g))) =
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 2) w, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace 2)
          (columnFigure ((RibbonDiagramB.coupon (.of (w, true)) (.of (x, true)) g).comp
            (RibbonDiagramB.coupon (.of (x, true)) (.of (w, true)) f))) := by
  rw [hq.rod_outside_sup_comp hg, hq.rod_outside_sup_comp hg]
  refine Prod.ext ?_ ?_
  · show _ ∪ _ = _ ∪ _
    rw [union_comm]
    refine congrArg₂ (· ∪ ·) (hq.rod_loop_congr hg w ?_ ?_) (hq.rod_loop_congr hg x ?_ ?_)
    · exact fun t ht => ⟨1, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    · exact fun t ht => ⟨-1, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    · exact fun t ht => ⟨0, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    · exact fun t ht => ⟨0, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  · have hsq : ∀ (top : Bool) (r : unitSquare), loopLine X a b q j₁ j₂ (shiftedPlace 0
          (squeeze top (RibbonDiagramB.square r))) =
        loopLine X a b q j₁ j₂ (shiftedPlace 2 (squeeze (!top) (RibbonDiagramB.square r))) := by
      intro top r
      obtain ⟨-, h1, h2⟩ := r.2
      simp only [shiftedPlace, comp_apply, loopCoord_apply, columnShape, squeeze,
        RibbonDiagramB.square]
      cases top
      · simp only [level, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        rw [longHeight_of_low ⟨by linarith, by linarith⟩,
          longHeight_of_high ⟨by linarith, by linarith⟩]
        refine (loopLine_add_period _ _ 1).symm.trans (congrArg _ (Prod.ext rfl ?_))
        push_cast
        ring
      · simp only [level, Bool.not_true, if_true, Bool.false_eq_true, if_false]
        rw [longHeight_of_high ⟨by linarith, by linarith⟩,
          longHeight_of_low ⟨by linarith, by linarith⟩]
        refine congrArg _ (Prod.ext rfl ?_)
        ring
    ext v
    simp only [Figure.image, couponPair, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
      or_and_right, exists_or, exists_eq_left]
    refine or_comm.trans (or_congr ?_ ?_) <;> refine and_congr Iff.rfl ?_
    · rw [show (loopLine X a b q j₁ j₂ ∘ shiftedPlace 0) ∘ squeeze true ∘
          unitSquare.domRestrict RibbonDiagramB.square =
        (loopLine X a b q j₁ j₂ ∘ shiftedPlace 2) ∘ squeeze false ∘
          unitSquare.domRestrict RibbonDiagramB.square from funext fun r => hsq true r]
    · rw [show (loopLine X a b q j₁ j₂ ∘ shiftedPlace 0) ∘ squeeze false ∘
          unitSquare.domRestrict RibbonDiagramB.square =
        (loopLine X a b q j₁ j₂ ∘ shiftedPlace 2) ∘ squeeze true ∘
          unitSquare.domRestrict RibbonDiagramB.square from funext fun r => hsq false r]

/-- **The paired column beside one strand**: the long column on the loop and a parallel strand. -/
theorem IsHandleMap.image_pairPlace_tensor (x c : C)
    (E : RibbonDiagramB C (.of (x, true)) (.of (x, true))) :
    Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
        (columnFigure (RibbonDiagramB.tensor E (RibbonDiagramB.id (.of (c, true))))) =
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure E) ⊔
        (rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2))
          (longHeight '' Ioo (-1) 2) c, ∅) := by
  obtain ⟨-, ⟨hP, -, -⟩, -⟩ := hq.isColumnChart_places hg 0
  have hd : ∀ r : Bool, Differentiable ℝ
      (Block.tube fun _ => bif r then Block.rHalf else Block.lHalf) := fun r =>
    (Block.contDiff_tube_const _).differentiable (by simp)
  have hmd : ∀ p ∈ placeRegion, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (loopLine X a b q j₁ j₂ ∘ pairPlace) p := fun p hp =>
    (hP.contMDiffAt (isOpen_placeRegion.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [columnFigure_tensor]
  have hsup : ∀ F F' : Figure C, Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
      (F ⊔ F') = Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace) F ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace) F' := fun F F' =>
    Prod.ext (image_union _ _ _) (Set.ext fun v => by
      simp [Figure.image, or_and_right, exists_or])
  rw [hsup]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · rw [figureImage_map (φ := loopLine X a b q j₁ j₂ ∘ pairPlace)
      (F := columnFigure E) (fun z hz => hmd _ (tube_halves_mem_placeRegion hz.2).1) (hd false),
      comp_assoc, pairPlace_comp_lHalf]
  · rw [figureImage_map (φ := loopLine X a b q j₁ j₂ ∘ pairPlace)
      (F := columnFigure (RibbonDiagramB.id (.of (c, true))))
      (fun z hz => hmd _ (tube_halves_mem_placeRegion hz.2).2) (hd true),
      comp_assoc, pairPlace_comp_rHalf, columnFigure_id_point]
    refine Prod.ext ?_ (by simp [Figure.image])
    exact image_axisPoints_place (Γ := loopLine X a b q j₁ j₂) (w := 1 / 16) (by norm_num)
      (fun z _ => exists_hasDerivAt_longHeight z)
      (fun z _ => hq.mdifferentiableAt_loopLine hg (by norm_num) _) c

/-- **The paired column with two strands**: the loop and a parallel strand. -/
theorem IsHandleMap.image_pairPlace_id_sup (x c : C) :
    ((rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) : BordismFigure C Z.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
          (columnFigure (RibbonDiagramB.id
            (FreeMonoidalCategory.tensor (.of (x, true)) (.of (c, true))))) =
      (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) ⊔
        (rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2))
          (longHeight '' Ioo (-1) 2) c, ∅) := by
  rw [columnFigure_id_tensor, ← columnFigure_tensor, hq.image_pairPlace_tensor hg,
    ← sup_assoc, ← shiftedPlace_zero, hq.rod_outside_sup_id hg]

/-- The spare column shows a strand across the paired one and two coupons off it. -/
theorem IsHandleMap.image_sparePlace_comp (w : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
        (columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (w, true)) f).comp
          (RibbonDiagramB.coupon (.of (w, true)) FreeMonoidalCategory.unit g))) =
      (rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2))
          (spareHeight '' Icc (1 / 3) (2 / 3)) w,
        (Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
          ((∅, couponPair f g) : Figure C)).2) := by
  rw [columnFigure_comp_coupons_unit]
  refine Prod.ext ?_ rfl
  exact image_axisPoints_place (Γ := loopLine X a b q j₁ j₂) (w := 1 / 16) (by norm_num)
    (fun z _ => exists_hasDerivAt_spareHeight z)
    (fun z _ => hq.mdifferentiableAt_loopLine hg (by norm_num) _) w

end BordismPresentation.ModularFunctor

end
