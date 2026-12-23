import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShifted
import Canon.TangleGeneral.Higher.Proofs.Birth.LegCentres
import Canon.TangleGeneral.Higher.Proofs.Birth.RowNarrow
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage

/-!
# The cuts of the contraction across the axis of a new leg

A part of a flattened and shrunk family of a new leg whose rows lie in the intervals narrowed about
the centres at the rate has the rows within the size of the axis and its intervals further than the
size to keep.  The magnification of the leg keeps the last time of a source in the core by itself,
as it is above that of the shrink.  So its contraction into the boxes squeezed again has its cuts.

## Main results

* `TangleGeneral.Higher.legMagnification_twelfth`: the magnification against the end intervals.
* `TangleGeneral.Higher.hasAcrossCuts_shrinkImage`: **the cuts.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open CobordismLow.Sites (lowerLevel upperLevel isLevel_lowerLevel isLevel_upperLevel)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- The width under a twelfth of two lengths, as the magnification is above the flattening of
the shrink with the ends of the span a sixth of these lengths from the levels. -/
theorem twelfth_of_lt {S L lo hi u v Λ : ℝ} (hS : 0 < S) (hL : 2 * S ≤ L) (hu : 0 < u)
    (hv : 0 < v) (hulo : u ≤ hi - lo) (hvlo : v ≤ hi - lo)
    (h : (12 * (hi - lo) / S ^ 3 * (L ^ 3 / 3 + S ^ 2 / 4 * L) +
        (hi - 1 / 6 * v - (lo + 1 / 6 * u))) *
      ((lo + 1 / 6 * u - lo)⁻¹ + (hi - (hi - 1 / 6 * v))⁻¹) < Λ) :
    12 * (hi - lo) ≤ (1 + Λ) * u ∧ 12 * (hi - lo) ≤ (1 + Λ) * v := by
  rw [show lo + 1 / 6 * u - lo = u / 6 by ring, show hi - (hi - 1 / 6 * v) = v / 6 by ring,
    inv_div, inv_div] at h
  have hW : 0 < hi - lo := hu.trans_le hulo
  have hX : 6 * (hi - lo) ≤ 12 * (hi - lo) / S ^ 3 * (L ^ 3 / 3 + S ^ 2 / 4 * L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hS 3)]
    nlinarith [mul_nonneg hW.le (pow_nonneg (show (0 : ℝ) ≤ L by linarith) 3),
      mul_le_mul_of_nonneg_left hL (mul_nonneg hW.le (sq_nonneg S))]
  have key : 6 * (hi - lo) * (6 / u + 6 / v) < Λ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h
  have hp₀ : 0 ≤ 6 * (hi - lo) * (6 / v) := by positivity
  have hp₁ : 0 ≤ 6 * (hi - lo) * (6 / u) := by positivity
  rw [mul_add] at key
  have hu' : 6 * (hi - lo) * (6 / u) * u = 36 * (hi - lo) := by field_simp; ring
  have hv' : 6 * (hi - lo) * (6 / v) * v = 36 * (hi - lo) := by field_simp; ring
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show 6 * (hi - lo) * (6 / u) ≤ Λ by linarith) hu.le]
  · nlinarith [mul_le_mul_of_nonneg_right (show 6 * (hi - lo) * (6 / v) ≤ Λ by linarith) hv.le]

/-- A magnification above the flattening of the shrink of a profile over its squeezed span is
above twelve times the length of the last time over its end intervals. -/
theorem twelfth_of_shrinkFlattening_lt {l : ℕ} {K : Fin 2 → ℕ}
    {D : CobordismLow.MovingGrid (ExtSimplex l) K} (C : StarProfile D)
    {S : (Fin (l + 1) → ℝ) → ℝ} {Λ : ℝ} {s : ExtSimplex l} (hS : 0 < S s.1)
    (hL : 2 * S s.1 ≤ C.spanEnd s - C.spanStart s)
    (h : shrinkFlattening (profileFunction C) S (levelReach D) (pointValue C.spanStart)
      (pointValue C.spanEnd) (pointValue (D.lo 1 0)) (pointValue (D.hi 1 (Fin.last _))) s.1 < Λ) :
    12 * (D.hi 1 (Fin.last _) s - D.lo 1 0 s) ≤ (1 + Λ) * (D.hi 1 0 s - D.lo 1 0 s) ∧
      12 * (D.hi 1 (Fin.last _) s - D.lo 1 0 s) ≤
        (1 + Λ) * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s) := by
  simp only [shrinkFlattening, levelReach, pointValue_val, profileFunction, simplexPoint_val] at h
  have hA : C.profile (C.spanStart s, s) = D.lo 1 0 s + 1 / 6 * (D.hi 1 0 s - D.lo 1 0 s) :=
    (C.star.levelPoint_spec (isLevel_lowerLevel (by norm_num) (by norm_num)) s).2
  have hB : C.profile (C.spanEnd s, s) =
      D.hi 1 (Fin.last _) s - 1 / 6 * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s) :=
    (C.star.levelPoint_spec (isLevel_upperLevel (by norm_num) (by norm_num)) s).2
  rw [hA, hB] at h
  have hu := D.lo_lt_hi 1 0 s
  have hv := D.lo_lt_hi 1 (Fin.last _) s
  have h₁ : D.lo 1 0 s ≤ D.lo 1 (Fin.last _) s := D.monotone_lo 1 s (Fin.zero_le _)
  have h₂ : D.hi 1 0 s ≤ D.hi 1 (Fin.last _) s := D.monotone_hi 1 s (Fin.zero_le _)
  exact twelfth_of_lt hS hL (sub_pos.2 hu) (sub_pos.2 hv) (by linarith) (by linarith) h

section Narrowed

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
  {J : ∀ i, IntSimplex (K' i) l} {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {R : ExtSimplex l → ℝ}
  {hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i} {hR : ExtSimplex.IsSmooth R} {hpos : ∀ s, 0 < R s}
  {i : Fin (k + (n + 1))}
  (hI : ∀ j s, ∃ c', (narrowIntervals p I hc hR hpos i).a c' s ≤ (J i).a j s ∧
    (J i).b j s ≤ (narrowIntervals p I hc hR hpos i).b c' s)
include hI

/-- Intervals within narrowed ones of a row are near the centre. -/
theorem abs_sub_centre_le_of_narrowed (hi : IsNarrowRow k n p i) {s : ExtSimplex l}
    (hc₀ : c s i ∈ Icc ((I i).a 0 s) ((I i).b (Fin.last _) s)) {v : ℝ}
    (hv : v ∈ Icc ((J i).a 0 s) ((J i).b (Fin.last _) s)) :
    |v - c s i| ≤ R s * ((I i).b (Fin.last _) s - (I i).a 0 s) := by
  obtain ⟨c₀, h₀, -⟩ := hI 0 s
  obtain ⟨c₁, -, h₁⟩ := hI (Fin.last _) s
  rw [(narrowIntervals_of_mem p _ _ _ _ hi c₀ s).1] at h₀
  rw [(narrowIntervals_of_mem p _ _ _ _ hi c₁ s).2] at h₁
  have := (I i).a_mono 0 c₀ (Fin.zero_le _) s
  have := (I i).b_mono c₁ _ (Fin.le_last _) s
  rw [abs_le]
  constructor <;> nlinarith [hv.1, hv.2, hc₀.1, hc₀.2, hpos s]

/-- Intervals within the narrowed ones lie within the given ones. -/
theorem ends_of_narrowed {s : ExtSimplex l}
    (hc₀ : IsNarrowRow k n p i → c s i ∈ Icc ((I i).a 0 s) ((I i).b (Fin.last _) s))
    (hR₁ : R s ≤ 1) :
    (I i).a 0 s ≤ (J i).a 0 s ∧ (J i).b (Fin.last _) s ≤ (I i).b (Fin.last _) s := by
  obtain ⟨c₀, h₀, -⟩ := hI 0 s
  obtain ⟨c₁, -, h₁⟩ := hI (Fin.last _) s
  have e₀ := (I i).a_mono 0 c₀ (Fin.zero_le _) s
  have e₁ := (I i).b_mono c₁ _ (Fin.le_last _) s
  by_cases hi : IsNarrowRow k n p i
  · rw [(narrowIntervals_of_mem p _ _ _ _ hi c₀ s).1] at h₀
    rw [(narrowIntervals_of_mem p _ _ _ _ hi c₁ s).2] at h₁
    obtain ⟨g₀, g₁⟩ := hc₀ hi
    constructor <;> nlinarith [hpos s]
  · rw [narrowIntervals_of_not_mem _ _ _ _ _ hi] at h₀ h₁
    exact ⟨e₀.trans h₀, h₁.trans e₁⟩

/-- A point as near the centre as leaves a size within the narrowed gap keeps this size from the
intervals within the narrowed ones. -/
theorem far_of_narrowed (hi : IsNarrowRow k n p i) {s : ExtSimplex l} {g a δ : ℝ}
    (hside : ∀ j, c s i + g ≤ (I i).a j s ∨ (I i).b j s + g ≤ c s i)
    (ha : |a - c s i| + δ ≤ R s * g) (j : Fin (K' i + 1)) :
    a + δ ≤ (J i).a j s ∨ (J i).b j s + δ ≤ a := by
  obtain ⟨c', h₀, h₁⟩ := hI j s
  rw [(narrowIntervals_of_mem p _ _ _ _ hi c' s).1] at h₀
  rw [(narrowIntervals_of_mem p _ _ _ _ hi c' s).2] at h₁
  rcases hside c' with e | e
  · left
    nlinarith [le_abs_self (a - c s i), mul_le_mul_of_nonneg_left e (hpos s).le]
  · right
    nlinarith [neg_abs_le (a - c s i), mul_le_mul_of_nonneg_left e (hpos s).le]

end Narrowed

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The magnification brings the length of the last time under a twelfth of its end
intervals**, as it is above that of the shrink. -/
theorem legMagnification_twelfth {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    12 * (legSetting r hfold hn hcharts).width.value z s ≤
        (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1) *
          (((reachedFamily r z).I (Fin.last (k + n))).b 0 s -
            ((reachedFamily r z).I (Fin.last (k + n))).a 0 s) ∧
      12 * (legSetting r hfold hn hcharts).width.value z s ≤
        (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1) *
          (((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s -
            ((reachedFamily r z).I (Fin.last (k + n))).a (Fin.last _) s) := by
  obtain ⟨-, hsh, -, -⟩ := legMagnification_spec r hfold hn hcharts hdown flat hflat z s.1
  have hS : 0 < (legWidth r hfold hn hcharts hdown).value z s := by
    simpa only [pointValue_val] using (legWidth_pos_contDiff r hfold hn hcharts hdown z).1 s.1
  obtain ⟨hw₀, hw₁⟩ := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).width_le s.1
  obtain ⟨hlt₀, -, hlt₁⟩ := (reachedProfile r hfold z).points_lt s
  rw [pointValue_val, pointValue_val] at hw₀ hw₁
  exact twelfth_of_shrinkFlattening_lt (reachedProfile r hfold z)
    (S := pointValue ((legWidth r hfold hn hcharts hdown).value z))
    (by rw [pointValue_val]; exact hS) (by rw [pointValue_val]; linarith) hsh

/-- The magnified size is twice above the length of the last time. -/
theorem two_mul_width_le {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    2 * (legSetting r hfold hn hcharts).width.value z s ≤
      (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1) *
        (legNear r hfold hn hcharts).value z s := by
  obtain ⟨-, -, h, -⟩ := legFlattening_spec r hfold hn hcharts
    (magnificationMargins r hfold hn hcharts hdown flat hflat)
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) z s.1
  rw [simplexPoint_val] at h
  exact h.le

/-- The magnification is steep on rows around the core. -/
theorem hasCoreChart_isRowSteep {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    HasCoreChart p (reachedFamily r z).toPBordSimplex (legCore (reachedFamily r z).I) s
      (IsRowSteep p ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s)
        ((legSetting r hfold hn hcharts).width.value z s)
        ((legRowSize r hfold hn hcharts).value z s)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1)) := by
  obtain ⟨-, h, -, -⟩ := legFlattening_spec r hfold hn hcharts
    (magnificationMargins r hfold hn hcharts hdown flat hflat)
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) z s.1
  rw [simplexPoint_val] at h
  exact HasCoreChart.mono h fun f _ _ hf ↦ hf.1

include hn in
/-- The window of a part lies in that of the family. -/
theorem last_window_subset {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {s : ExtSimplex L.unop.len} {a b : ℝ}
    (h : (reachedEnd r hfold z (Fin.last (k + n))).a 0 s ≤ a ∧
      b ≤ (reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s) :
    ((reachedFamily r z).I (Fin.last (k + n))).a 0 s ≤ a ∧
      b ≤ ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s := by
  obtain ⟨c, e₁, -⟩ := (hfold z).some.exists_level_squeezed hn (fun _ ↦ 1) 0 s
  obtain ⟨c', -, e₂⟩ := (hfold z).some.exists_level_squeezed hn (fun _ ↦ 1) (Fin.last _) s
  exact ⟨(((reachedFamily r z).I _).a_mono 0 c (Fin.zero_le _) s).trans (e₁.trans h.1),
    (h.2.trans e₂).trans (((reachedFamily r z).I _).b_mono c' _ (Fin.le_last _) s)⟩

omit flat hflat in
/-- Intervals within the narrowed ones give boxes in those squeezed. -/
theorem boxFamily_subset_reachedEnd {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (hends : ∀ i, axisDir k n ≤ i → ∀ s, (reachedEnd r hfold z i).a 0 s ≤ (J i).a 0 s ∧
      (J i).b (Fin.last _) s ≤ (reachedEnd r hfold z i).b (Fin.last _) s)
    (hI : ∀ i, i < axisDir k n → ∀ j s, ∃ c,
      (narrowIntervals p (reachedFamily r z).I (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).a c s ≤ (J i).a j s ∧
        (J i).b j s ≤ (narrowIntervals p (reachedFamily r z).I
          (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).b c s) :
    boxFamily J ⊆ boxFamily (reachedEnd r hfold z) := fun q hq i ↦ by
  rcases lt_or_ge i (axisDir k n) with hi | hi
  · have hil : i ≠ Fin.last (k + n) := (hi.trans_le (Fin.le_last _)).ne
    obtain ⟨o₁, o₂⟩ := ends_of_narrowed (J := J) (hI i hi) (s := q.2) (fun hr ↦ by
      obtain ⟨⟨e₁, e₂⟩, -⟩ := legCentre_gap r hfold hn hcharts hdown z q.2 hr.ne.2
      have := rowGapValue_pos r hfold hn hcharts z q.2
      have := ((reachedFamily r z).I i).lt 0 q.2
      have := ((reachedFamily r z).I i).lt (Fin.last _) q.2
      exact ⟨by linarith, by linarith⟩) (legRate_spec r hfold hn hcharts z q.2).1.2.le
    simp only [reachedEnd, squeezedEnd]
    rw [foldIntervals_of_ne _ _ _ hi.ne hil]
    exact ⟨o₁.trans_lt (hq i).1, (hq i).2.trans_le o₂⟩
  · exact ⟨(hends i hi q.2).1.trans_lt (hq i).1, (hq i).2.trans_le (hends i hi q.2).2⟩

variable (α : TwistAction k (n + 1) V)

/-- A part of the shrunk family by the move back into the family. -/
theorem unflattenMove_mem_iff_of_shrinkImage {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {M : Set (Total 0 (k + (n + 1)) L.unop.len)} {J : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (hM : ∀ x, x ∈ M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily J)
    (hbox : boxFamily J ⊆ boxFamily (reachedEnd r hfold z))
    (s : ExtSimplex L.unop.len) (y : Fin (k + (n + 1)) → ℝ) :
    ((0 : Fin 0 → ℝ), y, s) ∈ M ↔ (y, s) ∈ boxFamily J ∧ ((0 : Fin 0 → ℝ),
      unflattenMove (axisDir k n) (Fin.last (k + n))
        ((hfold z).some.shiftedLevel (legShift r hfold hn hcharts hdown flat hflat z))
        (legMagnification r hfold hn hcharts hdown flat hflat z) (y, s.1), s) ∈
          (reachedFamily r z).M := by
  rw [hM]
  show ((squeezedMove _ _ hn _ _ _).pullback ((0 : Fin 0 → ℝ), y, s) ∈ (reachedFamily r z).M ∧
    (y, s) ∈ boxFamily (reachedEnd r hfold z)) ∧ (y, s) ∈ boxFamily J ↔ _
  rw [pullback_flattenAmbient]
  simp only [unflatten, unflattenMove, Generation.vertexRamp_one, one_mul]
  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, hbox h.1⟩, h.1⟩⟩

omit α in
/-- Over the fold of such a part the fold of the family is near the centres. -/
theorem abs_fold_sub_centre {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
    (hτ : ∀ (s : ExtSimplex L.unop.len) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔
      (y, s) ∈ boxFamily τ.I ∧ ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n))
        ((hfold z).some.shiftedLevel (legShift r hfold hn hcharts hdown flat hflat z))
        (legMagnification r hfold hn hcharts hdown flat hflat z) (y, s.1), s) ∈
          (reachedFamily r z).M)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s))
    (hwin : ∀ s, (reachedEnd r hfold z (Fin.last (k + n))).a 0 s ≤
        (τ.I (Fin.last (k + n))).a 0 s ∧ (τ.I (Fin.last (k + n))).b (Fin.last _) s ≤
          (reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s)
    (s : ExtSimplex L.unop.len) (Y : ℝ) (hY : Y ∈ foldSet τ s) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) :
    |foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
        legCentre r hfold hn hcharts hdown z s i| ≤
        (legVariation r hfold hn hcharts).value z s ∧
      |foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
          legCentre r hfold hn hcharts hdown z s i| +
        (legRowSize r hfold hn hcharts).value z s ≤
        (legRate r hfold hn hcharts).value z s * (rowGapValue r hfold hn hcharts).value z s := by
  obtain ⟨a, ha⟩ := hY
  obtain ⟨-, hal, -⟩ := foldPoints_shifted hn (hcharts z)
    (isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z)
    (fun t ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 t.1).le)
    hτ hspan ha
  obtain ⟨h₁, h₂⟩ := τ.subset_box _ ha.1 (Fin.last (k + n))
  obtain ⟨h₃, h₄⟩ := hwin s
  dsimp only at h₁ h₂
  rw [hal] at h₁ h₂
  exact abs_axis_sub_inflection_le r hfold hn hcharts hdown z s
    (abs_sub_inflection_lt_legShift r hfold hn hcharts hdown flat hflat z s
      ⟨h₃.trans_lt h₁, h₂.trans_le h₄⟩).le hi

omit α in
/-- **The rows of such a part are within the size of its fold**, as they lie in the narrowed
intervals. -/
theorem abs_sub_fold_le_legNear {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
    (hτ : ∀ (s : ExtSimplex L.unop.len) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔
      (y, s) ∈ boxFamily τ.I ∧ ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n))
        ((hfold z).some.shiftedLevel (legShift r hfold hn hcharts hdown flat hflat z))
        (legMagnification r hfold hn hcharts hdown flat hflat z) (y, s.1), s) ∈
          (reachedFamily r z).M)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s))
    (hwin : ∀ s, (reachedEnd r hfold z (Fin.last (k + n))).a 0 s ≤
        (τ.I (Fin.last (k + n))).a 0 s ∧ (τ.I (Fin.last (k + n))).b (Fin.last _) s ≤
          (reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s)
    (hI : ∀ i, i < axisDir k n → ∀ j s, ∃ c,
      (narrowIntervals p (reachedFamily r z).I (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).a c s ≤ (τ.I i).a j s ∧
        (τ.I i).b j s ≤ (narrowIntervals p (reachedFamily r z).I
          (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).b c s)
    (s : ExtSimplex L.unop.len) (Y : ℝ) (hY : Y ∈ foldSet τ s) (i : Fin (k + (n + 1)))
    (hi : IsNarrowRow k n p i) {v : ℝ} (hv : v ∈ Icc ((τ.I i).a 0 s) ((τ.I i).b (Fin.last _) s)) :
    |v - foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i| ≤
      (legNear r hfold hn hcharts).value z s := by
  obtain ⟨⟨e₁, e₂⟩, -⟩ := legCentre_gap r hfold hn hcharts hdown z s hi.ne.2
  have := rowGapValue_pos r hfold hn hcharts z s
  have := ((reachedFamily r z).I i).lt 0 s
  have := ((reachedFamily r z).I i).lt (Fin.last _) s
  have h₁ := abs_sub_centre_le_of_narrowed (J := τ.I)
    (hI i (lt_of_le_of_ne (le_axisDir hi.ne.2) hi.ne.1)) hi ⟨by linarith, by linarith⟩ hv
  have h₂ := (abs_fold_sub_centre r hfold hn hcharts hdown flat hflat z hτ hspan hwin s Y hY
    hi.ne.2).1
  have := (legRate_spec r hfold hn hcharts z s).2.2.2.2.2 i hi
  refine (abs_sub_le _ (legCentre r hfold hn hcharts hdown z s i) _).trans ?_
  rw [abs_sub_comm (legCentre r hfold hn hcharts hdown z s i)]
  linarith

/-- **The cuts of the contraction across the axis of a new leg**: of a part of a flattened and
shrunk family with rows in the narrowed intervals, into its boxes squeezed again. -/
theorem hasAcrossCuts_shrinkImage {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
    (hcτ : HasMemberCharts τ p) (D : FoldStar τ)
    (hM : ∀ x, x ∈ τ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily τ.I)
    (hends : ∀ i, axisDir k n ≤ i → ∀ s, (reachedEnd r hfold z i).a 0 s ≤ (τ.I i).a 0 s ∧
      (τ.I i).b (Fin.last _) s ≤ (reachedEnd r hfold z i).b (Fin.last _) s)
    (hI : ∀ i, i < axisDir k n → ∀ j s, ∃ c,
      (narrowIntervals p (reachedFamily r z).I (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).a c s ≤ (τ.I i).a j s ∧
        (τ.I i).b j s ≤ (narrowIntervals p (reachedFamily r z).I
          (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).b c s)
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1) :
    HasAcrossCuts p τ T (foldIntervals D.toProfile D.isSmooth fun _ ↦ 1) := by
  have hΛ : ∀ s : ExtSimplex L.unop.len,
      0 ≤ legMagnification r hfold hn hcharts hdown flat hflat z s.1 := fun s ↦
    ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 s.1).le
  have hR := isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z
  have hbox := boxFamily_subset_reachedEnd r hfold hn hcharts hdown z hends hI
  have hτ := unflattenMove_mem_iff_of_shrinkImage r hfold hn hcharts hdown flat hflat α z hM hbox
  have hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s) :=
    fun s x hx ↦ ⟨(hends _ le_rfl s).1.trans hx.1.le, hx.2.le.trans (hends _ le_rfl s).2⟩
  refine hasAcrossCuts_shifted hn (hcharts z) hcτ (hfold z).some D hR hΛ hT hT01 hτ
    ((spanStart r hfold hn).value z) ((spanEnd r hfold hn).value z) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hspan (fun s ↦ ?_) (fun i hi hr j s ↦ ?_) ((legSetting r hfold hn hcharts).width.value z)
    ((legRowSize r hfold hn hcharts).value z) ((legEps r hfold hn hcharts).value z)
    ((legNear r hfold hn hcharts).value z) ((rowGapValue r hfold hn hcharts).value z)
    (fun s ↦ (legRate_spec r hfold hn hcharts z s).2.1)
    (fun s ↦ (gapMargins r hfold hn hcharts).allows_choice z s) (fun s ↦ ?_) (fun _ ↦ le_rfl)
    (fun s ↦ two_mul_width_le r hfold hn hcharts hdown flat hflat z s)
    (fun s ↦ legMagnification_twelfth r hfold hn hcharts hdown flat hflat z s)
    (fun s ↦ hasCoreChart_isRowSteep r hfold hn hcharts hdown flat hflat z s)
    (fun s ↦ (legNear_spec r hfold hn hcharts z s).2.2.1)
    (fun s Y hY i hi v hv ↦ ?_) fun s Y hY i hi j ↦ ?_
  · exact last_window_subset r hfold hn z (hends _ (Fin.le_last _) s)
  · simpa only [narrowIntervals_of_not_mem _ _ _ _ _ hr] using hI i hi j s
  · have := rowGapValue_pos r hfold hn hcharts z s
    show (rowGapValue r hfold hn hcharts).value z s / 4 ≤ _
    linarith
  · exact abs_sub_fold_le_legNear r hfold hn hcharts hdown flat hflat z hτ hspan
      (hends _ (Fin.le_last _)) hI s Y hY i hi (Ioo_subset_Icc_self hv)
  · exact far_of_narrowed (I := (reachedFamily r z).I) (J := τ.I)
      (hI i (lt_of_le_of_ne (le_axisDir hi.ne.2) hi.ne.1)) hi
      (legCentre_gap r hfold hn hcharts hdown z s hi.ne.2).2
      (abs_fold_sub_centre r hfold hn hcharts hdown flat hflat z hτ hspan
        (hends _ (Fin.le_last _)) s Y hY hi.ne.2).2 j

end TangleGeneral.Higher
