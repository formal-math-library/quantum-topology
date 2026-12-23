import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.LegNumbers
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkShift
import Canon.TangleGeneral.Higher.Proofs.Birth.SpanMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltCut

/-!
# The width and the magnification of a new leg

The families reached by the first map descend somewhere between their inner points.  So their
inflections are there, natural in the families, and a width about them is chosen over which the axis
varies within the variation left to it.  With this width the profiles have room to shrink, and the
magnification is chosen above the flattening of the shrink and above the multiple of the third
derivative which keeps the second derivatives of the shifted profiles in range.

## Main definitions

* `TangleGeneral.Higher.innerStart`, `innerEnd`, `legInflection`: points of the span.
* `TangleGeneral.Higher.legWidth`: the width.
* `TangleGeneral.Higher.legMagnification`: the magnification, with further margins closed upwards.

## Main results

* `TangleGeneral.Higher.isShrinkRoom_legWidth`: there is room to shrink.
* `TangleGeneral.Higher.abs_axis_sub_inflection_le`: the axis over the width is near the centre.
* `TangleGeneral.Higher.legMagnification_spec`: what the magnification gives.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- The flattening of the shrink depends only on the fold, its levels and the width. -/
theorem shrinkFlattening_congr {l m : ℕ} {q : Fin 2 → ℕ}
    {D : CobordismLow.MovingGrid (ExtSimplex l) q} {D' : CobordismLow.MovingGrid (ExtSimplex m) q}
    (C : StarProfile D) (C' : StarProfile D') {S : (Fin (l + 1) → ℝ) → ℝ}
    {S' : (Fin (m + 1) → ℝ) → ℝ} {s : ExtSimplex m} {t : ExtSimplex l}
    (hset : C'.foldSet s = C.foldSet t)
    (hprofile : ∀ Y ∈ C.foldSet t, C'.profile (Y, s) = C.profile (Y, t))
    (hgrid : ∀ j, D'.lo 1 j s = D.lo 1 j t ∧ D'.hi 1 j s = D.hi 1 j t) (hS : S' s.1 = S t.1) :
    shrinkFlattening (profileFunction C') S' (levelReach D') (pointValue C'.spanStart)
        (pointValue C'.spanEnd) (pointValue (D'.lo 1 0)) (pointValue (D'.hi 1 (Fin.last _))) s.1 =
      shrinkFlattening (profileFunction C) S (levelReach D) (pointValue C.spanStart)
        (pointValue C.spanEnd) (pointValue (D.lo 1 0)) (pointValue (D.hi 1 (Fin.last _))) t.1 := by
  have hlt := C.points_lt t
  have hle := (hlt.1.trans (hlt.2.1.trans hlt.2.2)).le
  have e₀ : C'.spanStart s = C.spanStart t := C.lowerPoint_eq C' hset hprofile hgrid _ _
  have e₁ : C'.spanEnd s = C.spanEnd t := C.upperPoint_eq C' hset hprofile hgrid _ _
  simp only [shrinkFlattening, levelReach, profileFunction, pointValue_val, simplexPoint_val,
    e₀, e₁, (hgrid 0).1, (hgrid (Fin.last _)).2, hS,
    hprofile _ (profile_span C (left_mem_Icc.2 hle)).1,
    hprofile _ (profile_span C (right_mem_Icc.2 hle)).1]

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))

/-- The profile about which a family is. -/
abbrev reachedProfile {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    StarProfile (lastTwoIntervals (reachedFamily r z).I) :=
  (hfold z).some.toProfile

/-- The fold, values and levels of the profiles pull back. -/
theorem reachedProfile_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (t : ExtSimplex L'.unop.len) :
    let C := reachedProfile r hfold z
    let C' := reachedProfile r hfold ((Z : SSet).map f z)
    let t' := ExtSimplex.map f.unop.toOrderHom t
    C'.foldSet t = C.foldSet t' ∧
      (∀ Y ∈ C.foldSet t', C'.profile (Y, t) = C.profile (Y, t')) ∧
      ∀ j, (lastTwoIntervals (reachedFamily r ((Z : SSet).map f z)).I).lo 1 j t =
          (lastTwoIntervals (reachedFamily r z).I).lo 1 j t' ∧
        (lastTwoIntervals (reachedFamily r ((Z : SSet).map f z)).I).hi 1 j t =
          (lastTwoIntervals (reachedFamily r z).I).hi 1 j t' := by
  intro C C' t'
  have hσ : reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  suffices H : ∀ (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L'.unop.len) (D : FoldStar σ.toPBordSimplex),
      σ = (reachedFamily r z).spatial f.unop.toOrderHom →
        D.toProfile.foldSet t = C.foldSet t' ∧
          (∀ Y ∈ C.foldSet t', D.toProfile.profile (Y, t) = C.profile (Y, t')) ∧
          ∀ j, (lastTwoIntervals σ.I).lo 1 j t =
              (lastTwoIntervals (reachedFamily r z).I).lo 1 j t' ∧
            (lastTwoIntervals σ.I).hi 1 j t =
              (lastTwoIntervals (reachedFamily r z).I).hi 1 j t' from
    H _ (hfold _).some hσ
  intro σ D e
  subst e
  obtain ⟨h₁, h₂⟩ := FoldStar.fold_eq
    (σ := ((reachedFamily r z).spatial f.unop.toOrderHom).toPBordSimplex)
    ((hfold z).some.spatial f.unop.toOrderHom) D t
  exact ⟨h₁, h₂, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The start of the straight part. -/
def innerStart : NaturalFunction (Z : SSet) where
  value _ z := (reachedProfile r hfold z).straightStart
  value_map _ _ f z s := by
    obtain ⟨h₁, h₂, h₃⟩ := reachedProfile_map r hfold f z s
    exact StarProfile.lowerPoint_eq _ _ h₁ h₂ h₃ _ _

/-- The end of the straight part. -/
def innerEnd : NaturalFunction (Z : SSet) where
  value _ z := (reachedProfile r hfold z).straightEnd
  value_map _ _ f z s := by
    obtain ⟨h₁, h₂, h₃⟩ := reachedProfile_map r hfold f z s
    exact StarProfile.upperPoint_eq _ _ h₁ h₂ h₃ _ _

variable (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)

include hn in
/-- The squeezed span is that of the profile and holds the straight part. -/
theorem span_eq ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    (spanStart r hfold hn).value z s = (reachedProfile r hfold z).spanStart s ∧
      (spanEnd r hfold hn).value z s = (reachedProfile r hfold z).spanEnd s ∧
      (spanStart r hfold hn).value z s < (innerStart r hfold).value z s ∧
      (innerEnd r hfold).value z s < (spanEnd r hfold hn).value z s := by
  obtain ⟨e₁, e₂⟩ := foldIntervals_one_span (reachedProfile r hfold z) (hfold z).some.isSmooth hn s
  obtain ⟨h₁, -, h₃⟩ := (reachedProfile r hfold z).points_lt s
  exact ⟨e₁, e₂, lt_of_eq_of_lt e₁ h₁, lt_of_lt_of_eq h₃ e₂.symm⟩

include hn in
/-- The straight part lies in the fold. -/
theorem inner_subset_foldSet ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s) ⊆
      foldSet (reachedFamily r z).toPBordSimplex s :=
  (Icc_subset_Icc (span_eq r hfold hn z s).2.2.1.le (span_eq r hfold hn z s).2.2.2.le).trans
    (span_subset_foldSet r hfold hn z s)

variable (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
  ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
    deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)

include hn hcharts hdown

/-- The profile descends there, and so its second derivative changes the sign. -/
theorem reachedProfile_descends ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ (reachedProfile r hfold z).profile (W, s)) Y < 0 := by
  obtain ⟨Y, hY, hd⟩ := hdown z s
  exact ⟨Y, hY, ((hfold z).some.foldValue_eventuallyEq hn (hcharts z)
    (inner_subset_foldSet r hfold hn z s hY)).deriv_eq ▸ hd⟩

/-- **The inflection is in the straight part** and is that of the family. -/
theorem inflection_spec ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    let C := reachedProfile r hfold z
    foldInflection (reachedFamily r z).toPBordSimplex s =
        spanInflection (profileFunction C) s.1 ∧
      spanInflection (profileFunction C) s.1 ∈
        Ioo ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s) ∧
      IsFoldInflection (reachedFamily r z).toPBordSimplex s
        (spanInflection (profileFunction C) s.1) := by
  intro C
  have h := (isTiltRoom_starProfile C (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b).toIsRisingSpan
  obtain ⟨Y, hY, hd⟩ := reachedProfile_descends r hfold hn hcharts hdown z s
  have hg : ∀ W, profileFunction C (W, s.1) = C.profile (W, s) := fun W ↦ by
    simp [profileFunction, simplexPoint_val]
  have hd' : deriv (fun W ↦ profileFunction C (W, s.1)) Y < 0 := by
    simpa only [hg] using hd
  obtain ⟨hmem, hzero⟩ := h.spanInflection_spec (w := s.1)
    ⟨not_le.1 fun e ↦ ((h.deriv_le_of_ge e ((pointValue_val C.straightStart s).trans_le hY.1)).trans
        hd'.le).not_gt (h.rise_left s.1),
      not_le.1 fun e ↦ ((h.deriv_le_of_le e
        (hY.2.trans_eq (pointValue_val C.straightEnd s).symm)).trans
        hd'.le).not_gt (h.rise_right s.1)⟩
  rw [pointValue_val, pointValue_val] at hmem
  have hfd := inner_subset_foldSet r hfold hn z s (Ioo_subset_Icc_self hmem)
  have hi : IsFoldInflection (reachedFamily r z).toPBordSimplex s
      (spanInflection (profileFunction C) s.1) :=
    ⟨hfd, (((hfold z).some.foldValue_eventuallyEq hn (hcharts z) hfd).iteratedDeriv_eq 2).trans
      (by simpa only [hg] using hzero)⟩
  exact ⟨(hcharts z).foldInflection_eq hn hi, hmem, hi⟩

/-- The inflection of the values at the fold. -/
def legInflection : NaturalFunction (Z : SSet) where
  value _ z := ⟨foldInflection (reachedFamily r z).toPBordSimplex,
    ((hcharts z).isSmooth_foldInflection hn fun s ↦
      ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩).continuous⟩
  value_map _ _ f z s := by
    have hσ : reachedFamily r ((Z : SSet).map f z) =
        (reachedFamily r z).spatial f.unop.toOrderHom :=
      ConcreteCategory.congr_hom (r.naturality f) z
    exact foldInflection_map (σ := (reachedFamily r z).toPBordSimplex)
      (f := f.unop.toOrderHom) (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl) s

/-- The margins of the width. -/
def legWidthMargins : SmoothMargins (Z : SSet) ℝ :=
  (legSetting r hfold hn hcharts).widthMargins (innerStart r hfold) (innerEnd r hfold) hn
    (inner_subset_foldSet r hfold hn) (legInflection r hfold hn hcharts hdown)
    (legVariation r hfold hn hcharts)
    (fun _ z s ↦ by
      obtain ⟨e, hmem, -⟩ := inflection_spec r hfold hn hcharts hdown z s
      show foldInflection _ s ∈ _
      rw [e]
      exact hmem)
    fun _ z s ↦ (legRate_spec r hfold hn hcharts z s).2.2.1

/-- **The width.** -/
def legWidth : NaturalFunction (Z : SSet) :=
  NaturalFunction.choice (legWidthMargins r hfold hn hcharts hdown)

/-- It is positive and moves smoothly at all vectors. -/
theorem legWidth_pos_contDiff {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    (∀ w, 0 < pointValue ((legWidth r hfold hn hcharts hdown).value z) w) ∧
      ContDiff ℝ ∞ (pointValue ((legWidth r hfold hn hcharts hdown).value z)) :=
  ⟨fun w ↦ ((legWidthMargins r hfold hn hcharts hdown).allows_choice z (simplexPoint w)).1,
    contDiff_pointValue ((legWidthMargins r hfold hn hcharts hdown).isSmooth_choice z)⟩

omit hn hcharts hdown in
/-- A raw inflection is that at the point of the simplex. -/
theorem spanInflection_simplexPoint {l : ℕ} {K : Fin 2 → ℕ}
    {D : CobordismLow.MovingGrid (ExtSimplex l) K} (C : StarProfile D) (w : Fin (l + 1) → ℝ) :
    spanInflection (profileFunction C) w =
      spanInflection (profileFunction C) (simplexPoint w).1 := by
  simp [spanInflection, profileFunction, simplexPoint_val]

/-- The gap under the critical values for the width. -/
def legGap {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) : (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  shrinkGap (profileFunction (reachedProfile r hfold z))
    (pointValue ((legWidth r hfold hn hcharts hdown).value z))

/-- **There is room to shrink** by the width and the gap. -/
theorem isShrinkRoom_legWidth {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    IsShrinkRoom (profileFunction (reachedProfile r hfold z))
      (pointValue (reachedProfile r hfold z).straightStart)
      (pointValue (reachedProfile r hfold z).straightEnd)
      (pointValue ((legWidth r hfold hn hcharts hdown).value z))
      (levelReach (lastTwoIntervals (reachedFamily r z).I))
      (legGap r hfold hn hcharts hdown z) := by
  set C := reachedProfile r hfold z
  have hI := (reachedFamily r z).I (Fin.last (k + n))
  have h := (isTiltRoom_starProfile C (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b).toIsRisingSpan
  obtain ⟨hS, hS'⟩ := legWidth_pos_contDiff r hfold hn hcharts hdown z
  have hdesc := reachedProfile_descends r hfold hn hcharts hdown z
  have hw : ∀ w, iteratedDeriv 2 (fun X ↦ profileFunction C (X, w))
      (pointValue C.straightStart w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ profileFunction C (X, w)) (pointValue C.straightEnd w) :=
    fun w ↦ by
      obtain ⟨Y, hY, hd⟩ := hdesc (simplexPoint w)
      exact ⟨not_le.1 fun e ↦ ((h.deriv_le_of_ge e hY.1).trans hd.le).not_gt (h.rise_left w),
        not_le.1 fun e ↦ ((h.deriv_le_of_le e hY.2).trans hd.le).not_gt (h.rise_right w)⟩
  have hi : ∀ w, IsInflectedProfile (fun X ↦ profileFunction C (X, w))
      (spanInflection (profileFunction C) w) := fun w ↦
    ⟨(h.contDiff_slice w).of_le (WithTop.coe_le_coe.2 le_top), fun X ↦ h.third X w, by
      simpa [iteratedDeriv_eq_iterate] using (h.spanInflection_spec (hw w)).2⟩
  have hc : ∀ w, deriv (fun X ↦ profileFunction C (X, w))
      (spanInflection (profileFunction C) w) < 0 := fun w ↦ by
    obtain ⟨Y, -, hd⟩ := hdesc (simplexPoint w)
    exact ((hi w).deriv_le Y).trans_lt hd
  refine isShrinkRoom_starProfile C _ _ (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b hdesc hS'
    (contDiff_shrinkGap h.smooth
      (contDiff_iff_contDiffAt.2 fun w ↦ h.contDiffAt_spanInflection (hw w)) hi hc hS' hS)
    hS (fun w ↦ shrinkGap_pos (hi w) (hc w) (hS w)) (fun w ↦ ?_)
    fun w X hX ↦ shrinkGap_le (hi w) (hc w) (hS w) hX
  obtain ⟨-, h₁, h₂, -⟩ :=
    (legWidthMargins r hfold hn hcharts hdown).allows_choice z (simplexPoint w)
  rw [spanInflection_simplexPoint C w,
    ← (inflection_spec r hfold hn hcharts hdown z (simplexPoint w)).1]
  exact ⟨le_of_lt h₁, le_of_lt h₂⟩

/-- The centre of the rows: the point of the fold at the inflection. -/
def legCentre {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    Fin (k + (n + 1)) → ℝ :=
  foldPoint (reachedFamily r z).toPBordSimplex
    ((legInflection r hfold hn hcharts hdown).value z s, s)

/-- **Over the width the axis and the size to keep are within the narrowed gap** of the centre. -/
theorem abs_axis_sub_inflection_le ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) {Y : ℝ}
    (hY : |Y - (legInflection r hfold hn hcharts hdown).value z s| ≤
      (legWidth r hfold hn hcharts hdown).value z s)
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) :
    |foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
        legCentre r hfold hn hcharts hdown z s i| ≤
        (legVariation r hfold hn hcharts).value z s ∧
      |foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
          legCentre r hfold hn hcharts hdown z s i| +
        (legRowSize r hfold hn hcharts).value z s ≤
        (legRate r hfold hn hcharts).value z s * (rowGapValue r hfold hn hcharts).value z s := by
  set x := (legInflection r hfold hn hcharts hdown).value z s
  set W := (legWidth r hfold hn hcharts hdown).value z s
  have h : IsAxisWidth (reachedFamily r z).toPBordSimplex ((innerStart r hfold).value z)
      ((innerEnd r hfold).value z) ((legInflection r hfold hn hcharts hdown).value z)
      ((legVariation r hfold hn hcharts).value z) s W :=
    (legWidthMargins r hfold hn hcharts hdown).allows_choice z s
  obtain ⟨-, -, hv, hle, -, -⟩ := legRate_spec r hfold hn hcharts z s
  have hW : 0 < W := h.1
  rw [abs_le] at hY
  have key := h.abs_foldPoint_sub_mul_le hn (hcharts z) (inner_subset_foldSet r hfold hn z)
    (Y := x) (Z := Y) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hi
  have : |foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
      legCentre r hfold hn hcharts hdown z s i| ≤ (legVariation r hfold hn hcharts).value z s :=
    le_of_mul_le_mul_right (key.trans (mul_le_mul_of_nonneg_left (abs_le.2 hY) hv.le)) hW
  exact ⟨this, by linarith⟩

/-- The bound of the third derivative of the shrink: that of the cubic. -/
def legThird : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ 24 * levelReach (lastTwoIntervals (reachedFamily r z).I) s.1 /
      (legWidth r hfold hn hcharts hdown).value z s ^ 3, by
    refine (continuous_const.mul ((isShrinkRoom_legWidth r hfold hn hcharts hdown z
      ).contDiff_reach.continuous.comp continuous_subtype_val)).div
      (((legWidth r hfold hn hcharts hdown).value z).continuous.pow 3) fun s ↦ ?_
    exact pow_ne_zero 3 ((legWidthMargins r hfold hn hcharts hdown).allows_choice z s).1.ne'⟩
  value_map _ _ f z s := by
    simp only [ContinuousMap.coe_mk, levelReach, pointValue_val,
      (reachedProfile_map r hfold f z s).2.2,
      NaturalFunction.value_map]

/-- The flattening of the shrink at all vectors. -/
def legShrinkAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  shrinkFlattening (profileFunction (reachedProfile r hfold z))
    (pointValue ((legWidth r hfold hn hcharts hdown).value z))
    (levelReach (lastTwoIntervals (reachedFamily r z).I))
    (pointValue (reachedProfile r hfold z).spanStart)
    (pointValue (reachedProfile r hfold z).spanEnd)
    (pointValue ((lastTwoIntervals (reachedFamily r z).I).lo 1 0))
    (pointValue ((lastTwoIntervals (reachedFamily r z).I).hi 1 (Fin.last _)))

/-- It is continuous on the simplex. -/
theorem continuous_legShrinkAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    Continuous fun s : ExtSimplex L.unop.len ↦ legShrinkAt r hfold hn hcharts hdown z s.1 := by
  have hT := isTiltRoom_starProfile (reachedProfile r hfold z) (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b
  obtain ⟨hS, hS'⟩ := legWidth_pos_contDiff r hfold hn hcharts hdown z
  have hD := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).contDiff_reach
  exact (contDiff_shrinkFlattening hT hS' hS hD).continuous.comp continuous_subtype_val

/-- It is natural. -/
theorem legShrinkAt_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legShrinkAt r hfold hn hcharts hdown ((Z : SSet).map f z) s.1 =
      legShrinkAt r hfold hn hcharts hdown z (ExtSimplex.map f.unop.toOrderHom s).1 := by
  obtain ⟨h₁, h₂, h₃⟩ := reachedProfile_map r hfold f z s
  exact shrinkFlattening_congr (reachedProfile r hfold z)
    (reachedProfile r hfold ((Z : SSet).map f z)) h₁ h₂ h₃ (by
      rw [pointValue_val, pointValue_val]
      exact NaturalFunction.value_map _ f z s)

/-- The flattening of the shrink. -/
def legShrink : NaturalFunction (Z : SSet) where
  value _ z := ⟨_, continuous_legShrinkAt r hfold hn hcharts hdown z⟩
  value_map _ _ f z s := legShrinkAt_map r hfold hn hcharts hdown f z s

variable (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- The margins asked by the shrink, with further ones. -/
def magnificationMargins : SmoothMargins (Z : SSet) ℝ :=
  (((legSetting r hfold hn hcharts).thirdMargins (spanStart r hfold hn) (spanEnd r hfold hn) hn
      (fun _ z ↦ span_subset_foldSet r hfold hn z) (legThird r hfold hn hcharts hdown)
      (fun _ z ↦ spanStart_le_spanEnd r hfold hn z)
      fun _ _ f z t ↦ by
        show ((reachedFamily r ((Z : SSet).map f z)).I _).a 0 t = _
        rw [show reachedFamily r ((Z : SSet).map f z) =
          (reachedFamily r z).spatial f.unop.toOrderHom from
            ConcreteCategory.congr_hom (r.naturality f) z]
        rfl).andAbove
    (aboveMargins (legShrink r hfold hn hcharts hdown))
    (fun _ z s ↦ isUpperSet_isThirdMultiple hn (hcharts z) (span_subset_foldSet r hfold hn z))
    fun _ z s ↦ isUpperSet_aboveMargins _ z s).andAbove flat
      (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) hflat

/-- **The magnification**, read at all vectors: the flattening with the margins of the shrink. -/
def legMagnification {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  legFlattening r hfold hn hcharts (magnificationMargins r hfold hn hcharts hdown flat hflat)
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) z

/-- **What the magnification gives**, beside what each flattening gives: it is above that of the
shrink, its multiples of the third derivative over the span are above that of the cubic, and it
has the further margins. -/
theorem legMagnification_spec {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) :
    let C := reachedProfile r hfold z
    let D := lastTwoIntervals (reachedFamily r z).I
    let W := pointValue ((legWidth r hfold hn hcharts hdown).value z)
    let Λ := legMagnification r hfold hn hcharts hdown flat hflat z y
    0 < Λ ∧
      shrinkFlattening (profileFunction C) W (levelReach D) (pointValue C.spanStart)
          (pointValue C.spanEnd) (pointValue (D.lo 1 0)) (pointValue (D.hi 1 (Fin.last _))) y < Λ ∧
      (∀ X ∈ Icc (pointValue C.spanStart y) (pointValue C.spanEnd y),
        ∀ Y ∈ uIcc (spanInflection (profileFunction C) y) X,
          24 * levelReach D y / W y ^ 3 ≤
            Λ * iteratedDeriv 3 (fun Z ↦ profileFunction C (Z, y)) Y) ∧
      flat.Allows z (simplexPoint y) Λ := by
  intro C D W Λ
  set s := simplexPoint y with hs
  obtain ⟨hΛ, -, -, ⟨h₃, hsh⟩, hf⟩ := legFlattening_spec r hfold hn hcharts
    (magnificationMargins r hfold hn hcharts hdown flat hflat)
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) z y
  refine ⟨hΛ, ?_, fun X hX Y hY ↦ ?_, hf⟩
  · refine lt_of_eq_of_lt ?_ (show (legShrink r hfold hn hcharts hdown).value z s < Λ from hsh)
    simp [legShrink, legShrinkAt, shrinkFlattening, levelReach, profileFunction, pointValue,
      simplexPoint_val,
      C, D, W, hs]
  · obtain ⟨e₁, e₂, -, -⟩ := span_eq r hfold hn z s
    obtain ⟨-, hx, -⟩ := inflection_spec r hfold hn hcharts hdown z s
    rw [hs, ← spanInflection_simplexPoint] at hx
    have hlt := C.points_lt s
    have hYs : Y ∈ Icc (C.spanStart s) (C.spanEnd s) :=
      uIcc_subset_Icc ⟨(hlt.1.trans hx.1).le, (hx.2.trans hlt.2.2).le⟩ hX hY
    have hYs' := hYs
    rw [← e₁, ← e₂] at hYs'
    refine le_of_eq_of_le ?_ (le_trans (h₃.2 Y hYs').le (le_of_eq ?_))
    · simp [legThird, levelReach, pointValue, simplexPoint_val, D, W]
    · congr 1
      exact ((hfold z).some.foldValue_eventuallyEq hn (hcharts z)
        (span_subset_foldSet r hfold hn z s hYs')).iteratedDeriv_eq 3

end TangleGeneral.Higher
