import Canon.TangleGeneral.Higher.Proofs.Birth.AxisBound
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage

/-!
# The magnifications flat enough for contracting a new leg along its axis

Shrunk at full magnification a profile is the cubic of the width over the fold, whose second
derivative is there at most twenty-four reaches over the square of the width, whatever the
magnification.  Magnifications which divide all second derivatives of this size into those allowed
along the squeezed span by the marks of the first families form margins, closed upwards.  With
them the flattened and shrunk members have this bound along their axes.

## Main definitions

* `TangleGeneral.Higher.legAxisBound`: the bound.
* `TangleGeneral.Higher.legAxisMargins`: the margins.

## Main results

* `TangleGeneral.Higher.hasAxisBound_flattenSqueezed`: bounds of flattened members.
* `TangleGeneral.Higher.isUpperSet_legAxisMargins`: they are closed upwards.
* `TangleGeneral.Higher.hasAxisBound_shrinkImage`: **the shrunk members have the bound.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral (spanInflection)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **At the whole shift of the shrink the profile is the cubic**, with its second derivative. -/
theorem FoldStar.deriv_deriv_shiftedProfile_shrinkShift {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C : FoldStar σ)
    {S δ Λ : (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l} (hΛ : Λ s.1 ≠ 0) (Y : ℝ) :
    deriv (deriv (C.shiftedProfile (shrinkShift C.toProfile S δ Λ) (Λ s.1) s)) Y =
      24 * levelReach (lastTwoIntervals σ.I) s.1 / S s.1 ^ 3 *
        (Y - spanInflection (profileFunction C.toProfile) s.1) := by
  rw [C.shiftedProfile_shrinkShift, div_self hΛ]
  simp only [shrunkStarProfile, shrunkProfile, shrinkEnd, sub_self, zero_mul, one_mul, zero_add]
  exact deriv_deriv_steepCubic _ _ _ _ _ Y

section Flattened

variable {k n l j : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hc : HasMemberCharts σ.toPBordSimplex p)
  {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

include hn hc in
/-- **Flattened members have a bound along their axes** which bounds the second derivative of the
moved profile over the fold and whose second derivatives divided by one more than the
magnification are allowed there. -/
theorem hasAxisBound_flattenSqueezed {s : ExtSimplex l} {b : ℝ}
    (hb : ∀ Y ∈ foldSet (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex s,
      |deriv (deriv (C.shiftedProfile e (Λ s.1) s)) Y| ≤ b ∧ ∀ a, |a| ≤ b →
        ((s, Y), a / (1 + Λ s.1)) ∈ axisValueSet p (IsPairClass g j) σ.toPBordSimplex
          (pointMark σ)) :
    HasAxisBound p (IsPairClass g j)
      (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s b := by
  obtain ⟨dom₀, φ₀, F₀, sh₀, hch⟩ := hc s
  have hnew := isBirthChart_flattenSqueezed σ C hn hc hΛ h0 hR s hch
  refine ⟨_, _, _, _, hnew, fun Y hY ↦ ?_⟩
  obtain ⟨hsecond, hallow⟩ := hb Y ⟨_, (mem_foldPoints_iff hn hnew).2 ⟨hY, rfl⟩⟩
  have hprof : axisRestriction (fun y ↦ flattenedHeight p (Λ s.1)
      (C.shiftedProfile e (Λ s.1) s) F₀ (y, pointParam)) p = C.shiftedProfile e (Λ s.1) s :=
    axisRestriction_shiftedHeight
  refine ⟨hprof.symm ▸ hsecond, fun z hz a ha ↦ ?_⟩
  obtain ⟨z₀, B, hz₀, hmark, hB, hkeep, hV⟩ :=
    exists_pushed_label_flattenSqueezed σ C hn hc hΛ h0 hR s hch hY.1 hz
  have hd := hch.hasAxisValueAt_of_mem_axisValueSet hn hc hY.1 (hallow a ha) hz₀
  have hC2 : ContDiff ℝ 2 fun y ↦ F₀ (y, pointParam) :=
    (hch.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  rw [hmark]
  refine hd.of_pushed hB hkeep hV (by linarith [h0 s.1] : 0 < 1 + Λ s.1) (fun u v ↦ ?_)
    fun c hc ↦ ?_
  · rw [hprof, show (fun y ↦ flattenedHeight p (Λ s.1) (C.shiftedProfile e (Λ s.1) s) F₀
        (y, pointParam)) = shiftedHeight (fun y ↦ F₀ (y, pointParam)) p (Λ s.1)
          (C.shiftedProfile e (Λ s.1) s) from rfl,
      hessian_shiftedHeight hC2 ((hR.contDiff_shiftedProfile (Λ s.1) s).of_le
        (WithTop.coe_le_coe.2 le_top)), Pi.single_eq_same]
    field_simp [(by linarith [h0 s.1] : 1 + Λ s.1 ≠ 0)]
    ring
  · rw [hprof]
    exact mul_pos (pos_of_mul_pos_left hc ((hch.isAxisFunction _).third Y).le)
      (hR.third s _ ⟨h0 _, le_rfl⟩ Y)

end Flattened

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)

/-- **The bound of the second derivative of the shrunk profile**: that of the cubic at the
width. -/
def legAxisBound : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ 24 * levelReach (lastTwoIntervals (reachedFamily r z).I) s.1 /
      (legWidth r hfold hn hcharts hdown).value z s ^ 2, by
    refine (continuous_const.mul ((isShrinkRoom_legWidth r hfold hn hcharts hdown z
      ).contDiff_reach.continuous.comp continuous_subtype_val)).div
      (((legWidth r hfold hn hcharts hdown).value z).continuous.pow 2) fun s ↦ ?_
    exact pow_ne_zero 2 ((legWidthMargins r hfold hn hcharts hdown).allows_choice z s).1.ne'⟩
  value_map _ _ f z s := by
    simp only [ContinuousMap.coe_mk, levelReach, pointValue_val,
      (reachedProfile_map r hfold f z s).2.2,
      NaturalFunction.value_map]

variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers (reachedFamily r z) s) dom φ F)

/-- **The magnifications flat enough for contracting along the axis**: those which divide the
second derivatives up to the bound into those allowed along the span. -/
def legAxisMargins : SmoothMargins (Z : SSet) ℝ :=
  (legSetting r hfold hn hcharts).dataMargins hQ (fun _ z ↦ pointMark (reachedFamily r z))
    (fun _ _ ↦ continuous_pointMark _)
    (fun L L' f x ↦ by
      show ∀ (z : (reachedFamily r ((Z : SSet).map f x)).M) (z' : (reachedFamily r x).M),
        z'.1 = Total.map f.unop.toOrderHom z.1 →
          pointMark (reachedFamily r ((Z : SSet).map f x)) z =
            pointMark (reachedFamily r x) z'
      rw [show reachedFamily r ((Z : SSet).map f x) =
        (reachedFamily r x).spatial f.unop.toOrderHom from
          ConcreteCategory.congr_hom (r.naturality f) x]
      exact fun z z' ↦ pointMark_spatial _ z z')
    (fun _ z s Y hY ↦ mem_axisValueSet_pointMark_zero hn (hform z s)
      (span_subset_foldSet r hfold hn z s
        (uIcc_of_le (spanStart_le_spanEnd r hfold hn z s) ▸ hY)))
    (legAxisBound r hfold hn hcharts hdown)

/-- They are closed upwards. -/
theorem isUpperSet_legAxisMargins {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (legAxisMargins r hfold hn hcharts hdown hQ hform).Allows z s Λ} :=
  fun _ _ hle h ↦ IsFlatEnough.mono h hle

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  (hformP : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j) (simplexMembers (reachedFamily r z) s) dom φ F)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The flattened and shrunk members have the bound**, where the magnification is flat enough. -/
theorem hasAxisBound_shrinkImage
    (hle : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s Λ, flat.Allows z s Λ →
      (legAxisMargins r hfold hn hcharts hdown (isOpenCondition_isPairClass g j)
        hformP).Allows z s Λ)
    {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    HasAxisBound p (IsPairClass g j)
      (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n) (fun _ ↦ 1) z) s
      ((legAxisBound r hfold hn hcharts hdown).value z s) := by
  obtain ⟨-, -, -, hall⟩ := legMagnification_spec r hfold hn hcharts hdown flat hflat z s.1
  rw [simplexPoint_val] at hall
  let W := (legWidth r hfold hn hcharts hdown).value z s
  let D := levelReach (lastTwoIntervals (reachedFamily r z).I) s.1
  have hW : 0 < W := ((legWidthMargins r hfold hn hcharts hdown).allows_choice z s).1
  have hD : 0 < D := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).reach_pos s.1
  refine hasAxisBound_flattenSqueezed _ _ hn _ _ _ _ fun Y hY ↦ ?_
  have hnear : |Y - (legInflection r hfold hn hcharts hdown).value z s| < W :=
    abs_sub_inflection_lt_shrinkStage hn r hfold hcharts hdown flat hflat z hY
  have hspan := (foldValue_flattenSqueezed _ _ hn _ _ _ _ hY).1
  simp only [Generation.vertexRamp_one, one_mul]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · erw [FoldStar.deriv_deriv_shiftedProfile_shrinkShift _
      (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z |>.2 s.1).ne']
    rw [← (inflection_spec r hfold hn hcharts hdown z s).1, pointValue_val, abs_mul,
      abs_of_pos (by positivity : 0 < 24 * D / W ^ 3)]
    refine (mul_le_mul_of_nonneg_left hnear.le (by positivity)).trans (le_of_eq ?_)
    show 24 * D / W ^ 3 * W = 24 * D / W ^ 2
    field_simp
  · change |a| ≤ 24 * D / W ^ 2 at ha
    have hb₀ : 0 < 24 * D / W ^ 2 := by positivity
    have hu : a / (24 * D / W ^ 2) ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rwa [abs_div, abs_of_pos hb₀, div_le_one hb₀]
    have h := (hle z s _ hall).2 Y (Icc_subset_uIcc (Ioo_subset_Icc_self hspan)) _ hu
    rwa [show (legAxisBound r hfold hn hcharts hdown).value z s = 24 * D / W ^ 2 from rfl,
      div_mul_cancel₀ _ hb₀.ne'] at h

end TangleGeneral.Higher
