import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegPoints
import Canon.TangleGeneral.Higher.Proofs.Birth.ProfileDrop
import Canon.TangleGeneral.Higher.Proofs.Birth.ProfileShrink
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.WindowExtension

/-!
# The margins of the shrink of a span

For families with charts of their members and spans of the axis inside the folds, the widths about
a point of the span over which the axis varies less than a bound and the multiples of the third
derivative of the value at the fold above a bound on the span are margins, so they can be chosen
for all families at once.  The gap below the distances of the critical values from the value at
the inflection and the flattening which gives the shrink room between two levels are formulas.

## Main definitions

* `TangleGeneral.Higher.IsAxisWidth`, `IsThirdMultiple`: the widths and the multiples.
* `TangleGeneral.Higher.SteepSetting.widthMargins`, `thirdMargins`: as margins.
* `TangleGeneral.Higher.shrinkGap g S`: the gap.
* `TangleGeneral.Higher.shrinkFlattening g S D A B bot top`: the flattening.

## Main results

* `TangleGeneral.Higher.IsAxisWidth.abs_foldPoint_sub_mul_le`: the axis over a width.
* `TangleGeneral.Higher.shrinkGap_le`: the gap is not above the distances.
* `TangleGeneral.Higher.IsShrinkRoom.abs_rise_le_flattening`: **the room.**
-/

open CategoryTheory Opposite Set Filter HigherBord
open TangleGeneral (spanInflection)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

namespace HasMemberCharts

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p) {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2)
include hn hc hz

/-- The derivatives of the value at the fold are continuous in point and parameter. -/
theorem continuousAt_iteratedDeriv_foldValue (i : ℕ) :
    ContinuousAt (fun w : ℝ × ExtSimplex l ↦
      iteratedDeriv i (fun Y ↦ foldValue σ (Y, w.2)) w.1) z := by
  obtain ⟨g, hg, -, hev, -⟩ := hc.exists_profile hn hz
  have hcont : Continuous fun w : ℝ × ExtSimplex l ↦
      iteratedDeriv i (fun Y ↦ g (Y, w.2.1)) w.1 :=
    (contDiff_iteratedDeriv_slice hg i).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine hcont.continuousAt.congr ?_
  filter_upwards [hev.eventually_nhds] with w hw
  have hslice := (Continuous.prodMk_left w.2).continuousAt.eventually
    (show ∀ᶠ v in 𝓝 (w.1, w.2), _ from hw)
  exact (Filter.EventuallyEq.iteratedDeriv_eq i (hslice.mono fun Y hY ↦ hY.2)).symm

/-- Its third derivative is positive. -/
theorem iteratedDeriv_three_foldValue_pos :
    0 < iteratedDeriv 3 (fun Y ↦ foldValue σ (Y, z.2)) z.1 := by
  obtain ⟨g, -, h₃, hev, -⟩ := hc.exists_profile hn hz
  rw [Filter.EventuallyEq.iteratedDeriv_eq (g := fun Y ↦ g (Y, z.2.1)) 3
    (((Continuous.prodMk_left z.2).continuousAt.eventually
      (show ∀ᶠ v in 𝓝 (z.1, z.2), _ from hev)).mono fun Y hY ↦ hY.2)]
  exact h₃ _ _

/-- The coordinates of the point of the fold have derivatives, which are continuous. -/
theorem differentiableAt_foldPoint (r : Fin (k + (n + 1))) :
    DifferentiableAt ℝ (fun Y ↦ foldPoint σ (Y, z.2) r) z.1 ∧
      ContinuousAt (fun w : ℝ × ExtSimplex l ↦ deriv (fun Y ↦ foldPoint σ (Y, w.2) r) w.1) z := by
  obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn hz
  let ι : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun w ↦ (Pi.single p w.1, w.2)
  have hι : ContDiff ℝ ∞ ι :=
    ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp contDiff_fst).prodMk
      contDiff_snd
  let f : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun w ↦ φ (ι w) r
  have hU : IsOpen (ι ⁻¹' dom) := h.isOpen.preimage hι.continuous
  have hf : ContDiffOn ℝ ∞ f (ι ⁻¹' dom) :=
    (contDiff_apply ℝ ℝ r).comp_contDiffOn (h.contDiffOn.comp hι.contDiffOn fun _ hw ↦ hw)
  let π : ℝ × ExtSimplex l → ℝ × (Fin (l + 1) → ℝ) := fun w ↦ (w.1, w.2.1)
  have hπ : Continuous π :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  -- the derivative along the axis is that of the chart
  have key : ∀ w : ℝ × ExtSimplex l, ι (π w) ∈ dom →
      HasDerivAt (fun Y ↦ foldPoint σ (Y, w.2) r) (fderiv ℝ f (π w) (1, 0)) w.1 := fun w hw ↦ by
    have hd : HasDerivAt (fun Y ↦ f (Y, w.2.1)) (fderiv ℝ f (π w) (1, 0)) w.1 :=
      ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun Y ↦ (Y, w.2.1)) w.1 ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2.1))
    refine hd.congr_of_eventuallyEq ?_
    have hline : Continuous fun Y ↦ ι (Y, w.2.1) :=
      hι.continuous.comp (Continuous.prodMk_left w.2.1)
    filter_upwards [hline.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hw)] with Y hY
    exact congrFun (h.foldPoint_single hn hc hM (X := Y) (s := w.2) hY).2.1 r
  refine ⟨(key z hx).differentiableAt, ?_⟩
  have hcont : ContinuousAt (fun w ↦ fderiv ℝ f (π w) ((1 : ℝ), (0 : Fin (l + 1) → ℝ))) z :=
    (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)).comp
      hπ.continuousAt).clm_apply continuousAt_const
  refine hcont.congr ?_
  filter_upwards [(hU.preimage hπ).mem_nhds hx] with w hw
  exact (key w hw).deriv.symm

end HasMemberCharts

/-- **A width about a point of a span over which the axis varies less than a bound**: the width
stays in the span and times the slope of each horizontal coordinate of the axis is below it. -/
def IsAxisWidth (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (P Q x₀ b : ExtSimplex l → ℝ)
    (s : ExtSimplex l) (W : ℝ) : Prop :=
  0 < W ∧ P s < x₀ s - W ∧ x₀ s + W < Q s ∧ ∀ Y ∈ Icc (x₀ s - W) (x₀ s + W),
    ∀ r, r ≠ Fin.last (k + n) → |deriv (fun Z ↦ foldPoint σ (Z, s) r) Y| * W < b s

/-- A multiple of the third derivative of the value at the fold above a bound on a span. -/
def IsThirdMultiple (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (P Q b : ExtSimplex l → ℝ)
    (s : ExtSimplex l) (Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ Y ∈ Icc (P s) (Q s), b s < Λ * iteratedDeriv 3 (fun Z ↦ foldValue σ (Z, s)) Y

variable {P Q x₀ b : ExtSimplex l → ℝ} {s : ExtSimplex l}

/-- Smaller widths are widths. -/
theorem IsAxisWidth.anti {W W' : ℝ} (h : IsAxisWidth σ P Q x₀ b s W) (h₀ : 0 < W')
    (hle : W' ≤ W) : IsAxisWidth σ P Q x₀ b s W' :=
  ⟨h₀, by linarith [h.2.1], by linarith [h.2.2.1], fun Y hY r hr ↦
    (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_lt
      (h.2.2.2 Y ⟨by linarith [hY.1], by linarith [hY.2]⟩ r hr)⟩

section Families

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hspan : ∀ t, Icc (P t) (Q t) ⊆ foldSet σ t)
include hn hc hspan

/-- **Over a width the axis varies less than the bound**, in proportion to the distance. -/
theorem IsAxisWidth.abs_foldPoint_sub_mul_le {W : ℝ} (h : IsAxisWidth σ P Q x₀ b s W) {Y Z : ℝ}
    (hY : Y ∈ Icc (x₀ s - W) (x₀ s + W)) (hZ : Z ∈ Icc (x₀ s - W) (x₀ s + W))
    {r : Fin (k + (n + 1))} (hr : r ≠ Fin.last (k + n)) :
    |foldPoint σ (Z, s) r - foldPoint σ (Y, s) r| * W ≤ b s * |Z - Y| := by
  rw [← le_div_iff₀ h.1, mul_div_right_comm]
  refine (convex_Icc (x₀ s - W) (x₀ s + W)).norm_image_sub_le_of_norm_deriv_le
    (f := fun X ↦ foldPoint σ (X, s) r) (fun X hX ↦ ?_) (fun X hX ↦ ?_) hY hZ
  · exact (hc.differentiableAt_foldPoint hn (z := (X, s))
      (hspan s ⟨h.2.1.le.trans hX.1, hX.2.trans h.2.2.1.le⟩) r).1
  · rw [le_div_iff₀ h.1, Real.norm_eq_abs]
    exact (h.2.2.2 X hX r hr).le

variable (hP : Continuous P) (hQ : Continuous Q) (hb : Continuous b)
include hP hQ hb

/-- **Being a width is open.** -/
theorem isOpen_setOf_isAxisWidth (hx : Continuous x₀) :
    IsOpen {q : ExtSimplex l × ℝ | IsAxisWidth σ P Q x₀ b q.1 q.2} := by
  refine isOpen_iff_eventually.2 fun q hq ↦ ?_
  have hev : ∀ᶠ z : ExtSimplex l × ℝ in 𝓝 q, ∀ τ ∈ Icc (-1 : ℝ) 1,
      ∀ r, r ≠ Fin.last (k + n) →
        |deriv (fun Y ↦ foldPoint σ (Y, z.1) r) (x₀ z.1 + τ * z.2)| * z.2 < b z.1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ ↦
      eventually_all.2 fun r ↦ ?_
    by_cases hr : r = Fin.last (k + n)
    · exact Eventually.of_forall fun _ h ↦ absurd hr h
    have hY : x₀ q.1 + τ * q.2 ∈ Icc (x₀ q.1 - q.2) (x₀ q.1 + q.2) := by
      constructor <;> nlinarith [hτ.1, hτ.2, hq.1]
    have hd : ContinuousAt (fun z : (ExtSimplex l × ℝ) × ℝ ↦
        deriv (fun Y ↦ foldPoint σ (Y, z.1.1) r) (x₀ z.1.1 + z.2 * z.1.2)) (q, τ) :=
      ContinuousAt.comp (g := fun w : ℝ × ExtSimplex l ↦
        deriv (fun Y ↦ foldPoint σ (Y, w.2) r) w.1)
        (f := fun z : (ExtSimplex l × ℝ) × ℝ ↦ (x₀ z.1.1 + z.2 * z.1.2, z.1.1))
        (hc.differentiableAt_foldPoint hn (z := (x₀ q.1 + τ * q.2, q.1))
          (hspan q.1 ⟨hq.2.1.le.trans hY.1, hY.2.trans hq.2.2.1.le⟩) r).2 (by fun_prop)
    exact ((hd.abs.mul (continuous_snd.comp continuous_fst).continuousAt).eventually_lt
      (hb.comp (continuous_fst.comp continuous_fst)).continuousAt (hq.2.2.2 _ hY r hr)).mono
        fun _ h _ ↦ h
  filter_upwards [hev, continuous_snd.continuousAt.eventually (lt_mem_nhds hq.1),
    (hP.comp continuous_fst).continuousAt.eventually_lt
      ((hx.comp continuous_fst).sub continuous_snd).continuousAt hq.2.1,
    ((hx.comp continuous_fst).add continuous_snd).continuousAt.eventually_lt
      (hQ.comp continuous_fst).continuousAt hq.2.2.1] with z h₁ h₀ h₂ h₃
  refine ⟨h₀, h₂, h₃, fun Y hY r hr ↦ ?_⟩
  have hτ : (Y - x₀ z.1) / z.2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ h₀).2 (by linarith [hY.1]), (div_le_iff₀ h₀).2 (by linarith [hY.2])⟩
  simpa [div_mul_cancel₀ _ h₀.ne'] using h₁ _ hτ r hr

omit hP hQ hb in
/-- **Some width is allowed** about a point inside the span, for a positive bound. -/
theorem exists_isAxisWidth (hx : x₀ s ∈ Ioo (P s) (Q s)) (hbs : 0 < b s) :
    ∃ W, IsAxisWidth σ P Q x₀ b s W := by
  have hev : ∀ᶠ W : ℝ in 𝓝 0, ∀ τ ∈ Icc (-1 : ℝ) 1,
      ∀ r, r ≠ Fin.last (k + n) →
        |deriv (fun Y ↦ foldPoint σ (Y, s) r) (x₀ s + τ * W)| * W < b s := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ ↦
      eventually_all.2 fun r ↦ ?_
    have hd : ContinuousAt (fun z : ℝ × ℝ ↦
        deriv (fun Y ↦ foldPoint σ (Y, s) r) (x₀ s + z.2 * z.1)) (0, τ) :=
      ContinuousAt.comp (g := fun w : ℝ × ExtSimplex l ↦
        deriv (fun Y ↦ foldPoint σ (Y, w.2) r) w.1)
        (f := fun z : ℝ × ℝ ↦ (x₀ s + z.2 * z.1, s))
        (hc.differentiableAt_foldPoint hn (z := (x₀ s + τ * 0, s))
          (hspan s (by rw [mul_zero, add_zero]; exact Ioo_subset_Icc_self hx)) r).2 (by fun_prop)
    exact ((hd.abs.mul continuous_fst.continuousAt).eventually_lt continuousAt_const
      (by simpa using hbs)).mono fun _ h _ ↦ h
  have h₁ : ∀ᶠ W : ℝ in 𝓝 0, P s < x₀ s - W :=
    (continuous_const.sub continuous_id).continuousAt.eventually (lt_mem_nhds (by simpa using hx.1))
  have h₂ : ∀ᶠ W : ℝ in 𝓝 0, x₀ s + W < Q s :=
    (continuous_const.add continuous_id).continuousAt.eventually (gt_mem_nhds (by simpa using hx.2))
  obtain ⟨W, ⟨⟨hW₁, hW₂⟩, hWd⟩, hW₀⟩ := ((((h₁.and h₂).and hev).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨W, hW₀, hW₁, hW₂, fun Y hY r hr ↦ ?_⟩
  have hτ : (Y - x₀ s) / W ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hW₀).2 (by linarith [hY.1]), (div_le_iff₀ hW₀).2 (by linarith [hY.2])⟩
  simpa [div_mul_cancel₀ _ (ne_of_gt hW₀)] using hWd _ hτ r hr

/-- **Being a multiple is open.** -/
theorem isOpen_setOf_isThirdMultiple (hle : ∀ t, P t ≤ Q t) :
    IsOpen {q : ExtSimplex l × ℝ | IsThirdMultiple σ P Q b q.1 q.2} := by
  refine isOpen_iff_eventually.2 fun q hq ↦ ?_
  have hmem : ∀ t, ∀ τ ∈ Icc (0 : ℝ) 1, P t + τ * (Q t - P t) ∈ Icc (P t) (Q t) := fun t τ hτ ↦ by
    constructor <;> nlinarith [hτ.1, hτ.2, hle t]
  have hev : ∀ᶠ z : ExtSimplex l × ℝ in 𝓝 q, ∀ τ ∈ Icc (0 : ℝ) 1, b z.1 <
      z.2 * iteratedDeriv 3 (fun Z ↦ foldValue σ (Z, z.1)) (P z.1 + τ * (Q z.1 - P z.1)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ ↦ ?_
    have hd : ContinuousAt (fun z : (ExtSimplex l × ℝ) × ℝ ↦ iteratedDeriv 3
        (fun Z ↦ foldValue σ (Z, z.1.1)) (P z.1.1 + z.2 * (Q z.1.1 - P z.1.1))) (q, τ) :=
      ContinuousAt.comp (g := fun w : ℝ × ExtSimplex l ↦
        iteratedDeriv 3 (fun Y ↦ foldValue σ (Y, w.2)) w.1)
        (f := fun z : (ExtSimplex l × ℝ) × ℝ ↦ (P z.1.1 + z.2 * (Q z.1.1 - P z.1.1), z.1.1))
        (hc.continuousAt_iteratedDeriv_foldValue hn (z := (P q.1 + τ * (Q q.1 - P q.1), q.1))
          (hspan q.1 (hmem _ τ hτ)) 3) (by fun_prop)
    exact (hb.comp (continuous_fst.comp continuous_fst)).continuousAt.eventually_lt
      ((continuous_snd.comp continuous_fst).continuousAt.mul hd) (hq.2 _ (hmem _ τ hτ))
  filter_upwards [hev, continuous_snd.continuousAt.eventually (lt_mem_nhds hq.1)] with z h₁ h₀
  refine ⟨h₀, fun Y hY ↦ ?_⟩
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, P z.1 + τ * (Q z.1 - P z.1) = Y := by
    rw [← segment_eq_Icc (hle z.1), segment_eq_image'] at hY
    exact hY
  exact h₁ τ hτ

omit hP hQ hb

/-- Larger multiples are multiples. -/
theorem isUpperSet_isThirdMultiple : IsUpperSet {Λ | IsThirdMultiple σ P Q b s Λ} :=
  fun _ _ hle h ↦ ⟨h.1.trans_le hle, fun Y hY ↦ (h.2 Y hY).trans_le
    (mul_le_mul_of_nonneg_right hle
      (hc.iteratedDeriv_three_foldValue_pos hn (z := (Y, s)) (hspan s hY)).le)⟩

/-- **Some multiple is large enough.** -/
theorem exists_isThirdMultiple : ∃ Λ, IsThirdMultiple σ P Q b s Λ := by
  let f : ℝ → ℝ := fun Y ↦ iteratedDeriv 3 (fun Z ↦ foldValue σ (Z, s)) Y
  have hf : ContinuousOn f (Icc (P s) (Q s)) := fun Y hY ↦
    (ContinuousAt.comp (g := fun w : ℝ × ExtSimplex l ↦
        iteratedDeriv 3 (fun Y ↦ foldValue σ (Y, w.2)) w.1) (f := fun Z ↦ (Z, s))
      (hc.continuousAt_iteratedDeriv_foldValue hn (z := (Y, s)) (hspan s hY) 3)
      (Continuous.prodMk_left s).continuousAt).continuousWithinAt
  have hpos : ∀ Y ∈ Icc (P s) (Q s), 0 < f Y := fun Y hY ↦
    hc.iteratedDeriv_three_foldValue_pos hn (z := (Y, s)) (hspan s hY)
  rcases (Icc (P s) (Q s)).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun Y hY ↦ absurd hY (by simp [he])⟩
  obtain ⟨Y₀, hY₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  have hm := hpos Y₀ hY₀
  refine ⟨(|b s| + 1) / f Y₀, div_pos (by positivity) hm, fun Y hY ↦ ?_⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hmin hY) (div_pos (by positivity) hm).le)
  rw [div_mul_cancel₀ _ hm.ne']
  linarith [le_abs_self (b s)]

end Families

namespace SteepSetting

variable {X : SSet.{0}} (S : SteepSetting p X K) (P Q : NaturalFunction X) (hn : 1 ≤ n)
  (hspan : ∀ ⦃L⦄ (x : X.obj L) s, Icc (P.value x s) (Q.value x s) ⊆ foldSet (S.family x) s)

/-- **The widths, as margins**, for a positive bound and points inside the spans. -/
def widthMargins (x₀ b : NaturalFunction X)
    (hx₀ : ∀ ⦃L⦄ (x : X.obj L) s, x₀.value x s ∈ Ioo (P.value x s) (Q.value x s))
    (hb : ∀ ⦃L⦄ (x : X.obj L) s, 0 < b.value x s) : SmoothMargins X ℝ where
  Allows _ x s W := IsAxisWidth (S.family x) (P.value x) (Q.value x) (x₀.value x) (b.value x) s W
  map_iff _ _ f x s W := by
    simp only [IsAxisWidth, P.value_map, Q.value_map, x₀.value_map, b.value_map,
      foldPoint_map (S.family_map f x)]
  isOpen _ x := isOpen_setOf_isAxisWidth hn (S.hasMemberCharts x) (hspan x)
    (P.value x).continuous (Q.value x).continuous (b.value x).continuous (x₀.value x).continuous
  convex _ _ _ := OrdConnected.convex ⟨fun _ ha _ hb' _ hW ↦
    hb'.anti (ha.1.trans_le hW.1) hW.2⟩
  exists_allows _ x s := exists_isAxisWidth hn (S.hasMemberCharts x) (hspan x) (hx₀ x s) (hb x s)

/-- **The multiples of the third derivative, as margins.** -/
def thirdMargins (b : NaturalFunction X) (hle : ∀ ⦃L⦄ (x : X.obj L) s, P.value x s ≤ Q.value x s)
    (hI : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
      ((S.family (X.map f x)).I (Fin.last (k + n))).a 0 s =
        ((S.family x).I (Fin.last (k + n))).a 0 (ExtSimplex.map f.unop.toOrderHom s)) :
    SmoothMargins X ℝ where
  Allows _ x s Λ := IsThirdMultiple (S.family x) (P.value x) (Q.value x) (b.value x) s Λ
  map_iff _ _ f x s Λ := by
    simp only [IsThirdMultiple, P.value_map, Q.value_map, b.value_map,
      foldValue_map (S.family_map f x) (hI f x)]
  isOpen _ x := isOpen_setOf_isThirdMultiple hn (S.hasMemberCharts x) (hspan x)
    (P.value x).continuous (Q.value x).continuous (b.value x).continuous (hle x)
  convex _ x _ := OrdConnected.convex
    (isUpperSet_isThirdMultiple hn (S.hasMemberCharts x) (hspan x)).ordConnected
  exists_allows _ x _ := exists_isThirdMultiple hn (S.hasMemberCharts x) (hspan x)

end SteepSetting

section Formulas

variable {E : Type*} {g : ℝ × E → ℝ} {P Q S D δ A B bot top : E → ℝ} {w : E}

/-- The gap below the distances of the critical values from that at the inflection, from the slope
there and the second derivatives at a width. -/
def shrinkGap (g : ℝ × E → ℝ) (S : E → ℝ) (w : E) : ℝ :=
  let x₀ := spanInflection g w
  let μ := fun X ↦ g (X, w)
  deriv μ x₀ ^ 2 * S w /
    (2 * (S w * (deriv (deriv μ) (x₀ + S w) - deriv (deriv μ) (x₀ - S w)) - deriv μ x₀))

/-- The flattening which gives the shrink room between two levels. -/
def shrinkFlattening (g : ℝ × E → ℝ) (S D A B bot top : E → ℝ) (w : E) : ℝ :=
  (12 * D w / S w ^ 3 * ((B w - A w) ^ 3 / 3 + S w ^ 2 / 4 * (B w - A w)) +
      (g (B w, w) - g (A w, w))) *
    ((g (A w, w) - bot w)⁻¹ + (top w - g (B w, w))⁻¹)

section Inflected

variable (h : IsInflectedProfile (fun X ↦ g (X, w)) (spanInflection g w))
  (hc : deriv (fun X ↦ g (X, w)) (spanInflection g w) < 0) (hS : 0 < S w)
include h hc hS

/-- The denominator of the gap is positive. -/
theorem shrinkGap_denom_pos :
    0 < 2 * (S w * (deriv (deriv fun X ↦ g (X, w)) (spanInflection g w + S w) -
      deriv (deriv fun X ↦ g (X, w)) (spanInflection g w - S w)) -
        deriv (fun X ↦ g (X, w)) (spanInflection g w)) :=
  mul_pos two_pos (sub_pos.2 (hc.trans (mul_pos hS (sub_pos.2
    (h.strictMono_deriv_deriv (by linarith))))))

/-- The gap is positive. -/
theorem shrinkGap_pos : 0 < shrinkGap g S w :=
  div_pos (mul_pos (sq_pos_of_neg hc) hS) (shrinkGap_denom_pos h hc hS)

/-- **The gap is not above the distances of the critical values** from that at the inflection. -/
theorem shrinkGap_le {X : ℝ} (hX : deriv (fun Y ↦ g (Y, w)) X = 0) :
    shrinkGap g S w ≤ |g (X, w) - g (spanInflection g w, w)| := by
  set μ := fun Y ↦ g (Y, w)
  set x := spanInflection g w with hx
  have hA : 0 < deriv (deriv μ) (x + S w) :=
    h.inflection.symm.trans_lt (h.strictMono_deriv_deriv (lt_add_of_pos_right x hS))
  have hB : deriv (deriv μ) (x - S w) < 0 :=
    (h.strictMono_deriv_deriv (sub_lt_self x hS)).trans_eq h.inflection
  rw [shrinkGap, div_le_iff₀ (shrinkGap_denom_pos h hc hS)]
  rcases le_total x X with hle | hle
  · have h₁ := h.sq_le_drop hc.le hS hle hX
    have h₂ : 0 ≤ μ x - μ X := sub_nonneg.2 (h.le_of_critical hle hX le_rfl)
    rw [abs_sub_comm, abs_of_nonneg h₂]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ h₂)
    nlinarith
  · have h₁ := h.sq_le_rise hc.le hS hle hX
    have h₂ : 0 ≤ μ X - μ x := sub_nonneg.2 (h.ge_of_critical hle hX le_rfl)
    rw [abs_of_nonneg h₂]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ h₂)
    nlinarith

end Inflected

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The gap moves smoothly. -/
theorem contDiff_shrinkGap (hg : ContDiff ℝ ∞ g) (hx : ContDiff ℝ ∞ (spanInflection g))
    (hi : ∀ w, IsInflectedProfile (fun X ↦ g (X, w)) (spanInflection g w))
    (hc : ∀ w, deriv (fun X ↦ g (X, w)) (spanInflection g w) < 0) (hS : ContDiff ℝ ∞ S)
    (hS₀ : ∀ w, 0 < S w) : ContDiff ℝ ∞ (shrinkGap g S) := by
  have hd : ∀ (i : ℕ) {u : E → ℝ}, ContDiff ℝ ∞ u →
      ContDiff ℝ ∞ fun w ↦ iteratedDeriv i (fun X ↦ g (X, w)) (u w) := fun i u hu ↦
    (contDiff_iteratedDeriv_slice hg i).comp (hu.prodMk contDiff_id)
  have h₁ := hd 1 hx
  have h₂ := hd 2 (hx.add hS)
  have h₃ := hd 2 (hx.sub hS)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h₁ h₂ h₃
  exact ((h₁.pow 2).mul hS).div (contDiff_const.mul ((hS.mul (h₂.sub h₃)).sub h₁))
    fun w ↦ (shrinkGap_denom_pos (hi w) (hc w) (hS₀ w)).ne'

/-- The flattening moves smoothly. -/
theorem contDiff_shrinkFlattening (h : IsTiltRoom g P Q A B bot top) (hS : ContDiff ℝ ∞ S)
    (hS₀ : ∀ w, 0 < S w) (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (shrinkFlattening g S D A B bot top) := by
  have hgA := h.smooth.comp (h.contDiff_outer_left.prodMk (contDiff_id (𝕜 := ℝ)))
  have hgB := h.smooth.comp (h.contDiff_outer_right.prodMk (contDiff_id (𝕜 := ℝ)))
  have hL := h.contDiff_outer_right.sub h.contDiff_outer_left
  exact ((((contDiff_const.mul hD).div (hS.pow 3) fun w ↦ pow_ne_zero 3 (hS₀ w).ne').mul
    (((hL.pow 3).div_const 3).add (((hS.pow 2).div_const 4).mul hL))).add (hgB.sub hgA)).mul
      (((hgA.sub h.contDiff_bot).inv fun w ↦ (sub_pos.2 (h.bot_lt w)).ne').add
        ((h.contDiff_top.sub hgB).inv fun w ↦ (sub_pos.2 (h.lt_top w)).ne'))

/-- **The room**: on the wider span the shrink moves the values at most the flattening times
either distance from the levels. -/
theorem IsShrinkRoom.abs_rise_le_flattening {P' Q' : E → ℝ} (h : IsShrinkRoom g P Q S D δ)
    (hr : IsTiltRoom g P' Q' A B bot top) (hAP : A w ≤ P w) (hQB : Q w ≤ B w) {t X : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ∈ Icc (A w) (B w)) :
    |shrunkProfile g S D δ (X, w, t) - g (X, w)| ≤
        shrinkFlattening g S D A B bot top w * (g (X, w) - bot w) ∧
      |shrunkProfile g S D δ (X, w, t) - g (X, w)| ≤
        shrinkFlattening g S D A B bot top w * (top w - g (X, w)) := by
  set x := spanInflection g w
  obtain ⟨hxP, hxQ⟩ := h.width_le w
  have hS := h.width_pos w
  have hxI : x ∈ Icc (A w) (B w) := ⟨by linarith, by linarith⟩
  obtain ⟨hg₀, hg₁⟩ := hr.value_mem hX
  obtain ⟨hx₀, hx₁⟩ := hr.value_mem hxI
  have hlen : |X - x| ≤ B w - A w :=
    abs_le.2 ⟨by linarith [hX.1, hxI.2], by linarith [hX.2, hxI.1]⟩
  set C := 12 * D w / S w ^ 3 * ((B w - A w) ^ 3 / 3 + S w ^ 2 / 4 * (B w - A w)) +
    (g (B w, w) - g (A w, w)) with hC
  have hle : |shrunkProfile g S D δ (X, w, t) - g (X, w)| ≤ C :=
    (h.abs_rise_le ht hlen).trans (add_le_add le_rfl (abs_le.2 ⟨by linarith, by linarith⟩))
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans hle
  have hbot := sub_pos.2 (hr.bot_lt w)
  have htop := sub_pos.2 (hr.lt_top w)
  rw [show shrinkFlattening g S D A B bot top w =
    C * ((g (A w, w) - bot w)⁻¹ + (top w - g (B w, w))⁻¹) from rfl]
  constructor
  · refine hle.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC₀ ?_
    rw [add_mul]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.2 htop.le) (by linarith))
    rw [inv_mul_eq_div, one_le_div hbot]
    linarith
  · refine hle.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC₀ ?_
    rw [add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (inv_nonneg.2 hbot.le) (by linarith)) ?_
    rw [inv_mul_eq_div, one_le_div htop]
    linarith

end Formulas

end TangleGeneral.Higher
