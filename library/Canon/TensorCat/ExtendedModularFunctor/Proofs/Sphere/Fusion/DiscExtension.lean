/-
Extending an embedded band to a homeomorphism of a box onto the disc.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.Skein.MullerBasisProof.HalfDisc.Cap

/-!
# Extending a band to the disc

A band across the unit disc divides it into the band and two cells.  So an embedding of the middle
third of a box as such a band, together with monotone maps of the rest of the boundary to the
circle, extends to a homeomorphism of the box onto the disc.

## Main definitions

* `BordismPresentation.ModularFunctor.boxLoop a b`: the parametrisation by `[0, 3]` of the three
  sides of `[0, 1] × [a, b]` other than the one over `0`.

## Main results

* `BordismPresentation.ModularFunctor.exists_boxCell`: filling one cell.
* `BordismPresentation.ModularFunctor.exists_box_disc_of_band`: the extension.
-/

open Set Function Metric Jordan Topology
open scoped Real

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the circle at an angle, as a complex number. -/
abbrev circlePoint (θ : ℝ) : ℂ :=
  Circle.exp θ

theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  simp [circlePoint]

theorem circlePoint_mem_sphere (θ : ℝ) : circlePoint θ ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_circlePoint θ)

theorem circlePoint_add_two_pi (θ : ℝ) : circlePoint (θ + 2 * π) = circlePoint θ := by
  simp [circlePoint]

/-- Angles less than a turn apart give different points. -/
theorem circlePoint_inj {s t : ℝ} (h : |s - t| < 2 * π) (e : circlePoint s = circlePoint t) :
    s = t := by
  rw [circlePoint, circlePoint, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  have hr : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm] using this
  rw [hr, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos] at h
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simpa [this] using hr

/-- An interval of angles shorter than a turn is an arc. -/
theorem isArc_circlePoint {s t : ℝ} (hst : s < t) (ht : t < s + 2 * π) :
    IsArc (circlePoint '' Icc s t) (circlePoint s) (circlePoint t) :=
  IsArc.of_Icc hst continuous_circlePoint.continuousOn fun x hx y hy e =>
    circlePoint_inj (abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) e

/-- Angles over one turn reach every point of the circle. -/
theorem circlePoint_image_turn (s : ℝ) : circlePoint '' Icc s (s + 2 * π) = sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun θ _ => circlePoint_mem_sphere θ) fun z hz => ?_
  set θ := Complex.arg z
  refine ⟨toIcoMod Real.two_pi_pos s θ, Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _), ?_⟩
  rw [toIcoMod, zsmul_eq_mul, circlePoint, Circle.coe_exp, show
      ((θ - (toIcoDiv Real.two_pi_pos s θ : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
        θ * Complex.I + (-toIcoDiv Real.two_pi_pos s θ : ℤ) * (2 * π * Complex.I) by
      push_cast
      ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h

/-- Two arcs of angles in one turn meet only where the angles agree up to the turn. -/
theorem eq_or_eq_turn {s u x y : ℝ} (hsu : u ≤ s + 2 * π) (hx : x ∈ Icc s u) (hy : y ∈ Icc s u)
    (e : circlePoint x = circlePoint y) : x = y ∨ |x - y| = 2 * π := by
  rcases (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩ :
    |x - y| ≤ 2 * π).lt_or_eq with h | h
  · exact Or.inl (circlePoint_inj h e)
  · exact Or.inr h

/-- The three sides of `[0, 1] × [a, b]` other than the one over `0`, from `(0, a)` to `(0, b)`. -/
def boxLoop (a b s : ℝ) : ℂ :=
  ⟨min 1 (min s (3 - s)), a + (b - a) * max 0 (min 1 (s - 1))⟩

/-- The parameter of a point of these sides. -/
def boxParam (a b : ℝ) (c : ℂ) : ℝ :=
  c.re + (c.im - a) / (b - a) * (3 - 2 * c.re)

/-- The box `[0, 1] × [a, b]`. -/
def unitBox (a b : ℝ) : Set ℂ :=
  Icc 0 1 ×ℂ Icc a b

variable {a b : ℝ}

theorem boxLoop_zero (a b : ℝ) : boxLoop a b 0 = ⟨0, a⟩ := by
  simp [boxLoop]

theorem boxLoop_three (a b : ℝ) : boxLoop a b 3 = ⟨0, b⟩ := by
  norm_num [boxLoop]

theorem boxLoop_of_le_one (a b : ℝ) {s : ℝ} (hs : s ≤ 1) : boxLoop a b s = ⟨s, a⟩ := by
  apply Complex.ext <;> simp only [boxLoop]
  · rw [min_eq_left (a := s) (by linarith), min_eq_right hs]
  · rw [min_eq_right (by linarith : s - 1 ≤ 1), max_eq_left (by linarith : s - 1 ≤ 0), mul_zero,
      add_zero]

theorem boxLoop_of_two_le (a b : ℝ) {s : ℝ} (hs : 2 ≤ s) : boxLoop a b s = ⟨3 - s, b⟩ := by
  apply Complex.ext <;> simp only [boxLoop]
  · rw [min_eq_right (b := 3 - s) (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ s - 1), max_eq_right zero_le_one]
    ring

theorem boxParam_boxLoop (hab : a < b) (s : ℝ) :
    boxParam a b (boxLoop a b s) = s := by
  have h0 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rcases le_or_gt s 1 with h | h
  · rw [boxLoop_of_le_one a b h]
    simp [boxParam]
  rcases le_or_gt s 2 with h' | h'
  · simp only [boxParam, boxLoop, min_eq_right (by linarith : s - 1 ≤ 1),
      max_eq_right (by linarith : 0 ≤ s - 1)]
    rw [min_eq_left (le_min (by linarith : (1 : ℝ) ≤ s) (by linarith)), add_sub_cancel_left,
      mul_div_cancel_left₀ _ h0]
    ring
  · rw [boxLoop_of_two_le a b h'.le]
    simp only [boxParam]
    field_simp
    ring

theorem continuous_boxParam (a b : ℝ) : Continuous (boxParam a b) := by
  unfold boxParam
  fun_prop

theorem continuous_boxLoop (a b : ℝ) : Continuous (boxLoop a b) := by
  have : boxLoop a b = fun s => ((min 1 (min s (3 - s)) : ℝ) : ℂ) +
      ((a + (b - a) * max 0 (min 1 (s - 1)) : ℝ) : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [boxLoop]
  rw [this]
  fun_prop

theorem unitBox_facts (hab : a < b) : Convex ℝ (unitBox a b) ∧ IsCompact (unitBox a b) ∧
    (interior (unitBox a b)).Nonempty ∧ frontier (unitBox a b) =
      boxLoop a b '' Icc 0 3 ∪ (fun Z => (⟨0, Z⟩ : ℂ)) '' Icc a b := by
  refine ⟨((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc a b).linear_preimage Complex.imLm), isCompact_Icc.reProdIm isCompact_Icc,
    ⟨⟨1 / 2, (a + b) / 2⟩, ?_⟩, ?_⟩
  · rw [unitBox, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨by norm_num, by constructor <;> simp <;> linarith⟩
  rw [unitBox, Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
    frontier_Icc hab.le]
  ext c
  constructor
  · rintro (⟨hr, hi⟩ | ⟨hr, hi⟩)
    · rcases hi with hi | hi
      · exact Or.inl ⟨c.re, ⟨hr.1, hr.2.trans (by norm_num)⟩,
          (boxLoop_of_le_one a b hr.2).trans (Complex.ext rfl hi.symm)⟩
      · exact Or.inl ⟨3 - c.re, ⟨by linarith [hr.2], by linarith [hr.1]⟩,
          (boxLoop_of_two_le a b (by linarith [hr.2])).trans
            (Complex.ext (by simp) (mem_singleton_iff.1 hi).symm)⟩
    · rcases hr with hr | hr
      · exact Or.inr ⟨c.im, hi, Complex.ext hr.symm rfl⟩
      · set l := (c.im - a) / (b - a) with hl
        have hab' := sub_pos.2 hab
        have hl0 : 0 ≤ l := div_nonneg (by linarith [hi.1]) hab'.le
        have hl1 : l ≤ 1 := (div_le_one hab').2 (by linarith [hi.2])
        refine Or.inl ⟨1 + l, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;> simp only [boxLoop]
        · rw [min_eq_left (le_min (by linarith) (by linarith))]
          exact (mem_singleton_iff.1 hr).symm
        · rw [add_sub_cancel_left, min_eq_right hl1, max_eq_right hl0, hl,
            mul_div_cancel₀ _ hab'.ne', add_sub_cancel]
  · rintro (⟨s, hs, rfl⟩ | ⟨Z, hZ, rfl⟩)
    · rcases le_or_gt s 1 with h | h
      · rw [boxLoop_of_le_one a b h]
        exact Or.inl ⟨⟨hs.1, h⟩, Or.inl rfl⟩
      rcases le_or_gt s 2 with h' | h'
      · refine Or.inr ⟨Or.inr ?_, ?_⟩
        · show min 1 (min s (3 - s)) = 1
          exact min_eq_left (le_min h.le (by linarith))
        · show a + (b - a) * max 0 (min 1 (s - 1)) ∈ Icc a b
          have h0 : 0 ≤ max 0 (min 1 (s - 1)) := le_max_left _ _
          have h1 : max 0 (min 1 (s - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
          constructor <;> nlinarith
      · rw [boxLoop_of_two_le a b h'.le]
        exact Or.inl ⟨⟨by linarith [hs.2], by linarith⟩, Or.inr rfl⟩
    · exact Or.inr ⟨Or.inl rfl, hZ⟩

/-- **One cell.** A monotone map of the three outer sides of the box to the circle and an
embedding of the fourth side into the disc extend to a homeomorphism onto the cell between. -/
theorem exists_boxCell (hab : a < b) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 3))
    (hθi : InjOn θ (Icc 0 3)) (hθt : ∀ s ∈ Icc (0 : ℝ) 3, ∀ t ∈ Icc (0 : ℝ) 3, |θ s - θ t| < 2 * π)
    {E : ℝ → ℂ} (hE : ContinuousOn E (Icc a b)) (hEi : InjOn E (Icc a b))
    (hEa : E a = circlePoint (θ 0)) (hEb : E b = circlePoint (θ 3))
    (hEin : ∀ Z ∈ Ioo a b, ‖E Z‖ < 1) :
    ∃ H : ℂ → ℂ, ContinuousOn H (unitBox a b) ∧ InjOn H (unitBox a b) ∧
      H '' unitBox a b = cell (circlePoint '' (θ '' Icc 0 3) ∪ E '' Icc a b) ∧
        (∀ s ∈ Icc (0 : ℝ) 3, H (boxLoop a b s) = circlePoint (θ s)) ∧
          ∀ Z ∈ Icc a b, H ⟨0, Z⟩ = E Z := by
  obtain ⟨hconv, hcpt, hint, hfr⟩ := unitBox_facts hab
  have hU : IsClosed (boxLoop a b '' Icc 0 3) :=
    (isCompact_Icc.image (continuous_boxLoop a b)).isClosed
  have hedge : Continuous fun Z : ℝ => (⟨0, Z⟩ : ℂ) := by
    rw [show (fun Z : ℝ => (⟨0, Z⟩ : ℂ)) = fun Z : ℝ => (Z : ℂ) * Complex.I from
      funext fun Z : ℝ => by apply Complex.ext <;> simp]
    fun_prop
  have hEd : IsClosed ((fun Z => (⟨0, Z⟩ : ℂ)) '' Icc a b) :=
    (isCompact_Icc.image hedge).isClosed
  have hmaps : MapsTo (boxParam a b) (boxLoop a b '' Icc 0 3) (Icc 0 3) := by
    rintro _ ⟨s, hs, rfl⟩
    rwa [boxParam_boxLoop hab]
  have hmaps' : MapsTo Complex.im ((fun Z => (⟨0, Z⟩ : ℂ)) '' Icc a b) (Icc a b) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact hZ
  have hone : ∀ c ∈ boxLoop a b '' Icc 0 3, ∀ d ∈ (fun Z => (⟨0, Z⟩ : ℂ)) '' Icc a b,
      circlePoint (θ (boxParam a b c)) = E d.im → c = d := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨Z, hZ, rfl⟩ h
    rw [boxParam_boxLoop hab _] at h
    have hend : Z = a ∨ Z = b := by
      by_contra hne
      rw [not_or] at hne
      have := hEin Z ⟨hZ.1.lt_of_ne (Ne.symm hne.1), hZ.2.lt_of_ne hne.2⟩
      rw [show E Z = circlePoint (θ s) from h.symm, norm_circlePoint] at this
      exact lt_irrefl _ this
    rcases hend with rfl | rfl
    · have := hθi hs (left_mem_Icc.2 (by norm_num)) (circlePoint_inj
        (hθt s hs 0 (left_mem_Icc.2 (by norm_num))) (h.trans hEa))
      rw [this, boxLoop_zero]
    · have := hθi hs (right_mem_Icc.2 (by norm_num)) (circlePoint_inj
        (hθt s hs 3 (right_mem_Icc.2 (by norm_num))) (h.trans hEb))
      rw [this, boxLoop_three]
  obtain ⟨k, hkc, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed hU hEd
    (f₁ := fun c => circlePoint (θ (boxParam a b c))) (f₂ := fun c => E c.im)
    (continuous_circlePoint.comp_continuousOn
      (hθ.comp (continuous_boxParam a b).continuousOn hmaps))
    (hE.comp Complex.continuous_im.continuousOn hmaps')
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      simp only [boxParam_boxLoop hab] at h
      rw [hθi hs ht (circlePoint_inj (hθt s hs t ht) h)])
    (by
      rintro _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩ h
      exact congrArg (fun Z => (⟨0, Z⟩ : ℂ)) (hEi hZ hZ' h))
    (by
      rintro c ⟨⟨s, hs, rfl⟩, Z, hZ, e⟩
      show circlePoint (θ (boxParam a b (boxLoop a b s))) = E (boxLoop a b s).im
      have him : (boxLoop a b s).im = Z := (congrArg Complex.im e).symm
      rw [boxParam_boxLoop hab _, him]
      have hre : min 1 (min s (3 - s)) = 0 := (congrArg Complex.re e).symm
      rcases le_total 1 (min s (3 - s)) with h | h
      · rw [min_eq_left h] at hre
        exact absurd hre one_ne_zero
      rw [min_eq_right h] at hre
      rcases min_choice s (3 - s) with h' | h' <;> rw [h'] at hre
      · subst hre
        rw [boxLoop_zero] at him
        rw [← him, hEa]
      · obtain rfl : s = 3 := by linarith
        rw [boxLoop_three] at him
        rw [← him, hEb])
    (by
      rintro _ ⟨⟨c, hc, rfl⟩, d, hd, e⟩
      exact ⟨c, ⟨hc, hone c hc d hd e.symm ▸ hd⟩, rfl⟩)
  rw [← hfr] at hkc hki
  have hJ := isJordanCurve_frontier_of_convex hconv hcpt hint
  obtain ⟨H, hHc, hHi, hHimg, hH⟩ :=
    exists_homeomorph_cell hJ (hJ.image_of_injOn hkc hki) hkc hki rfl
  rw [cell_frontier_of_convex hconv hcpt hint] at hHc hHi hHimg
  refine ⟨H, hHc, hHi, ?_, fun s hs => ?_, fun Z hZ => ?_⟩
  · rw [hHimg, hfr, image_union, hk₁.image_eq, hk₂.image_eq, image_image, image_image,
      image_image]
    congr 2
    exact image_congr fun s hs => by rw [boxParam_boxLoop hab _]
  · rw [hH (hfr ▸ Or.inl (mem_image_of_mem _ hs)), hk₁ (mem_image_of_mem _ hs)]
    exact congrArg (fun x => circlePoint (θ x)) (boxParam_boxLoop hab _)
  · rw [hH (hfr ▸ Or.inr (mem_image_of_mem _ hZ)), hk₂ (mem_image_of_mem _ hZ)]

/-- **Extending a band.** An embedding of the middle third of the box as a band across the disc
extends to a homeomorphism of the box onto the disc with given monotone values on the rest of the
boundary. -/
theorem exists_box_disc_of_band (hab : a < b) {Q : ℂ → ℂ} {θL θR : ℝ → ℝ}
    (hQ : ContinuousOn Q (Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a b))
    (hQi : InjOn Q (Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a b))
    (hL : ContinuousOn θL (Icc 0 3)) (hLm : StrictMonoOn θL (Icc 0 3))
    (hR : ContinuousOn θR (Icc 0 3)) (hRm : StrictAntiOn θR (Icc 0 3))
    (h₁ : θL 3 < θR 3) (h₂ : θR 0 < θL 0 + 2 * π)
    (e₁ : Q ⟨-(1 / 2), a⟩ = circlePoint (θL 0)) (e₂ : Q ⟨-(1 / 2), b⟩ = circlePoint (θL 3))
    (e₃ : Q ⟨1 / 2, b⟩ = circlePoint (θR 3)) (e₄ : Q ⟨1 / 2, a⟩ = circlePoint (θR 0))
    (htop : (fun v => Q ⟨v, b⟩) '' Icc (-(1 / 2)) (1 / 2) =
      circlePoint '' Icc (θL 3) (θR 3))
    (hbot : (fun v => Q ⟨v, a⟩) '' Icc (-(1 / 2)) (1 / 2) =
      circlePoint '' Icc (θR 0) (θL 0 + 2 * π))
    (hin : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ Z ∈ Ioo a b, ‖Q ⟨v, Z⟩‖ < 1) :
    ∃ H : ℂ → ℂ, ContinuousOn H (Icc (-1) 1 ×ℂ Icc a b) ∧ InjOn H (Icc (-1) 1 ×ℂ Icc a b) ∧
      H '' (Icc (-1) 1 ×ℂ Icc a b) = closedBall 0 1 ∧
        EqOn H Q (Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a b) ∧
          (∀ s ∈ Icc (0 : ℝ) 3, H ⟨-(1 + (boxLoop a b s).re) / 2, (boxLoop a b s).im⟩ =
            circlePoint (θL s)) ∧
          ∀ s ∈ Icc (0 : ℝ) 3, H ⟨(1 + (boxLoop a b s).re) / 2, (boxLoop a b s).im⟩ =
            circlePoint (θR s) := by
  set M := Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc a b
  set el := fun Z : ℝ => Q ⟨-(1 / 2), Z⟩ with hel
  set er := fun Z : ℝ => Q ⟨1 / 2, Z⟩ with her
  have hmem : ∀ {v Z : ℝ}, v ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → Z ∈ Icc a b →
      (⟨v, Z⟩ : ℂ) ∈ M := fun hv hZ => ⟨hv, hZ⟩
  have hl : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := left_mem_Icc.2 (by norm_num)
  have hr : (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := right_mem_Icc.2 (by norm_num)
  have hvert : ∀ v : ℝ, Continuous fun Z : ℝ => (⟨v, Z⟩ : ℂ) := fun v => by
    rw [show (fun Z : ℝ => (⟨v, Z⟩ : ℂ)) = fun Z : ℝ => (v : ℂ) + (Z : ℂ) * Complex.I from
      funext fun Z : ℝ => by apply Complex.ext <;> simp]
    fun_prop
  have hedge : ∀ {v : ℝ}, v ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      ContinuousOn (fun Z => Q ⟨v, Z⟩) (Icc a b) ∧ InjOn (fun Z => Q ⟨v, Z⟩) (Icc a b) :=
    fun hv => ⟨hQ.comp (hvert _).continuousOn fun Z hZ => hmem hv hZ,
      fun Z hZ Z' hZ' h => congrArg Complex.im (hQi (hmem hv hZ) (hmem hv hZ') h)⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := left_mem_Icc.2 (by norm_num)
  have h3 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := right_mem_Icc.2 (by norm_num)
  have hL03 : θL 0 < θL 3 := hLm h0 h3 (by norm_num)
  have hR03 : θR 3 < θR 0 := hRm h0 h3 (by norm_num)
  have hLr : θL '' Icc 0 3 = Icc (θL 0) (θL 3) :=
    Subset.antisymm (image_subset_iff.2 fun s hs => ⟨hLm.monotoneOn h0 hs hs.1,
      hLm.monotoneOn hs h3 hs.2⟩) (intermediate_value_Icc (by norm_num) hL)
  have hRr : θR '' Icc 0 3 = Icc (θR 3) (θR 0) :=
    Subset.antisymm (image_subset_iff.2 fun s hs => ⟨hRm.antitoneOn hs h3 hs.2,
      hRm.antitoneOn h0 hs hs.1⟩) (intermediate_value_Icc' (by norm_num) hR)
  have hturn : ∀ {θ : ℝ → ℝ} {x y : ℝ}, y < x + 2 * π → θ '' Icc 0 3 = Icc x y →
      ∀ s ∈ Icc (0 : ℝ) 3, ∀ t ∈ Icc (0 : ℝ) 3, |θ s - θ t| < 2 * π := by
    intro θ x y hxy him s hs t ht
    have h1 : θ s ∈ Icc x y := him ▸ mem_image_of_mem _ hs
    have h2 : θ t ∈ Icc x y := him ▸ mem_image_of_mem _ ht
    exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  obtain ⟨HL, hLc, hLi, hLimg, hLs, hLe⟩ := exists_boxCell hab hL hLm.injOn
    (hturn (by linarith) hLr) (hedge hl).1 (hedge hl).2 e₁ e₂
    fun Z hZ => hin _ hl Z hZ
  obtain ⟨HR, hRc, hRi, hRimg, hRs, hRe⟩ := exists_boxCell hab hR hRm.injOn
    (hturn (by linarith) hRr) (hedge hr).1 (hedge hr).2 e₄ e₃
    fun Z hZ => hin _ hr Z hZ
  rw [hLr] at hLimg
  rw [hRr] at hRimg
  set L₁ := el '' Icc a b
  set L₂ := er '' Icc a b
  -- the first cut of the disc
  set A₁ := circlePoint '' Icc (θL 0) (θL 3)
  set A₂ := circlePoint '' Icc (θL 3) (θR 3)
  set A₃ := circlePoint '' Icc (θR 3) (θR 0)
  set A₄ := circlePoint '' Icc (θR 0) (θL 0 + 2 * π)
  have hinj : ∀ {x y : ℝ}, x ∈ Icc (θL 0) (θL 0 + 2 * π) → y ∈ Icc (θL 0) (θL 0 + 2 * π) →
      circlePoint x = circlePoint y → x = y ∨ |x - y| = 2 * π := fun hx hy e =>
    eq_or_eq_turn le_rfl hx hy e
  have hcut : IsCut (sphere (0 : ℂ) 1) A₁ (A₂ ∪ A₃ ∪ A₄) L₁ (circlePoint (θL 0))
      (circlePoint (θL 3)) := by
    have hu : Icc (θL 3) (θL 0 + 2 * π) =
        Icc (θL 3) (θR 3) ∪ Icc (θR 3) (θR 0) ∪ Icc (θR 0) (θL 0 + 2 * π) := by
      rw [Icc_union_Icc_eq_Icc h₁.le hR03.le, Icc_union_Icc_eq_Icc (by linarith) h₂.le]
    rw [show A₂ ∪ A₃ ∪ A₄ = circlePoint '' Icc (θL 3) (θL 0 + 2 * π) by
      rw [hu, image_union, image_union]]
    refine ⟨isJordanCurve_sphere one_pos, isArc_circlePoint hL03 (by linarith),
      ?_, ?_, ?_, ?_, ?_⟩
    · have h := (isArc_circlePoint (s := θL 3) (t := θL 0 + 2 * π) (by linarith)
        (by linarith)).symm
      rwa [circlePoint_add_two_pi] at h
    · rw [← image_union, Icc_union_Icc_eq_Icc hL03.le (by linarith),
        circlePoint_image_turn]
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
        rcases hinj (x := x) (y := y) ⟨hx.1, by linarith [hx.2]⟩
          ⟨by linarith [hy.1], hy.2⟩ e.symm with rfl | h
        · exact Or.inr (congrArg circlePoint (le_antisymm hx.2 hy.1))
        · rw [abs_of_nonpos (by linarith [hx.2, hy.1])] at h
          exact Or.inl (congrArg circlePoint (le_antisymm (by linarith [hy.2]) hx.1))
      · rintro _ (rfl | rfl)
        · exact ⟨⟨_, left_mem_Icc.2 hL03.le, rfl⟩, θL 0 + 2 * π,
            right_mem_Icc.2 (by linarith), circlePoint_add_two_pi _⟩
        · exact ⟨⟨_, right_mem_Icc.2 hL03.le, rfl⟩, _, left_mem_Icc.2 (by linarith), rfl⟩
    · have h := IsArc.of_Icc hab (hedge hl).1 (hedge hl).2
      rwa [e₁, e₂] at h
    · rintro _ ⟨Z, hZ, rfl⟩
      rcases hZ.1.eq_or_lt with rfl | ha
      · exact Or.inr (Or.inl e₁)
      rcases hZ.2.eq_or_lt with rfl | hb
      · exact Or.inr (Or.inr e₂)
      exact Or.inl (inside_sphere one_pos ▸ mem_ball_zero_iff.2 (hin _ hl Z ⟨ha, hb⟩))
  have hL₁ : L₁ ∩ sphere (0 : ℂ) 1 ⊆ {circlePoint (θL 0), circlePoint (θL 3)} := fun z hz =>
    (hcut.subset hz.1).resolve_left fun h => inside_subset_compl h hz.2
  have hdisj : Disjoint L₂ L₁ := by
    refine disjoint_left.2 ?_
    rintro _ ⟨Z, hZ, rfl⟩ ⟨Z', hZ', e⟩
    have := congrArg Complex.re (hQi (hmem hr hZ) (hmem hl hZ') e.symm)
    norm_num at this
  have harc₂ : IsArc L₂ (circlePoint (θR 0)) (circlePoint (θR 3)) := by
    have h := IsArc.of_Icc hab (hedge hr).1 (hedge hr).2
    rwa [e₃, e₄] at h
  -- the second cut, on the right of the first
  obtain ⟨hsub₂, -, -⟩ : L₂ ⊆ inside ((A₂ ∪ A₃ ∪ A₄) ∪ L₁) ∪
      {circlePoint (θR 0), circlePoint (θR 3)} ∧ circlePoint (θR 0) ∈ A₂ ∪ A₃ ∪ A₄ ∧
        circlePoint (θR 3) ∈ A₂ ∪ A₃ ∪ A₄ := by
    have hins : L₂ ⊆ inside (sphere (0 : ℂ) 1) ∪
        {circlePoint (θR 0), circlePoint (θR 3)} := by
      rintro _ ⟨Z, hZ, rfl⟩
      rcases hZ.1.eq_or_lt with rfl | ha
      · exact Or.inr (Or.inl e₄)
      rcases hZ.2.eq_or_lt with rfl | hb
      · exact Or.inr (Or.inr e₃)
      exact Or.inl (inside_sphere one_pos ▸ mem_ball_zero_iff.2 (hin _ hr Z ⟨ha, hb⟩))
    rcases hcut.crosscut_left_or_right harc₂ hins (circlePoint_mem_sphere _)
      (circlePoint_mem_sphere _) hdisj with ⟨-, ⟨x, hx, e⟩, -⟩ | h
    · rcases hinj (x := x) (y := θR 0) ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, h₂.le⟩ e with
        rfl | h
      · linarith [hx.2]
      · rw [abs_of_nonpos (by linarith [hx.2])] at h
        linarith [hx.1]
    · exact h
  have hB : IsArc (A₄ ∪ L₁ ∪ A₂) (circlePoint (θR 0)) (circlePoint (θR 3)) := by
    have a₄ := isArc_circlePoint h₂ (by linarith)
    rw [circlePoint_add_two_pi] at a₄
    have a₂ := isArc_circlePoint h₁ (by linarith)
    refine (a₄.union hcut.arc ?_).union a₂ ?_
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨a₄.right_mem, hcut.arc.left_mem⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, hz⟩
      rcases hL₁ ⟨hz, circlePoint_mem_sphere x⟩ with e | e
      · exact e
      · rcases hinj (x := x) (y := θL 3) ⟨by linarith [hx.1], hx.2⟩
          ⟨hL03.le, by linarith⟩ e with rfl | h
        · linarith [hx.1]
        · rw [abs_of_nonneg (by linarith [hx.1])] at h
          linarith [hx.2]
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr hcut.arc.right_mem, a₂.left_mem⟩)
      rintro _ ⟨hz, x, hx, rfl⟩
      rcases hz with ⟨y, hy, e⟩ | hz
      · rcases hinj (x := y) (y := x) ⟨by linarith [hy.1], hy.2⟩
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ e with rfl | h
        · linarith [hx.2, hy.1]
        · rw [abs_of_nonneg (by linarith [hx.2, hy.1])] at h
          linarith [hx.1, hy.2]
      · rcases hL₁ ⟨hz, circlePoint_mem_sphere x⟩ with e | e
        · rcases hinj (x := x) (y := θL 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
            ⟨le_rfl, by linarith⟩ e with rfl | h
          · linarith [hx.1]
          · rw [abs_of_nonneg (by linarith [hx.1])] at h
            linarith [hx.2]
        · exact e
  have hcut₂ : IsCut ((A₂ ∪ A₃ ∪ A₄) ∪ L₁) A₃ (A₄ ∪ L₁ ∪ A₂) L₂ (circlePoint (θR 0))
      (circlePoint (θR 3)) := by
    refine ⟨hcut.isJordanCurve_right, (isArc_circlePoint hR03 (by linarith)).symm, hB, ?_, ?_,
      harc₂, hsub₂⟩
    · ext z
      simp only [mem_union]
      tauto
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, (⟨y, hy, e⟩ | hz) | ⟨y, hy, e⟩⟩
        · rcases hinj (x := y) (y := x) ⟨by linarith [hy.1], hy.2⟩
            ⟨by linarith [hx.1], by linarith [hx.2]⟩ e with rfl | h
          · exact Or.inl (congrArg circlePoint (le_antisymm hx.2 hy.1))
          · rw [abs_of_nonneg (by linarith [hx.2, hy.1])] at h
            linarith [hx.1, hy.2]
        · rcases hL₁ ⟨hz, circlePoint_mem_sphere x⟩ with e | e <;>
            [rcases hinj (x := x) (y := θL 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
              ⟨le_rfl, by linarith⟩ e with rfl | h;
            rcases hinj (x := x) (y := θL 3) ⟨by linarith [hx.1], by linarith [hx.2]⟩
              ⟨hL03.le, by linarith⟩ e with rfl | h]
          · linarith [hx.1]
          · rw [abs_of_nonneg (by linarith [hx.1])] at h
            linarith [hx.2]
          · linarith [hx.1]
          · rw [abs_of_nonneg (by linarith [hx.1])] at h
            linarith [hx.2]
        · rcases hinj (x := y) (y := x) ⟨by linarith [hy.1], by linarith [hy.2]⟩
            ⟨by linarith [hx.1], by linarith [hx.2]⟩ e with rfl | h
          · exact Or.inr (congrArg circlePoint (le_antisymm hy.2 hx.1))
          · rw [abs_of_nonpos (by linarith [hy.2, hx.1])] at h
            linarith [hy.1, hx.2]
      · rintro _ (rfl | rfl)
        · exact ⟨⟨_, right_mem_Icc.2 hR03.le, rfl⟩,
            Or.inl (Or.inl ⟨_, left_mem_Icc.2 h₂.le, rfl⟩)⟩
        · exact ⟨⟨_, left_mem_Icc.2 hR03.le, rfl⟩, Or.inr ⟨_, right_mem_Icc.2 h₁.le, rfl⟩⟩
  -- the band is the cell between the two cuts
  have hMc : Convex ℝ M ∧ IsCompact M ∧ (interior M).Nonempty :=
    ⟨((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm), isCompact_Icc.reProdIm isCompact_Icc,
      ⟨⟨0, (a + b) / 2⟩, by
        rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
        exact ⟨by norm_num, by constructor <;> simp <;> linarith⟩⟩⟩
  have hband : Q '' M = cell ((A₄ ∪ L₁ ∪ A₂) ∪ L₂) := by
    have hJM := isJordanCurve_frontier_of_convex hMc.1 hMc.2.1 hMc.2.2
    have hcM := cell_frontier_of_convex hMc.1 hMc.2.1 hMc.2.2
    rw [← hcM, image_cell_of_injOn hJM (by rwa [hcM]) (by rwa [hcM]),
      show frontier M = (fun v => (⟨v, a⟩ : ℂ)) '' Icc (-(1 / 2)) (1 / 2) ∪
          (fun Z => (⟨-(1 / 2), Z⟩ : ℂ)) '' Icc a b ∪
            (fun v => (⟨v, b⟩ : ℂ)) '' Icc (-(1 / 2)) (1 / 2) ∪
              (fun Z => (⟨1 / 2, Z⟩ : ℂ)) '' Icc a b by
        rw [show M = Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc a b from rfl, Complex.frontier_reProdIm,
          closure_Icc, closure_Icc, frontier_Icc (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num),
          frontier_Icc hab.le]
        ext c
        constructor
        · rintro (⟨hv, hc | hc⟩ | ⟨hc | hc, hZ⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨c.re, hv, Complex.ext rfl hc.symm⟩))
          · exact Or.inl (Or.inr ⟨c.re, hv, Complex.ext rfl hc.symm⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨c.im, hZ, Complex.ext hc.symm rfl⟩))
          · exact Or.inr ⟨c.im, hZ, Complex.ext hc.symm rfl⟩
        · rintro (((⟨v, hv, rfl⟩ | ⟨Z, hZ, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨Z, hZ, rfl⟩)
          · exact Or.inl ⟨hv, Or.inl rfl⟩
          · exact Or.inr ⟨Or.inl rfl, hZ⟩
          · exact Or.inl ⟨hv, Or.inr rfl⟩
          · exact Or.inr ⟨Or.inr rfl, hZ⟩]
    simp only [image_union, image_image, htop, hbot]
    rfl
  -- gluing the three maps
  have hdisc : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, ball_union_sphere]
  have hmid : cell (A₁ ∪ L₁) ∩ Q '' M ⊆ L₁ := by
    exact fun z hz => (congrArg (z ∈ ·) hcut.cell_inter_cell).mp
      ⟨hz.1, hcut₂.cell_right_subset (hband ▸ hz.2)⟩
  have hright : cell (A₃ ∪ L₂) ⊆ cell ((A₂ ∪ A₃ ∪ A₄) ∪ L₁) := hcut₂.cell_left_subset
  set φL : ℂ → ℂ := fun c => ⟨-2 * c.re - 1, c.im⟩ with hφL
  set φR : ℂ → ℂ := fun c => ⟨2 * c.re - 1, c.im⟩ with hφR
  have hφc : Continuous φL ∧ Continuous φR := by
    constructor
    · rw [hφL, show (fun c : ℂ => (⟨-2 * c.re - 1, c.im⟩ : ℂ)) = fun c : ℂ =>
        ((-2 * c.re - 1 : ℝ) : ℂ) + (c.im : ℂ) * Complex.I from
          funext fun c => by apply Complex.ext <;> simp]
      fun_prop
    · rw [hφR, show (fun c : ℂ => (⟨2 * c.re - 1, c.im⟩ : ℂ)) = fun c : ℂ =>
        ((2 * c.re - 1 : ℝ) : ℂ) + (c.im : ℂ) * Complex.I from
          funext fun c => by apply Complex.ext <;> simp]
      fun_prop
  set BL := Icc (-1 : ℝ) (-(1 / 2)) ×ℂ Icc a b with hBL
  set BR := Icc (1 / 2 : ℝ) 1 ×ℂ Icc a b with hBR
  have hmL : φL '' BL = unitBox a b := by
    ext d
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨show 0 ≤ -2 * c.re - 1 by linarith [hc.1.2],
        show -2 * c.re - 1 ≤ 1 by linarith [hc.1.1]⟩, hc.2⟩
    · intro hd
      refine ⟨⟨-(1 + d.re) / 2, d.im⟩, ⟨⟨?_, ?_⟩, hd.2⟩, ?_⟩
      · show (-1 : ℝ) ≤ -(1 + d.re) / 2
        linarith [hd.1.2]
      · show -(1 + d.re) / 2 ≤ -(1 / 2)
        linarith [hd.1.1]
      · apply Complex.ext <;> simp [hφL]
        ring
  have hmR : φR '' BR = unitBox a b := by
    ext d
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨show 0 ≤ 2 * c.re - 1 by linarith [hc.1.1],
        show 2 * c.re - 1 ≤ 1 by linarith [hc.1.2]⟩, hc.2⟩
    · intro hd
      refine ⟨⟨(1 + d.re) / 2, d.im⟩, ⟨⟨?_, ?_⟩, hd.2⟩, ?_⟩
      · show (1 / 2 : ℝ) ≤ (1 + d.re) / 2
        linarith [hd.1.1]
      · show (1 + d.re) / 2 ≤ 1
        linarith [hd.1.2]
      · apply Complex.ext <;> simp [hφR]
        ring
  have hiL : InjOn φL BL := fun c _ d _ h => by
    simp only [hφL, Complex.mk.injEq] at h
    exact Complex.ext (by linarith [h.1]) h.2
  have hiR : InjOn φR BR := fun c _ d _ h => by
    simp only [hφR, Complex.mk.injEq] at h
    exact Complex.ext (by linarith [h.1]) h.2
  have hcL : ContinuousOn (HL ∘ φL) BL :=
    hLc.comp hφc.1.continuousOn (hmL ▸ mapsTo_image _ _)
  have hcR : ContinuousOn (HR ∘ φR) BR :=
    hRc.comp hφc.2.continuousOn (hmR ▸ mapsTo_image _ _)
  have himL : (HL ∘ φL) '' BL = cell (A₁ ∪ L₁) := by rw [image_comp, hmL, hLimg]
  have himR : (HR ∘ φR) '' BR = cell (A₃ ∪ L₂) := by rw [image_comp, hmR, hRimg]
  obtain ⟨k, hkc, hki, hkL, hkM⟩ := exists_glue_of_isClosed
    (isClosed_Icc.reProdIm isClosed_Icc) (isClosed_Icc.reProdIm isClosed_Icc) hcL hQ
    (hLi.comp hiL (hmL ▸ mapsTo_image _ _)) hQi
    (by
      rintro c ⟨hc, hc'⟩
      have hre : c.re = -(1 / 2) := le_antisymm hc.1.2 hc'.1.1
      show HL (φL c) = Q c
      rw [show φL c = ⟨0, c.im⟩ by apply Complex.ext <;> simp [hφL, hre], hLe _ hc.2]
      exact congrArg Q (Complex.ext hre.symm rfl))
    (by
      rw [himL]
      rintro z hz
      obtain ⟨Z, hZ, rfl⟩ := hmid hz
      refine ⟨⟨-(1 / 2), Z⟩, ⟨⟨⟨by norm_num, le_rfl⟩, hZ⟩, hmem hl hZ⟩, ?_⟩
      show HL (φL ⟨-(1 / 2), Z⟩) = el Z
      rw [show φL ⟨-(1 / 2), Z⟩ = ⟨0, Z⟩ by apply Complex.ext <;> simp [hφL], hLe _ hZ])
  obtain ⟨H, hHc, hHi, hHk, hHR⟩ := exists_glue_of_isClosed
    ((isClosed_Icc.reProdIm isClosed_Icc).union (isClosed_Icc.reProdIm isClosed_Icc))
    (isClosed_Icc.reProdIm isClosed_Icc) hkc hcR hki (hRi.comp hiR (hmR ▸ mapsTo_image _ _))
    (by
      rintro c ⟨hc | hc, hc'⟩
      · linarith [hc.1.2, hc'.1.1]
      · have hre : c.re = 1 / 2 := le_antisymm hc.1.2 hc'.1.1
        show k c = HR (φR c)
        rw [hkM hc, show φR c = ⟨0, c.im⟩ by apply Complex.ext <;> simp [hφR, hre],
          hRe _ hc.2]
        exact congrArg Q (Complex.ext hre rfl))
    (by
      rw [image_union, hkL.image_eq, hkM.image_eq, himL, himR]
      rintro z ⟨hz | hz, hz'⟩
      · -- the outer cells meet at most in the first edge, which is disjoint from the second
        have h1 : z ∈ L₁ := hcut.cell_inter_cell ▸ (⟨hz, hright hz'⟩ :
          z ∈ cell (A₁ ∪ L₁) ∩ cell ((A₂ ∪ A₃ ∪ A₄) ∪ L₁))
        have h2 : z ∈ L₂ := hcut₂.cell_inter_cell ▸ (⟨hz', Or.inr (Or.inl (Or.inl (Or.inr h1)))⟩ :
          z ∈ cell (A₃ ∪ L₂) ∩ cell ((A₄ ∪ L₁ ∪ A₂) ∪ L₂))
        exact absurd h1 (disjoint_left.1 hdisj h2)
      · obtain ⟨Z, hZ, rfl⟩ : z ∈ L₂ := hcut₂.cell_inter_cell ▸
          (⟨hz', hband ▸ hz⟩ : z ∈ cell (A₃ ∪ L₂) ∩ cell ((A₄ ∪ L₁ ∪ A₂) ∪ L₂))
        exact ⟨⟨1 / 2, Z⟩, ⟨Or.inr (hmem hr hZ), ⟨⟨le_rfl, by norm_num⟩, hZ⟩⟩,
          hkM (hmem hr hZ)⟩)
  have hsplit : Icc (-1 : ℝ) 1 ×ℂ Icc a b = BL ∪ M ∪ BR := by
    ext c
    constructor
    · rintro ⟨hv, hZ⟩
      rcases le_total c.re (-(1 / 2)) with h | h
      · exact Or.inl (Or.inl ⟨⟨hv.1, h⟩, hZ⟩)
      rcases le_total c.re (1 / 2) with h' | h'
      · exact Or.inl (Or.inr ⟨⟨h, h'⟩, hZ⟩)
      · exact Or.inr ⟨⟨h', hv.2⟩, hZ⟩
    · rintro ((h | h) | h) <;>
        exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
  rw [hsplit]
  have hval : ∀ s ∈ Icc (0 : ℝ) 3, boxLoop a b s ∈ unitBox a b := fun s hs =>
    ((isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_subset
      ((unitBox_facts hab).2.2.2.symm ▸ Or.inl (mem_image_of_mem _ hs) :
        boxLoop a b s ∈ frontier (unitBox a b)))
  refine ⟨H, hHc, hHi, ?_, fun c hc => (hHk (Or.inr hc)).trans (hkM hc), fun s hs => ?_,
    fun s hs => ?_⟩
  · rw [image_union, hHk.image_eq, hHR.image_eq, image_union, hkL.image_eq, hkM.image_eq, himL,
      himR, hband, union_assoc, union_comm (cell ((A₄ ∪ L₁ ∪ A₂) ∪ L₂)), hcut₂.cell_union,
      hcut.cell_union, hdisc]
  · obtain ⟨hs1, hs2⟩ := hval s hs
    set p : ℂ := ⟨-(1 + (boxLoop a b s).re) / 2, (boxLoop a b s).im⟩ with hp
    have hpB : p ∈ BL := by
      refine ⟨⟨?_, ?_⟩, hs2⟩
      · show (-1 : ℝ) ≤ -(1 + (boxLoop a b s).re) / 2
        linarith [hs1.2]
      · show -(1 + (boxLoop a b s).re) / 2 ≤ -(1 / 2)
        linarith [hs1.1]
    rw [hHk (Or.inl hpB), hkL hpB]
    refine Eq.trans (congrArg HL ?_) (hLs s hs)
    apply Complex.ext <;> simp [hφL, hp]
    ring
  · obtain ⟨hs1, hs2⟩ := hval s hs
    set p : ℂ := ⟨(1 + (boxLoop a b s).re) / 2, (boxLoop a b s).im⟩ with hp
    have hpB : p ∈ BR := by
      refine ⟨⟨?_, ?_⟩, hs2⟩
      · show (1 / 2 : ℝ) ≤ (1 + (boxLoop a b s).re) / 2
        linarith [hs1.1]
      · show (1 + (boxLoop a b s).re) / 2 ≤ 1
        linarith [hs1.2]
    rw [hHR hpB]
    refine Eq.trans (congrArg HR ?_) (hRs s hs)
    apply Complex.ext <;> simp [hφR, hp]
    ring

end BordismPresentation.ModularFunctor

end
