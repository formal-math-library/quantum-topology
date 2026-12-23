import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Clamping a coordinate smoothly

For a half-width `g`, a margin `l` and a time in `[0, 1]`, `clamp` is an odd smooth increasing
function that is the identity on `[-g, g]`, moves every point towards zero and at time one brings
everything within a multiple of `l` of `[-g, g]`.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.DiscPlumbing

/-- A smooth increasing function, the identity on the negative half-line, with bounded positive
values. -/
theorem exists_bendDown : ∃ (β : ℝ → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ β ∧ (∀ s ≤ 0, β s = s) ∧
    (∀ s, 0 < deriv β s) ∧ (∀ s, β s < B) ∧ ∀ s, 0 ≤ s → 0 ≤ β s ∧ β s ≤ s := by
  have hdc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdc.continuousOn
  set c : ℝ := 1 / (max C 0 + 1) with hc
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hc0 : 0 < c := by positivity
  set D : ℝ → ℝ := fun s => 1 + c * (s * smoothTransition s) with hD
  have hD1 : ∀ s, 1 ≤ D s := fun s => by
    have : 0 ≤ s * smoothTransition s := by
      rcases le_or_gt s 0 with h | h
      · simp [smoothTransition.zero_of_nonpos h]
      · exact mul_nonneg h.le (smoothTransition.nonneg s)
    simp only [hD, le_add_iff_nonneg_right]
    positivity
  refine ⟨fun s => s / D s, max C 0 + 2, by linarith, ?_, fun s hs => ?_, fun s => ?_, fun s => ?_,
    fun s hs => ?_⟩
  · exact contDiff_id.div (contDiff_const.add
      (contDiff_const.mul (contDiff_id.mul smoothTransition.contDiff)))
      fun s => (zero_lt_one.trans_le (hD1 s)).ne'
  · simp [hD, smoothTransition.zero_of_nonpos hs]
  · have hσ := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
    have hd : HasDerivAt (fun s => s / D s) _ s :=
      (hasDerivAt_id s).div ((((hasDerivAt_id s).mul hσ).const_mul c).const_add 1)
        (zero_lt_one.trans_le (hD1 s)).ne'
    rw [hd.deriv]
    refine div_pos ?_ (pow_pos (zero_lt_one.trans_le (hD1 s)) 2)
    simp only [id_eq, one_mul]
    have key : c * (s ^ 2 * deriv smoothTransition s) < 1 := by
      by_cases h : s ∈ Icc (0 : ℝ) 1
      · have h2 : s ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
        have h3 := (abs_le.1 (hC s h)).2
        have h4 : s ^ 2 * deriv smoothTransition s ≤ max C 0 :=
          (mul_le_mul_of_nonneg_left (h3.trans (le_max_left _ _)) (sq_nonneg s)).trans
            (mul_le_of_le_one_left hM h2)
        calc c * (s ^ 2 * deriv smoothTransition s) ≤ c * max C 0 :=
              mul_le_mul_of_nonneg_left h4 hc0.le
          _ < 1 := by rw [hc, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
      · have he : deriv smoothTransition s = 0 := by
          rcases not_and_or.1 h with h | h <;> push Not at h
          · have he : smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
              filter_upwards [eventually_lt_nhds h] with y hy
              exact smoothTransition.zero_of_nonpos hy.le
            simp [he.deriv_eq]
          · have he : smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
              filter_upwards [eventually_gt_nhds h] with y hy
              exact smoothTransition.one_of_one_le hy.le
            simp [he.deriv_eq]
        simp [he]
    linear_combination key
  · show s / D s < _
    rw [div_lt_iff₀ (zero_lt_one.trans_le (hD1 s))]
    rcases le_or_gt s 1 with h | h
    · calc s ≤ 1 := h
        _ < max C 0 + 2 := by linarith
        _ ≤ (max C 0 + 2) * D s := le_mul_of_one_le_right (by linarith) (hD1 s)
    · simp only [hD, smoothTransition.one_of_one_le h.le, mul_one]
      have hcs : (max C 0 + 1) * (c * s) = s := by rw [hc]; field_simp
      nlinarith [mul_pos hc0 (zero_lt_one.trans h)]
  · exact ⟨div_nonneg hs (zero_le_one.trans (hD1 s)), div_le_self hs (hD1 s)⟩

/-- The function used to bend down a coordinate beyond a half-width. -/
def bendDown : ℝ → ℝ := exists_bendDown.choose

/-- A bound for the values of `bendDown`. -/
def bendBound : ℝ := exists_bendDown.choose_spec.choose

/-- The defining properties of `bendDown`. -/
lemma bendDown_spec : 0 < bendBound ∧ ContDiff ℝ ∞ bendDown ∧ (∀ s ≤ 0, bendDown s = s) ∧
    (∀ s, 0 < deriv bendDown s) ∧ (∀ s, bendDown s < bendBound) ∧
    ∀ s, 0 ≤ s → 0 ≤ bendDown s ∧ bendDown s ≤ s :=
  exists_bendDown.choose_spec.choose_spec

/-- The change that bending down beyond the half-width `g` with margin `l` makes to `y`. -/
def bendShift (g l y : ℝ) : ℝ := l * bendDown ((y - g) / l) - (y - g)

/-- Nothing below the half-width is shifted. -/
lemma bendShift_eq_zero {g l y : ℝ} (hl : 0 < l) (hy : y ≤ g) : bendShift g l y = 0 := by
  rw [bendShift, bendDown_spec.2.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)]
  field_simp
  ring

/-- The smooth clamp of `y` at time `τ` with half-width `g` and margin `l`. -/
def clamp (g l τ y : ℝ) : ℝ := y + τ * (bendShift g l y - bendShift g l (-y))

/-- The clamp is smooth in the half-width, the time and the point. -/
lemma contDiff_clamp (l : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => clamp p.1 l p.2.1 p.2.2 := by
  have hb : ∀ σ : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bendShift p.1 l (σ * p.2.2) := fun σ => by
    refine (contDiff_const.mul (bendDown_spec.2.1.comp ?_)).sub ?_ <;> fun_prop
  have h1 := hb 1
  have h2 := hb (-1)
  simp only [one_mul, neg_mul] at h1 h2
  exact (contDiff_snd.comp contDiff_snd).add ((contDiff_fst.comp contDiff_snd).mul (h1.sub h2))

/-- The clamp is odd. -/
lemma clamp_neg (g l τ y : ℝ) : clamp g l τ (-y) = -clamp g l τ y := by
  simp only [clamp, neg_neg]; ring

/-- Inside the half-width nothing moves. -/
lemma clamp_eq_self {g l : ℝ} (hl : 0 < l) (τ : ℝ) {y : ℝ} (hy : |y| ≤ g) : clamp g l τ y = y := by
  rw [abs_le] at hy
  simp [clamp, bendShift_eq_zero hl hy.2, bendShift_eq_zero hl (neg_le.1 hy.1)]

/-- At time zero nothing moves. -/
lemma clamp_zero (g l y : ℝ) : clamp g l 0 y = y := by simp [clamp]

/-- The clamp has positive derivative. -/
lemma deriv_clamp_pos {g l τ : ℝ} (hg : 0 ≤ g) (hl : 0 < l) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    0 < deriv (clamp g l τ) y := by
  obtain ⟨-, hsm, hneg, hpos, -, -⟩ := bendDown_spec
  have hd : ∀ s, HasDerivAt bendDown (deriv bendDown s) s := fun s =>
    (hsm.differentiable (by simp) s).hasDerivAt
  have hneg' : ∀ s < 0, deriv bendDown s = 1 := fun s hs => by
    have he : bendDown =ᶠ[𝓝 s] id := by
      filter_upwards [eventually_lt_nhds hs] with z hz
      exact hneg z hz.le
    simp [he.deriv_eq]
  have h0 : deriv bendDown 0 = 1 := by
    refine tendsto_nhds_unique
      (((hsm.continuous_deriv (by simp)).tendsto 0).mono_left nhdsWithin_le_nhds :
        Filter.Tendsto (deriv bendDown) (𝓝[<] 0) (𝓝 (deriv bendDown 0))) ?_
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hneg' s hs).symm)
  have hneg'' : ∀ s ≤ 0, deriv bendDown s = 1 := fun s hs =>
    hs.lt_or_eq.elim (hneg' s) fun h => h ▸ h0
  have h1 : HasDerivAt (fun y => (y - g) / l) (1 / l) y :=
    ((hasDerivAt_id y).sub_const g).div_const l
  have h2 : HasDerivAt (fun y => (-y - g) / l) (-1 / l) y :=
    ((hasDerivAt_id y).neg.sub_const g).div_const l
  have hc : HasDerivAt (clamp g l τ) _ y :=
    (hasDerivAt_id y).add
        (((((hd _).comp y h1).const_mul l).sub ((hasDerivAt_id y).sub_const g)).sub
      ((((hd _).comp y h2).const_mul l).sub ((hasDerivAt_id y).neg.sub_const g)) |>.const_mul τ)
  rw [hc.deriv]
  have e1 : l * (deriv bendDown ((y - g) / l) * (1 / l)) = deriv bendDown ((y - g) / l) := by
    field_simp
  have e2 : l * (deriv bendDown ((-y - g) / l) * (-1 / l)) = -deriv bendDown ((-y - g) / l) := by
    field_simp
  rw [e1, e2]
  have key : ∀ {d : ℝ}, 0 < d → 0 < 1 + τ * (d - 1) := fun {d} h => by
    rcases hτ.1.eq_or_lt with h' | h'
    · rw [← h']; simp
    · nlinarith [mul_pos h' h, hτ.2]
  rcases le_total y 0 with hy | hy
  · rw [hneg'' ((y - g) / l) (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)]
    linear_combination key (hpos ((-y - g) / l))
  · rw [hneg'' ((-y - g) / l) (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)]
    linear_combination key (hpos ((y - g) / l))

/-- The clamp is strictly increasing. -/
lemma strictMono_clamp {g l τ : ℝ} (hg : 0 ≤ g) (hl : 0 < l) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    StrictMono (clamp g l τ) :=
  strictMono_of_deriv_pos (deriv_clamp_pos hg hl hτ)

/-- The clamp moves every point towards zero. -/
lemma abs_clamp_le {g l τ : ℝ} (hg : 0 ≤ g) (hl : 0 < l) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |clamp g l τ y| ≤ |y| := by
  suffices h : ∀ y, 0 ≤ y → |clamp g l τ y| ≤ |y| by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · simpa [clamp_neg] using h (-y) (by linarith)
  intro y hy
  rcases le_or_gt y g with hyg | hyg
  · rw [clamp_eq_self hl τ (by rwa [abs_of_nonneg hy])]
  · obtain ⟨-, -, -, -, -, hle⟩ := bendDown_spec
    have hs : 0 ≤ (y - g) / l := div_nonneg (by linarith) hl.le
    obtain ⟨h0, h1⟩ := hle _ hs
    have h1' : l * bendDown ((y - g) / l) ≤ y - g := by
      have := mul_le_mul_of_nonneg_left h1 hl.le
      rwa [mul_div_cancel₀ _ hl.ne'] at this
    have h0' : 0 ≤ l * bendDown ((y - g) / l) := mul_nonneg hl.le h0
    have hval : clamp g l τ y = y + τ * (l * bendDown ((y - g) / l) - (y - g)) := by
      rw [clamp, bendShift_eq_zero hl (show -y ≤ g by linarith), sub_zero, bendShift]
    rw [hval, abs_of_nonneg hy, abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]

/-- At time one everything is within `bendBound` margins of the half-width. -/
lemma abs_clamp_one_lt {g l : ℝ} (hg : 0 ≤ g) (hl : 0 < l) (y : ℝ) :
    |clamp g l 1 y| < g + l * bendBound := by
  obtain ⟨hB, -, -, -, hlt, hle⟩ := bendDown_spec
  suffices h : ∀ y, 0 ≤ y → |clamp g l 1 y| < g + l * bendBound by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · simpa [clamp_neg] using h (-y) (by linarith)
  intro y hy
  rcases le_or_gt y g with hyg | hyg
  · rw [clamp_eq_self hl 1 (by rwa [abs_of_nonneg hy]), abs_of_nonneg hy]
    linarith [mul_pos hl hB]
  · have h0 := mul_nonneg hl.le (hle _ (div_nonneg (show 0 ≤ y - g by linarith) hl.le)).1
    have hval : clamp g l 1 y = g + l * bendDown ((y - g) / l) := by
      rw [clamp, bendShift_eq_zero hl (show -y ≤ g by linarith), sub_zero, bendShift]; ring
    rw [hval, abs_of_nonneg (by linarith)]
    linarith [mul_lt_mul_of_pos_left (hlt ((y - g) / l)) hl]

end Canon.Skein.DiscPlumbing

end
