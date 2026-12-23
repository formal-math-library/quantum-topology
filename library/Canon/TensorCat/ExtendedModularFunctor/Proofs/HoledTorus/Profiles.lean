/-
Two functions on the circle from which the push of a hole is built.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Shear

/-!
# Profiles of the push

The *slide* is a function on the circle which is zero near `-1/4` and `-1/2` at `1/2`; the map
`x ↦ x + slide x` of the line is increasing.  The *level* is one near `1/4` and zero near `-1/4`.

## Main definitions

* `StatementNotions.HoledTorus.slide`, `StatementNotions.HoledTorus.level`

## Main results

* `StatementNotions.HoledTorus.strictMono_add_slide`
* `StatementNotions.HoledTorus.level_mem`
-/

open Set
open BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

theorem coe_eq_coe_of_sub_eq {a b : ℝ} (n : ℤ) (h : a - b = n) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [h, zsmul_eq_mul, mul_one]⟩

/-! ### The slide -/

/-- The slide over one period. -/
def slideProfile (x : ℝ) : ℝ :=
  min 0 (min (10 / 3 * (x + 7 / 20)) (-(10 / 13) * (x + 3 / 20)))

/-- The slide, a function on the circle. -/
def slide : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIco 1 (-(1 / 2)) slideProfile

theorem slideProfile_neg_half : slideProfile (-(1 / 2)) = -(1 / 2) := by
  norm_num [slideProfile]

theorem slideProfile_half : slideProfile (1 / 2) = -(1 / 2) := by
  norm_num [slideProfile]

theorem continuous_slide : Continuous slide := by
  refine AddCircle.liftIco_continuous ?_ (Continuous.continuousOn ?_)
  · rw [slideProfile_neg_half, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, slideProfile_half]
  · unfold slideProfile
    fun_prop

theorem slide_coe {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    slide (x : AddCircle (1 : ℝ)) = slideProfile x := by
  have key : ∀ y ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1), slide (y : AddCircle (1 : ℝ)) =
      slideProfile y := fun y hy => AddCircle.liftIco_coe_apply hy
  rcases hx.2.eq_or_lt with rfl | h
  · rw [coe_eq_coe_of_sub_eq (b := -(1 / 2)) 1 (by norm_num), slideProfile_half,
      key _ ⟨le_rfl, by norm_num⟩, slideProfile_neg_half]
  · exact key x ⟨hx.1, by linarith⟩

theorem slide_half : slide ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -(1 / 2) :=
  (slide_coe ⟨by norm_num, le_rfl⟩).trans slideProfile_half

/-- The slide is zero near `-1/4`. -/
theorem slide_eq_zero {x : ℝ} (hx : |x + 1 / 4| ≤ 1 / 10) : slide (x : AddCircle (1 : ℝ)) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [slide_coe ⟨by linarith, by linarith⟩]
  exact min_eq_left (le_min (by linarith) (by linarith))

theorem strictMono_add_slide : StrictMono fun x : ℝ => x + slide (x : AddCircle (1 : ℝ)) := by
  let f : AddConstMap ℝ ℝ 1 1 := ⟨fun x => x + slide (x : AddCircle (1 : ℝ)), fun x => by
    rw [coe_eq_coe_of_sub_eq (a := x + 1) (b := x) 1 (by simp)]
    ring⟩
  refine (AddConstMapClass.strictMono_iff_Icc (f := f) one_pos (-(1 / 2))).2 fun x hx y hy h => ?_
  show x + slide (x : AddCircle (1 : ℝ)) < y + slide (y : AddCircle (1 : ℝ))
  rw [slide_coe ⟨hx.1, by linarith [hx.2]⟩, slide_coe ⟨hy.1, by linarith [hy.2]⟩]
  simp only [slideProfile, ← min_add_add_left]
  exact min_lt_min (by linarith) (min_lt_min (by linarith) (by linarith))

/-! ### The level -/

/-- The level, a function on the circle. -/
def level (b : AddCircle (1 : ℝ)) : ℝ :=
  1 / 2 + stepGap (1 / 10) (b - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) - stepGap (1 / 10) b

theorem continuous_level : Continuous level := by
  have h := continuous_stepGap (δ := 1 / 10) (by norm_num) (by norm_num)
  exact (continuous_const.add (h.comp (continuous_id.sub continuous_const))).sub h

theorem level_coe_of_lt {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1 / 2) :
    level (s : AddCircle (1 : ℝ)) = bandStep (1 / 10) (s + 1 / 2) - bandStep (1 / 10) s := by
  rw [level, ← AddCircle.coe_sub, coe_eq_coe_of_sub_eq (b := s + 1 / 2) (-1) (by push_cast; ring),
    stepGap_coe ⟨by linarith, by linarith⟩, stepGap_coe ⟨h0, by linarith⟩]
  ring

theorem level_coe_of_le {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s < 1) :
    level (s : AddCircle (1 : ℝ)) = 1 + bandStep (1 / 10) (s - 1 / 2) - bandStep (1 / 10) s := by
  rw [level, ← AddCircle.coe_sub, stepGap_coe ⟨by linarith, by linarith⟩,
    stepGap_coe ⟨by linarith, h1⟩]
  ring

theorem level_mem (b : AddCircle (1 : ℝ)) : level b ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = b :=
    ⟨_, by simpa using (AddCircle.equivIco (1 : ℝ) 0 b).2, AddCircle.coe_equivIco⟩
  have h : ∀ t, bandStep (1 / 10) t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rcases lt_or_ge s (1 / 2) with h1 | h1
  · rw [level_coe_of_lt hs.1 h1]
    rcases le_total s (2 / 5) with h2 | h2
    · rw [bandStep_of_le (s := s) (by norm_num) (by linarith), sub_zero]
      exact h _
    · rw [bandStep_of_ge (s := s + 1 / 2) (by norm_num) (by linarith)]
      exact ⟨by linarith [(h s).2], by linarith [(h s).1]⟩
  · rw [level_coe_of_le h1 hs.2]
    rcases le_total s (3 / 5) with h2 | h2
    · rw [bandStep_of_le (s := s - 1 / 2) (by norm_num) (by linarith)]
      exact ⟨by linarith [(h s).2], by linarith [(h s).1]⟩
    · rw [bandStep_of_ge (s := s) (by norm_num) (by linarith), add_sub_cancel_left]
      exact h _

theorem level_eq_one {y : ℝ} (hy : |y - 1 / 4| ≤ 1 / 10) : level (y : AddCircle (1 : ℝ)) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rw [level_coe_of_lt (by linarith) (by linarith), bandStep_of_ge (by norm_num) (by linarith),
    bandStep_of_le (by norm_num) (by linarith), sub_zero]

theorem level_eq_zero {y : ℝ} (hy : |y + 1 / 4| ≤ 1 / 10) : level (y : AddCircle (1 : ℝ)) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rw [coe_eq_coe_of_sub_eq (b := y + 1) (-1) (by push_cast; ring),
    level_coe_of_le (by linarith) (by linarith), bandStep_of_le (by norm_num) (by linarith),
    bandStep_of_ge (by norm_num) (by linarith)]
  norm_num

end StatementNotions.HoledTorus

end
