import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving the two ends of an interval

An affine parametrisation of an interval is deformed so that each end moves by a given amount and
the parametrisation stays a translate of the old one near each end. When the ends move little the
deformed parametrisation is still increasing.

## Main definitions

* `Canon.slide`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- The affine path from `a₀` to `b₀`, its start carried to `a` and its end to `b` by translations
that are faded out towards the other end. -/
def slide (a₀ b₀ a b t : ℝ) : ℝ :=
  a₀ + (b₀ - a₀) * t + Real.smoothTransition (3 - 4 * t) * (a - a₀) +
    Real.smoothTransition (4 * t - 1) * (b - b₀)

variable {a₀ b₀ a b t : ℝ}

lemma slide_eq_start (ht : t ≤ 1 / 4) : slide a₀ b₀ a b t = a + (b₀ - a₀) * t := by
  rw [slide, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma slide_eq_stop (ht : 3 / 4 ≤ t) : slide a₀ b₀ a b t = b + (b₀ - a₀) * (t - 1) := by
  rw [slide, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

@[simp] lemma slide_zero : slide a₀ b₀ a b 0 = a := by
  rw [slide_eq_start (by norm_num)]; ring

@[simp] lemma slide_one : slide a₀ b₀ a b 1 = b := by
  rw [slide_eq_stop (by norm_num)]; ring

lemma contDiff_slide (a₀ b₀ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => slide a₀ b₀ q.1 q.2.1 q.2.2 := by
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  unfold slide
  exact ((contDiff_const.add (contDiff_const.mul contDiff_snd.snd)).add
    ((h.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd.snd))).mul
      (contDiff_fst.sub contDiff_const))).add
    ((h.comp ((contDiff_const.mul contDiff_snd.snd).sub contDiff_const)).mul
      (contDiff_snd.fst.sub contDiff_const))

/-- When the ends move little the deformed parametrisation has positive derivative everywhere. -/
lemma exists_slide_deriv_pos (h : a₀ < b₀) :
    ∃ δ > 0, ∀ a b, |a - a₀| ≤ δ → |b - b₀| ≤ δ → ∀ t, 0 < deriv (slide a₀ b₀ a b) t := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv Real.smoothTransition x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    have h0 : deriv Real.smoothTransition x = 0 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          eventually_of_mem (Iio_mem_nhds hx0) fun y hy =>
            Real.smoothTransition.zero_of_nonpos hy.le
        rw [e.deriv_eq, deriv_const]
      · have hx1 : 1 < x := not_le.1 fun h' => hx ⟨hx0, h'⟩
        have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          eventually_of_mem (Ioi_mem_nhds hx1) fun y hy =>
            Real.smoothTransition.one_of_one_le hy.le
        rw [e.deriv_eq, deriv_const]
    simp [h0]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨(b₀ - a₀) / (8 * C + 1), div_pos (by linarith) (by positivity), fun a b ha hb t => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => Real.smoothTransition (3 - 4 * t))
      (deriv Real.smoothTransition (3 - 4 * t) * -4) t :=
    (hd _).hasDerivAt.comp t (by simpa using ((hasDerivAt_id t).const_mul 4).const_sub 3)
  have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition (4 * t - 1))
      (deriv Real.smoothTransition (4 * t - 1) * 4) t :=
    (hd _).hasDerivAt.comp t (by simpa using ((hasDerivAt_id t).const_mul 4).sub_const 1)
  have h3 : HasDerivAt (slide a₀ b₀ a b)
      ((b₀ - a₀) + deriv Real.smoothTransition (3 - 4 * t) * -4 * (a - a₀) +
        deriv Real.smoothTransition (4 * t - 1) * 4 * (b - b₀)) t :=
    (((hasDerivAt_const_mul (b₀ - a₀)).const_add a₀).add (h1.mul_const _)).add (h2.mul_const _)
  rw [h3.deriv]
  set δ := (b₀ - a₀) / (8 * C + 1) with hδ
  have e : δ * (8 * C + 1) = b₀ - a₀ := div_mul_cancel₀ _ (by positivity)
  have p : ∀ u v : ℝ, |u| ≤ C → |v| ≤ δ → -(C * δ) ≤ u * v := fun u v hu hv =>
    (abs_le.1 ((abs_mul u v).trans_le (mul_le_mul hu hv (abs_nonneg v) hC0))).1
  have p1 := p (-deriv Real.smoothTransition (3 - 4 * t)) (a - a₀) (by simpa using hC _) ha
  have p2 := p (deriv Real.smoothTransition (4 * t - 1)) (b - b₀) (hC _) hb
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  nlinarith

end Canon

end
