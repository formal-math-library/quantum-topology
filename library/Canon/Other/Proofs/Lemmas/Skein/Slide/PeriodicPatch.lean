import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Changing a periodic curve on the first quarter of its period

A periodic curve changed on the first quarter of its period to a curve that agrees with it near
both ends of the quarter is smooth, and stays smooth in a parameter of the change.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Slide

variable {X : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The periodic curve that is `g` on the first quarter and `f` elsewhere. -/
def periodicPatch (g f : ℝ → X) (t : ℝ) : X :=
  if Int.fract t < 1 / 4 then g (Int.fract t) else f t

/-- On the first quarter the changed curve is the new one. -/
lemma periodicPatch_of_mem {g f : ℝ → X} {t : ℝ} (h : t ∈ Ico (0 : ℝ) (1 / 4)) :
    periodicPatch g f t = g t := by
  rw [periodicPatch, Int.fract_eq_self.2 ⟨h.1, h.2.trans (by norm_num)⟩, if_pos h.2]

/-- The changed curve of a periodic one is periodic. -/
lemma periodic_periodicPatch {g f : ℝ → X} (hf : Function.Periodic f 1) :
    Function.Periodic (periodicPatch g f) 1 := fun t => by
  rw [periodicPatch, periodicPatch, Int.fract_add_one, hf]

omit [NormedSpace ℝ P] in
/-- Near the point zero and the whole last three quarters the changed curve is the old one. -/
lemma periodicPatch_eventuallyEq {g f : P → ℝ → X} {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 4)
    (hf : ∀ p, Function.Periodic (f p) 1)
    (h : ∀ p, ∀ t ∈ Icc (0 : ℝ) (1 / 4), t ≤ κ ∨ 1 / 4 - κ ≤ t → g p t = f p t) (p₀ : P) {t₀ : ℝ}
    (ht : Int.fract t₀ = 0 ∨ 1 / 4 ≤ Int.fract t₀) :
    (fun q : P × ℝ => periodicPatch (g q.1) (f q.1) q.2) =ᶠ[𝓝 (p₀, t₀)]
      fun q => f q.1 q.2 := by
  have hd : ∀ᶠ t in 𝓝 t₀, Int.fract t ≤ κ ∨ 1 / 4 - κ ≤ Int.fract t := by
    rcases ht with ht | ht
    · have hn : (⌊t₀⌋ : ℝ) = t₀ := by rw [Int.fract] at ht; linarith
      filter_upwards [Ioo_mem_nhds (show t₀ - κ < t₀ by linarith)
        (show t₀ < t₀ + κ by linarith)] with t ht'
      rcases le_or_gt t₀ t with h' | h'
      · left
        rw [(Int.fract_eq_iff.2 ⟨by linarith [ht'.1, ht'.2], by linarith [ht'.1, ht'.2],
          ⟨⌊t₀⌋, by rw [hn]; ring⟩⟩ : Int.fract t = t - t₀)]
        linarith [ht'.2]
      · right
        rw [(Int.fract_eq_iff.2 ⟨by linarith [ht'.1], by linarith,
          ⟨⌊t₀⌋ - 1, by push_cast; rw [hn]; ring⟩⟩ : Int.fract t = t - t₀ + 1)]
        linarith [ht'.1]
    · have h1 := Int.fract_lt_one t₀
      set c := min κ (1 - Int.fract t₀)
      have hc : 0 < c := lt_min hκ (by linarith)
      filter_upwards [Ioo_mem_nhds (show t₀ - c < t₀ by linarith)
        (show t₀ < t₀ + c by linarith)] with t ht'
      have hc₁ : c ≤ κ := min_le_left _ _
      have hc₂ : c ≤ 1 - Int.fract t₀ := min_le_right _ _
      right
      rw [(Int.fract_eq_iff.2 ⟨by linarith [ht'.1], by linarith [ht'.2],
        ⟨⌊t₀⌋, by rw [← Int.self_sub_fract t₀]; ring⟩⟩ : Int.fract t = t - t₀ + Int.fract t₀)]
      linarith [ht'.1]
  filter_upwards [(continuous_snd.tendsto (p₀, t₀)).eventually hd] with q hq
  rw [periodicPatch]
  split_ifs with hlt
  · rw [h q.1 _ ⟨Int.fract_nonneg _, hlt.le⟩ hq, show Int.fract q.2 = q.2 - (⌊q.2⌋ : ℤ) * 1 from
      by rw [Int.fract, mul_one], (hf q.1).sub_int_mul_eq]
  · rfl

omit [NormedSpace ℝ P] in
/-- Inside the first quarter the changed curve is a translate of the new one. -/
lemma periodicPatch_eventuallyEq_new {g f : P → ℝ → X} (p₀ : P) {t₀ : ℝ}
    (h₀ : 0 < Int.fract t₀) (h₁ : Int.fract t₀ < 1 / 4) :
    (fun q : P × ℝ => periodicPatch (g q.1) (f q.1) q.2) =ᶠ[𝓝 (p₀, t₀)]
      fun q => g q.1 (q.2 - ⌊t₀⌋) := by
  have hd : ∀ᶠ t : ℝ in 𝓝 t₀, Int.fract t = t - ⌊t₀⌋ ∧ t - ⌊t₀⌋ < 1 / 4 := by
    rw [Int.fract] at h₀ h₁
    filter_upwards [Ioo_mem_nhds (show (⌊t₀⌋ : ℝ) < t₀ by linarith)
      (show t₀ < (⌊t₀⌋ : ℝ) + 1 / 4 by linarith)] with t ht
    exact ⟨Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2], ⟨⌊t₀⌋, by ring⟩⟩,
      by linarith [ht.2]⟩
  filter_upwards [(continuous_snd.tendsto (p₀, t₀)).eventually hd] with q hq
  rw [periodicPatch, hq.1, if_pos hq.2]

/-- The changed curve is smooth jointly in the time and a parameter of the change. -/
lemma contDiff_periodicPatch {g f : P → ℝ → F} {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 4)
    (hg : ContDiff ℝ ∞ fun q : P × ℝ => g q.1 q.2) (hf : ContDiff ℝ ∞ fun q : P × ℝ => f q.1 q.2)
    (hp : ∀ p, Function.Periodic (f p) 1)
    (h : ∀ p, ∀ t ∈ Icc (0 : ℝ) (1 / 4), t ≤ κ ∨ 1 / 4 - κ ≤ t → g p t = f p t) :
    ContDiff ℝ ∞ fun q : P × ℝ => periodicPatch (g q.1) (f q.1) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨p₀, t₀⟩ => ?_
  by_cases ht : Int.fract t₀ = 0 ∨ 1 / 4 ≤ Int.fract t₀
  · exact hf.contDiffAt.congr_of_eventuallyEq (periodicPatch_eventuallyEq hκ hκ' hp h p₀ ht)
  · simp only [not_or, not_le] at ht
    refine ContDiffAt.congr_of_eventuallyEq ?_ (periodicPatch_eventuallyEq_new p₀
      (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm ht.1)) ht.2)
    exact (hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt

end Canon.Skein.Slide
