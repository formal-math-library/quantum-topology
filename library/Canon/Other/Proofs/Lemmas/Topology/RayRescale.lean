import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rescaling along rays

Two continuous lengths on the fibres of a product with a normed space that are homogeneous along
rays and exceed a third one are exchanged by a homeomorphism that keeps each ray, is linear on it
inside the first unit ball and the identity outside the third.

## Main definitions

* `Canon.rayFactor`: the factor of the rescaling as a function of the three lengths.

## Main results

* `Canon.exists_rayRescale`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factor along its ray by which a point with the three lengths `a`, `b`, `n` is moved. -/
def rayFactor (a b n : ℝ) : ℝ := 1 + (a / b - 1) * max 0 (min 1 ((1 - n) / (a - n)))

/-- The share of the rescaling at a point between the first unit sphere and the third. -/
private def rescaleShare (g N : X × E → ℝ) (p : X × E) : ℝ :=
  max 0 (min 1 ((1 - N p) / (g p - N p)))

/-- The rescaling along rays. -/
private def rayRescale (g g' N : X × E → ℝ) (p : X × E) : X × E :=
  (p.1, (1 + (g p / g' p - 1) * rescaleShare g N p) • p.2)

variable {g g' N : X × E → ℝ}

private theorem pos_factor {a b n : ℝ} (hn : 0 < n) (ha : n < a) (hb : n < b) :
    0 < 1 + (a / b - 1) * max 0 (min 1 ((1 - n) / (a - n))) := by
  have h1 : 0 < a / b := div_pos (hn.trans ha) (hn.trans hb)
  set t := max 0 (min 1 ((1 - n) / (a - n)))
  have t0 : 0 ≤ t := le_max_left _ _
  have t1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rcases t1.lt_or_eq with h | h
  · nlinarith [mul_nonneg t0 h1.le]
  · rw [h]; linarith

private theorem rayRescale_cases {a b n : ℝ} (hn : 0 < n) (ha : n < a) (hb : n < b) :
    let c := 1 + (a / b - 1) * max 0 (min 1 ((1 - n) / (a - n)))
    (a ≤ 1 → c = a / b) ∧ (1 ≤ n → c = 1) ∧
      (1 < a → 1 < c * b) ∧
      1 + (b / a - 1) * max 0 (min 1 ((1 - c * n) / (c * b - c * n))) = c⁻¹ := by
  intro c
  have han : 0 < a - n := sub_pos.2 ha
  have hb0 : 0 < b := hn.trans hb
  have ha0 : 0 < a := hn.trans ha
  have hc : 0 < c := pos_factor hn ha hb
  have hbn : 0 < c * b - c * n := by
    rw [← mul_sub]; exact mul_pos hc (sub_pos.2 hb)
  by_cases h1 : a ≤ 1
  · have ht : max 0 (min 1 ((1 - n) / (a - n))) = 1 := by
      rw [min_eq_left ((one_le_div han).2 (by linarith)), max_eq_right zero_le_one]
    have e : c = a / b := by simp [c, ht]
    have hcb : c * b = a := by rw [e, div_mul_cancel₀ _ hb0.ne']
    refine ⟨fun _ => e, fun h => absurd h (by linarith), fun h => absurd h (not_lt.2 h1), ?_⟩
    rw [min_eq_left ((one_le_div hbn).2 (by linarith)), max_eq_right zero_le_one, e]
    field_simp
    ring
  push Not at h1
  by_cases h2 : 1 ≤ n
  · have ht : max 0 (min 1 ((1 - n) / (a - n))) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) han.le))
    have e : c = 1 := by simp [c, ht]
    refine ⟨fun h => absurd h (not_le.2 h1), fun _ => e, fun _ => by rw [e]; linarith, ?_⟩
    simp only [e, one_mul, inv_one]
    rw [max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))]
    ring
  push Not at h2
  set t := (1 - n) / (a - n) with htdef
  have t0 : 0 < t := div_pos (by linarith) han
  have t1 : t < 1 := (div_lt_one han).2 (by linarith)
  have htt : max 0 (min 1 t) = t := by rw [min_eq_right t1.le, max_eq_right t0.le]
  have et : t * (a - n) = 1 - n := div_mul_cancel₀ _ han.ne'
  have e : c = 1 + (a / b - 1) * t := by simp only [c, ← htdef, htt]
  have ecb : c * b = 1 + (b - n) * (1 - t) := by
    rw [e]; field_simp; linear_combination et
  have hn1 : c * n ≤ 1 := by
    have : c * b * n ≤ b := by rw [ecb]; nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 t1)]
    nlinarith
  refine ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h (not_le.2 h2),
    fun _ => by rw [ecb]; nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 t1)], ?_⟩
  have hle : (1 - c * n) / (c * b - c * n) ≤ 1 := (div_le_one hbn).2 (by
    rw [ecb]; nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 t1)])
  rw [min_eq_right hle, max_eq_right (div_nonneg (by linarith) hbn.le)]
  have key : (c - 1) * a * (b - n) + (b - a) * (1 - c * n) = 0 := by
    rw [e]; field_simp; linear_combination (b * (a - b)) * et
  clear_value c
  have hbn' : b - n ≠ 0 := (sub_pos.2 hb).ne'
  rw [show c * b - c * n = c * (b - n) by ring]
  field_simp
  linear_combination key

variable [FiniteDimensional ℝ E]

private theorem continuous_rayRescale (hg : Continuous g) (hg' : Continuous g')
    (hN : Continuous N) (hgs : ∀ x e (c : ℝ), 0 ≤ c → g (x, c • e) = c * g (x, e))
    (hgs' : ∀ x e (c : ℝ), 0 ≤ c → g' (x, c • e) = c * g' (x, e))
    (hpos : ∀ x e, e ≠ 0 → 0 < N (x, e) ∧ N (x, e) < g (x, e) ∧ N (x, e) < g' (x, e)) :
    Continuous (rayRescale g g' N) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine continuous_iff_continuousAt.2 fun p => continuousAt_fst.prodMk ?_
  by_cases hp : p.2 = 0
  · obtain ⟨M, hM⟩ : ∃ M, ∀ u ∈ sphere (0 : E) 1, |g (p.1, u) / g' (p.1, u)| ≤ M := by
      refine ((isCompact_sphere _ _).exists_bound_of_continuousOn
        (f := fun u => g (p.1, u) / g' (p.1, u)) fun u hu => ?_).imp fun M h u hu => h u hu
      have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
      have := hpos p.1 u hu0
      exact ((hg.comp (Continuous.prodMk_right p.1)).continuousAt.div
        (hg'.comp (Continuous.prodMk_right p.1)).continuousAt
          (this.1.trans this.2.2).ne').continuousWithinAt
    have hev : ∀ᶠ x in 𝓝 p.1, ∀ u ∈ sphere (0 : E) 1, |g (x, u) / g' (x, u)| < M + 1 := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu => ?_
      have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
      have := hpos p.1 u hu0
      exact ((hg.continuousAt.div hg'.continuousAt (this.1.trans this.2.2).ne').abs).eventually
        (gt_mem_nhds (show |g (p.1, u) / g' (p.1, u)| < M + 1 by linarith [hM u hu]))
    rw [ContinuousAt, hp, smul_zero]
    refine squeeze_zero_norm' (a := fun q : X × E => (|M + 1| + 2) * ‖q.2‖) ?_
      (by simpa [hp, Pi.smul_def] using ((continuous_snd.norm).const_smul (|M + 1| + 2)).tendsto p)
    filter_upwards [continuousAt_fst.eventually hev] with q hq
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne q.2 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hu : ‖q.2‖⁻¹ • q.2 ∈ sphere (0 : E) 1 := by simp [norm_smul, h0]
    have e : g q / g' q = g (q.1, ‖q.2‖⁻¹ • q.2) / g' (q.1, ‖q.2‖⁻¹ • q.2) := by
      rw [hgs _ _ _ (by positivity), hgs' _ _ _ (by positivity),
        mul_div_mul_left _ _ (by positivity)]
    have hb := (hq _ hu).le.trans (le_abs_self _)
    rw [← e] at hb
    have t0 : 0 ≤ rescaleShare g N q := le_max_left _ _
    have t1 : rescaleShare g N q ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hb' := abs_le.1 hb
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 (abs_nonneg (M + 1))]
  · have h := hpos p.1 p.2 hp
    refine ContinuousAt.smul ?_ continuousAt_snd
    refine continuousAt_const.add (((hg.continuousAt.div hg'.continuousAt ?_).sub
      continuousAt_const).mul (continuousAt_const.max (continuousAt_const.min
        ((continuousAt_const.sub hN.continuousAt).div (hg.continuousAt.sub hN.continuousAt) ?_))))
    · exact ne_of_gt (h.1.trans h.2.2)
    · exact sub_ne_zero.2 (ne_of_gt h.2.1)

/-- **Rescaling along rays.** A homeomorphism keeps the rays, carries the length `g` to `g'` on the
unit ball of `g` and is the identity outside that of `N` and where `g` and `g'` agree. -/
theorem exists_rayRescale (hg : Continuous g) (hg' : Continuous g') (hN : Continuous N)
    (hgs : ∀ x e (c : ℝ), 0 ≤ c → g (x, c • e) = c * g (x, e))
    (hgs' : ∀ x e (c : ℝ), 0 ≤ c → g' (x, c • e) = c * g' (x, e))
    (hNs : ∀ x e (c : ℝ), 0 ≤ c → N (x, c • e) = c * N (x, e))
    (hpos : ∀ x e, e ≠ 0 → 0 < N (x, e) ∧ N (x, e) < g (x, e) ∧ N (x, e) < g' (x, e)) :
    ∃ Φ : X × E ≃ₜ X × E, (∀ p, ∃ c : ℝ, 0 < c ∧ Φ p = (p.1, c • p.2)) ∧
      (∀ p, g p ≤ 1 → g' (Φ p) = g p) ∧ (∀ p, 1 < g p → 1 < g' (Φ p)) ∧
      (∀ p, 1 ≤ N p ∨ g p = g' p → Φ p = p) ∧
      ∀ p, Φ p = (p.1, rayFactor (g p) (g' p) (N p) • p.2) := by
  have hzero : ∀ (f : X × E → ℝ), (∀ x e (c : ℝ), 0 ≤ c → f (x, c • e) = c * f (x, e)) →
      ∀ x, f (x, 0) = 0 := fun f hf x => by simpa using hf x 0 0 le_rfl
  have left : ∀ {a b : X × E → ℝ}, (∀ x e (c : ℝ), 0 ≤ c → a (x, c • e) = c * a (x, e)) →
      (∀ x e (c : ℝ), 0 ≤ c → b (x, c • e) = c * b (x, e)) →
      (∀ x e, e ≠ 0 → 0 < N (x, e) ∧ N (x, e) < a (x, e) ∧ N (x, e) < b (x, e)) →
      ∀ p, rayRescale b a N (rayRescale a b N p) = p := fun {a b} ha hb h ⟨x, e⟩ => by
    rcases eq_or_ne e 0 with rfl | he
    · simp [rayRescale]
    obtain ⟨h0, h1, h2⟩ := h x e he
    have hc := pos_factor h0 h1 h2
    have key := (rayRescale_cases h0 h1 h2).2.2.2
    simp only [rayRescale, rescaleShare, ha x e _ hc.le, hb x e _ hc.le, hNs x e _ hc.le,
      mul_div_mul_left _ _ hc.ne', Prod.mk.injEq, true_and, smul_smul]
    rw [key, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨⟨⟨rayRescale g g' N, rayRescale g' g N, left hgs hgs' hpos,
    left hgs' hgs fun x e he => ⟨(hpos x e he).1, (hpos x e he).2.2, (hpos x e he).2.1⟩⟩,
    continuous_rayRescale hg hg' hN hgs hgs' hpos,
    continuous_rayRescale hg' hg hN hgs' hgs fun x e he =>
      ⟨(hpos x e he).1, (hpos x e he).2.2, (hpos x e he).2.1⟩⟩, fun ⟨x, e⟩ => ?_,
    fun ⟨x, e⟩ h => ?_, fun ⟨x, e⟩ h => ?_, fun ⟨x, e⟩ h => ?_, fun p => rfl⟩
  · rcases eq_or_ne e 0 with rfl | he
    · exact ⟨1, one_pos, by simp [rayRescale]⟩
    exact ⟨_, pos_factor (hpos x e he).1 (hpos x e he).2.1 (hpos x e he).2.2, rfl⟩
  all_goals change _ at h ⊢
  · rcases eq_or_ne e 0 with rfl | he
    · simp [rayRescale, hzero g hgs, hzero g' hgs']
    obtain ⟨h0, h1, h2⟩ := hpos x e he
    show g' (rayRescale g g' N (x, e)) = _
    simp only [rayRescale, rescaleShare, hgs' x e _ (pos_factor h0 h1 h2).le]
    rw [(rayRescale_cases h0 h1 h2).1 h, div_mul_cancel₀ _ (h0.trans h2).ne']
  · rcases eq_or_ne e 0 with rfl | he
    · exact absurd h (by rw [hzero g hgs]; norm_num)
    obtain ⟨h0, h1, h2⟩ := hpos x e he
    show 1 < g' (rayRescale g g' N (x, e))
    simp only [rayRescale, rescaleShare, hgs' x e _ (pos_factor h0 h1 h2).le]
    exact (rayRescale_cases h0 h1 h2).2.2.1 h
  · show rayRescale g g' N (x, e) = _
    rcases eq_or_ne e 0 with rfl | he
    · simp [rayRescale]
    obtain ⟨h0, h1, h2⟩ := hpos x e he
    rcases h with h | h
    · rw [rayRescale, show 1 + (g (x, e) / g' (x, e) - 1) * rescaleShare g N (x, e) = 1 from
        (rayRescale_cases h0 h1 h2).2.1 h, one_smul]
    · rw [rayRescale, h, div_self (h0.trans h2).ne', sub_self, zero_mul, add_zero, one_smul]

end Canon

end
