/-
A loop with a corner cut at a crossing of two curves.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Crossings
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Params

/-!
# Cutting a corner

A loop which turns from one curve into another at a crossing is homotopic to a loop which agrees
with it outside a short interval and there runs on a straight segment in a chart at the crossing,
off both curves.

## Main results

* `NormalSurfaces.Conjugacy.exists_cutCorner`: the new loop.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The straight segments between an axis path through a crossing and the segment which cuts
its corner stay in a small chart. -/
theorem abs_mix_le {s u η k : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ η) :
    |(1 - s) * (4 * min u 0 * k) + s * (2 * (u - η) * k)| ≤ 4 * η * |k| ∧
      |(1 - s) * (4 * max u 0 * k) + s * (2 * (u + η) * k)| ≤ 4 * η * |k| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  constructor
  · have : |(1 - s) * (4 * min u 0) + s * (2 * (u - η))| ≤ 4 * η := by
      have hm : -η ≤ min u 0 ∧ min u 0 ≤ 0 := ⟨le_min h1 (by linarith), min_le_right _ _⟩
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2, hm.1, hm.2]
    calc _ = |(1 - s) * (4 * min u 0) + s * (2 * (u - η))| * |k| := by rw [← abs_mul]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg k)
  · have : |(1 - s) * (4 * max u 0) + s * (2 * (u + η))| ≤ 4 * η := by
      have hm : 0 ≤ max u 0 ∧ max u 0 ≤ η := ⟨le_max_right _ _, max_le h2 (by linarith)⟩
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2, hm.1, hm.2]
    calc _ = |(1 - s) * (4 * max u 0) + s * (2 * (u + η))| * |k| := by rw [← abs_mul]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg k)

/-- The segments which cut a corner close enough lie in the ball. -/
theorem mix_mem_ball {s u η ρ k l : ℝ} (hη : 0 < η) (hρ : η * (8 * (1 + |k| + |l|)) ≤ ρ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ η) :
    ((1 - s) * (4 * min u 0 * k) + s * (2 * (u - η) * k),
      (1 - s) * (4 * max u 0 * l) + s * (2 * (u + η) * l)) ∈ Metric.ball (0 : ℝ × ℝ) ρ := by
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt ((abs_mix_le hs hu).1.trans_lt (by nlinarith [abs_nonneg k, abs_nonneg l]))
    ((abs_mix_le hs hu).2.trans_lt (by nlinarith [abs_nonneg k, abs_nonneg l]))

/-- **The cut corner.**  A loop which runs from `c` to `d` through a crossing is homotopic to one
which agrees with it outside a short interval about that time and there is injective, off both
curves and inside a given neighbourhood of the crossing. -/
theorem exists_cutCorner (o : ManifoldOrientation (𝓡 2) F) {c d : SimpleClosedCurve (𝓡 2) F}
    (ht : c.IsTransverse d) {x₂ y₂ k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hcd : c x₂ = d y₂)
    {V : Set F} (hV : IsOpen V) (hV₂ : c x₂ ∈ V) {e : ℝ → F} (hec : Continuous e)
    (he : e 0 = e 1) (hle : ∀ u ∈ Icc (-(1 / 4) : ℝ) 0, e (1 / 4 + u) = c (x₂ + 4 * u * k))
    (hge : ∀ u ∈ Icc (0 : ℝ) (1 / 4), e (1 / 4 + u) = d (y₂ + 4 * u * l)) :
    ∃ (η : ℝ) (f : ℝ → F), 0 < η ∧ η ≤ 1 / 8 ∧ Continuous (f ∘ Int.fract) ∧
      LoopHomotopic (e ∘ Int.fract) (f ∘ Int.fract) ∧
      (∀ t, t ∉ Ioo (1 / 4 - η) (1 / 4 + η) → f t = e t) ∧
      InjOn f (Ioo (1 / 4 - η) (1 / 4 + η)) ∧
      ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η), f t ∉ c.range ∧ f t ∉ d.range ∧ f t ∈ V := by
  obtain ⟨Φ, ρ, hρ, hinjΦ, hΦc, hΦd, hball⟩ := exists_cornerChart o ht hcd hV hV₂
  set η : ℝ := min (1 / 8) (ρ / (8 * (1 + |k| + |l|))) with hη
  have hden : 0 < 8 * (1 + |k| + |l|) := by positivity
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hρ hden)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηρ : η * (8 * (1 + |k| + |l|)) ≤ ρ := (le_div_iff₀ hden).1 (min_le_right _ _)
  set K : ℝ → ℝ → ℝ × ℝ := fun s u =>
    ((1 - s) * (4 * min u 0 * k) + s * (2 * (u - η) * k),
      (1 - s) * (4 * max u 0 * l) + s * (2 * (u + η) * l)) with hK
  have hKball : ∀ {s u}, s ∈ Icc (0 : ℝ) 1 → |u| ≤ η → K s u ∈ Metric.ball (0 : ℝ × ℝ) ρ :=
    fun hs hu => mix_mem_ball hη0 hηρ hs hu
  have haxis : ∀ u, |u| ≤ η → Φ (K 0 u) = e (1 / 4 + u) := by
    intro u hu
    have hb := hKball (s := 0) ⟨le_rfl, zero_le_one⟩ hu
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    obtain ⟨hb1, hb2⟩ := max_lt_iff.1 hb
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    rcases le_or_gt u 0 with hu0 | hu0
    · simp only [hK, sub_zero, one_mul, zero_mul, add_zero, min_eq_left hu0, max_eq_right hu0,
        mul_zero] at hb1 ⊢
      rw [hΦc _ hb1, hle u ⟨by linarith, hu0⟩]
    · simp only [hK, sub_zero, one_mul, zero_mul, add_zero, min_eq_right hu0.le,
        max_eq_left hu0.le, mul_zero] at hb2 ⊢
      rw [hΦd _ hb2, hge u ⟨hu0.le, by linarith⟩]
  set G : ℝ → ℝ → F := fun s t => if |t - 1 / 4| ≤ η then
    Φ (K (max 0 (min 1 s)) (t - 1 / 4)) else e t with hG
  have hs01 : ∀ s : ℝ, max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hout : ∀ s {t}, η ≤ |t - 1 / 4| → G s t = e t := by
    intro s t ht
    simp only [hG]
    split_ifs with h
    · rw [show t = 1 / 4 + (t - 1 / 4) by ring, ← haxis _ h, add_sub_cancel_left]
      refine congrArg Φ ?_
      rcases (abs_eq hη0.le).1 (le_antisymm h ht) with h' | h' <;> rw [h']
      · simp only [hK, min_eq_right hη0.le, max_eq_left hη0.le]
        ext <;> ring
      · simp only [hK, min_eq_left (neg_nonpos.2 hη0.le), max_eq_right (neg_nonpos.2 hη0.le)]
        ext <;> ring
    · rfl
  have hGc : Continuous (uncurry G) := by
    refine continuous_if_le (f := fun q : ℝ × ℝ => |q.2 - 1 / 4|) (g := fun _ => η)
      (f' := fun q => Φ (K (max 0 (min 1 q.1)) (q.2 - 1 / 4))) (g' := fun q => e q.2)
      (by fun_prop) continuous_const ?_ (hec.comp continuous_snd).continuousOn fun q hq => ?_
    · exact (show ContinuousOn Φ (Metric.ball 0 ρ) from fun q hq =>
        (hball q hq).1.continuousAt.continuousWithinAt).comp
          (show Continuous fun q : ℝ × ℝ => K (max 0 (min 1 q.1)) (q.2 - 1 / 4) by
            simp only [hK]; fun_prop).continuousOn fun q hq => hKball (hs01 _) hq
    · have := hout q.1 (t := q.2) hq.ge
      simp only [hG, if_pos hq.le] at this
      exact this
  have hG0 : ∀ t, G 0 t = e t := fun t => by
    simp only [hG]
    split_ifs with h
    · rw [min_eq_right zero_le_one, max_self, haxis _ h]
      congr 1
      ring
    · rfl
  have hends : ∀ s, G s 0 = G s 1 := fun s => by
    rw [hout s (by rw [abs_of_neg (by norm_num)]; linarith),
      hout s (by rw [abs_of_pos (by norm_num)]; linarith), he]
  have hmid : ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η), G 1 t = Φ (K 1 (t - 1 / 4)) ∧
      K 1 (t - 1 / 4) ∈ Metric.ball (0 : ℝ × ℝ) ρ ∧
      K 1 (t - 1 / 4) = (2 * (t - 1 / 4 - η) * k, 2 * (t - 1 / 4 + η) * l) := by
    intro t ht
    have hlt : |t - 1 / 4| ≤ η := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, hKball ⟨zero_le_one, le_rfl⟩ hlt, by simp [hK]⟩
    simp only [hG, if_pos hlt]
    norm_num
  refine ⟨η, G 1, hη0, hη8,
    (hGc.comp (Continuous.prodMk_right 1)).continuousOn.comp_fract'' (hends 1), ?_, fun t ht => ?_,
    fun t ht t' ht' eq => ?_, fun t ht => ?_⟩
  · exact ⟨fun q => G q.1 (Int.fract q.2), ContinuousOn.comp_fract
      (f := fun (q : ℝ × ℝ) t => G q.1 t)
      ((hGc.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2))).continuousOn)
      continuous_snd (fun q => hends q.1), fun t => hG0 _, fun t => rfl, fun s t => by simp⟩
  · exact hout 1 (le_of_not_gt fun h => ht
      ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)
  · obtain ⟨h, hb, hv⟩ := hmid t ht
    obtain ⟨h', hb', hv'⟩ := hmid t' ht'
    rw [h, h'] at eq
    have := congrArg Prod.fst (hinjΦ hb hb' eq)
    rw [hv, hv'] at this
    linarith [mul_right_cancel₀ hk this]
  · obtain ⟨h, hb, hv⟩ := hmid t ht
    obtain ⟨-, -, hN, hc', hd'⟩ := hball _ hb
    refine ⟨?_, ?_, h ▸ hN⟩
    · rintro ⟨s, hs⟩
      have := hc' s (hs.trans h)
      rw [hv] at this
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith [ht.1])) hl this
    · rintro ⟨s, hs⟩
      have := hd' s (hs.trans h)
      rw [hv] at this
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith [ht.2])) hk this

end NormalSurfaces.Conjugacy

end
