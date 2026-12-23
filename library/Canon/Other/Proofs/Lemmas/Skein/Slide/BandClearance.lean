import Canon.Other.Proofs.Lemmas.Skein.Slide.FingerPath
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The room above a band

The annulus below the curve at the side `x = 1` of a band leaves room above it: near the band only
the side itself is met by the raised curves. A closed set that misses the band misses a thin slab
about it.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Slide

/-- A vector of space is no shorter than its height. -/
lemma abs_apply_le_norm (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

namespace SlideData

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)

/-- The raised part of the band keeps away from the thin annulus below its side. -/
theorem exists_clearance :
    ∃ σ ∈ Ioc 0 D.width, ∃ η ∈ Ioc (0 : ℝ) 2, ∀ s ∈ Ioc 0 σ, ∀ t, ∀ q ∈ bandCube,
      |q 1| ≤ 19 / 10 → q 2 ∈ Icc 0 η → D.φ q ≠ D.b t - s • D.vb t := by
  let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[1, 2 - 16 * t, 0]
  have hpc : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hqc : Continuous fun w : (ℝ × ℝ) × ℝ × ℝ × ℝ => !₂[w.2.2.1, w.2.2.2, w.1.2] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hev : ∀ᶠ σ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 ×ˢ Icc (-(19 / 10) : ℝ) (19 / 10),
        0 < σ.1 → 0 ≤ σ.2 → D.φ !₂[u.2.1, u.2.2, σ.2] ≠ D.b u.1 - σ.1 • D.vb u.1 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun u hu => ?_
    set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[u.2.1, u.2.2, 0] with hq₀
    by_cases he : D.φ q₀ = D.b u.1
    · obtain ⟨hx, hy⟩ : u.2.1 = 1 ∧ |u.2.2| ≤ 19 / 10 := by
        refine ⟨?_, abs_le.2 hu.2.2⟩
        have := (D.cube_b u.1 q₀ (fun i => ?_) he).1
        · simpa [q₀] using this
        · fin_cases i <;>
            simp [q₀, abs_le, hu.2.1.1, hu.2.1.2]
          exact ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
      obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
      have ht : u.1 = (2 - u.2.2) / 16 := by
        have hf := D.fract_eq_of_b_side (t := u.1) (y := u.2.2) (by linarith [abs_le.2 hu.2.2])
          (by rw [← he, hq₀, hx])
        rw [(Int.fract_eq_self.2 ⟨by linarith, by linarith⟩ :
          Int.fract ((2 - u.2.2) / 16) = (2 - u.2.2) / 16)] at hf
        rcases hu.1.2.lt_or_eq with h1 | h1
        · rwa [Int.fract_eq_self.2 ⟨hu.1.1, h1⟩] at hf
        · rw [h1, Int.fract_one] at hf
          linarith
      have hp₀ : p u.1 = q₀ := by
        simp only [p, hq₀, hx, ht]
        congr 1
        ring_nf
      set L := fderiv ℝ D.φ q₀
      obtain ⟨c, hc, hb⟩ := L.toLinearMap.exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 (D.injective_fderiv q₀))
      have hb' : ∀ v, ‖v‖ ≤ (c : ℝ) * ‖L v‖ := fun v => by
        simpa using hb.le_mul_dist v 0
      have hcpos : (0 : ℝ) < c := hc
      have hstrict : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 (q₀, q₀),
          ‖D.φ x.1 - D.φ x.2 - L (x.1 - x.2)‖ ≤ 1 / (8 * c) * ‖x.1 - x.2‖ :=
        ((D.smooth_chart.contDiffAt (x := q₀)).hasStrictFDerivAt (by simp)).isLittleO.bound
          (by positivity)
      have hZ : ∀ᶠ q in 𝓝 q₀,
          ‖chartVertical D.φ q - L (EuclideanSpace.single 2 1)‖ ≤ 1 / (8 * c) := by
        filter_upwards [(contDiff_chartVertical D.smooth_chart).continuous.continuousAt (x := q₀)
          |>.eventually_mem (Metric.closedBall_mem_nhds _ (show 0 < 1 / (8 * (c : ℝ)) by
            positivity))] with q hq
        simpa [dist_eq_norm, chartVertical] using hq
      have hw : Tendsto (fun w : (ℝ × ℝ) × ℝ × ℝ × ℝ => (!₂[w.2.2.1, w.2.2.2, w.1.2], p w.2.1))
          (𝓝 ((0, 0), u)) (𝓝 (q₀, q₀)) :=
        (hqc.prodMk (hpc.comp (continuous_fst.comp continuous_snd))).tendsto'
          ((0, 0), u) _ (by simp [hq₀, hp₀])
      have hT : ∀ᶠ w : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 ((0, 0), u), w.2.1 ∈ Icc (0 : ℝ) (1 / 4) :=
        ((continuous_fst.comp continuous_snd).tendsto _).eventually
          (Icc_mem_nhds (show 0 < u.1 by rw [ht]; linarith)
            (show u.1 < 1 / 4 by rw [ht]; linarith))
      filter_upwards [hw.eventually hstrict,
        (tendsto_snd.comp (hw.trans (nhds_prod_eq (x := q₀) (y := q₀)).le)).eventually hZ, hT]
        with w h₁ h₂ h₃ hs hz e
      simp only [Function.comp_apply] at h₂
      obtain ⟨eb, ev⟩ := D.side_b w.2.1 h₃
      set q := !₂[w.2.2.1, w.2.2.2, w.1.2] with hq
      set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      set v := q - p w.2.1 + w.1.1 • e₂ with hv
      have hL : L v = -(D.φ q - D.φ (p w.2.1) - L (q - p w.2.1)) -
          w.1.1 • (chartVertical D.φ (p w.2.1) - L e₂) := by
        have e' : D.φ q = D.φ (p w.2.1) - w.1.1 • chartVertical D.φ (p w.2.1) := by
          rw [e, eb, ev]
        rw [hv, map_add, map_smul, e', smul_sub]
        abel
      have hvz : w.1.1 ≤ ‖v‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (abs_apply_le_norm v 2))
        simp [hv, hq, p, e₂]
        exact hz
      have hqp : ‖q - p w.2.1‖ ≤ ‖v‖ + w.1.1 := by
        calc ‖q - p w.2.1‖ = ‖v - w.1.1 • e₂‖ := by rw [hv, add_sub_cancel_right]
          _ ≤ _ := (norm_sub_le _ _).trans
            (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; simp [e₂])
      have hLv : ‖L v‖ ≤ 1 / (8 * c) * (‖v‖ + 2 * w.1.1) := by
        rw [hL]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        have := mul_le_mul_of_nonneg_left hqp (show (0 : ℝ) ≤ 1 / (8 * c) by positivity)
        have := mul_le_mul_of_nonneg_left h₂ hs.le
        linarith
      have h8 : ‖v‖ ≤ (‖v‖ + 2 * w.1.1) / 8 := by
        refine (hb' v).trans ((mul_le_mul_of_nonneg_left hLv hcpos.le).trans_eq ?_)
        field_simp
      linarith
    · have ho : IsOpen {w : (ℝ × ℝ) × ℝ × ℝ × ℝ |
          D.φ !₂[w.2.2.1, w.2.2.2, w.1.2] ≠ D.b w.2.1 - w.1.1 • D.vb w.2.1} :=
        isOpen_ne_fun (D.smooth_chart.continuous.comp hqc)
          ((D.smooth_b.continuous.comp (continuous_fst.comp continuous_snd)).sub
            ((continuous_fst.comp continuous_fst).smul
              (D.smooth_vb.continuous.comp (continuous_fst.comp continuous_snd))))
      filter_upwards [ho.mem_nhds (show ((((0 : ℝ), (0 : ℝ)), u) : (ℝ × ℝ) × ℝ × ℝ × ℝ) ∈ _ by
        simpa [hq₀] using he)] with w hw _ _
      exact hw
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min D.width (r / 2), ⟨lt_min D.width_pos (half_pos hr), min_le_left _ _⟩,
    min 2 (r / 2), ⟨lt_min two_pos (half_pos hr), min_le_left _ _⟩, fun s hs t q hq hy hz => ?_⟩
  have e : q = !₂[q 0, q 1, q 2] := PiLp.ext fun i => by fin_cases i <;> rfl
  have hper : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3), Function.Periodic f 1 →
      f t = f (Int.fract t) := fun f hf => by
    rw [← Int.self_sub_floor, show t - (⌊t⌋ : ℤ) = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one],
      hf.sub_int_mul_eq]
  have h₁ := hr' (y := (s, q 2)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hs.1,
      abs_of_nonneg hz.1]
    exact max_lt (by linarith [hs.2.trans (min_le_right _ _)])
      (by linarith [hz.2.trans (min_le_right _ _)])) (Int.fract t, q 0, q 1)
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (hq 0), abs_le.1 hy⟩ hs.1 hz.1
  rw [e, hper _ D.periodic_b, hper _ D.periodic_vb]
  exact h₁

end SlideData

end Canon.Skein.Slide
