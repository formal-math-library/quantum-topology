import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smoothed paths of frames

A continuous family over a compact space of paths of frames is replaced by one that is continuously
differentiable along the paths, keeps their ends and, where it is wanted, a given smooth path.

## Main statements

* `Canon.Skein.RibbonLevel.exists_smooth_frames`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

/-- The path through the values at the multiples of `1 / N`, smooth in between. -/
def stepPath (N : ℕ) (R : ℝ → Point × Point) (ρ : ℝ) : Point × Point :=
  R 0 + ∑ k ∈ Finset.range N,
    Real.smoothTransition (N * ρ - k) • (R ((k + 1) / N) - R (k / N))

/-- The derivative of `stepPath`. -/
def stepPathDeriv (N : ℕ) (R : ℝ → Point × Point) (ρ : ℝ) : Point × Point :=
  ∑ k ∈ Finset.range N,
    (deriv Real.smoothTransition (N * ρ - k) * N) • (R ((k + 1) / N) - R (k / N))

lemma hasDerivAt_stepPath (N : ℕ) (R : ℝ → Point × Point) (ρ : ℝ) :
    HasDerivAt (stepPath N R) (stepPathDeriv N R ρ) ρ := by
  refine (HasDerivAt.fun_sum fun k _ => ?_).const_add _
  have h : HasDerivAt (fun x => Real.smoothTransition ((N : ℝ) * x - k))
      (deriv Real.smoothTransition (N * ρ - k) * N) ρ :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp ρ
      (by simpa using ((hasDerivAt_id ρ).const_mul (N : ℝ)).sub_const (k : ℝ))
  exact h.smul_const _

lemma stepPath_eq {N j : ℕ} (hj : j < N) {R : ℝ → Point × Point} {ρ : ℝ}
    (hρ : ρ ∈ Icc ((j : ℝ) / N) ((j + 1) / N)) :
    stepPath N R ρ = R (j / N) +
      Real.smoothTransition (N * ρ - j) • (R ((j + 1) / N) - R (j / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hlo : (j : ℝ) ≤ N * ρ := by
    have := (div_le_iff₀ hN).1 hρ.1; linarith
  have hhi : N * ρ ≤ j + 1 := by
    have := (le_div_iff₀ hN).1 hρ.2; linarith
  have hlow : ∀ k ∈ Finset.range j, Real.smoothTransition (N * ρ - k) •
      (R ((k + 1) / N) - R (k / N)) = R (((k + 1 : ℕ) : ℝ) / N) - R ((k : ℝ) / N) := fun k hk => by
    have : ((k : ℝ) + 1) ≤ j := by exact_mod_cast Finset.mem_range.1 hk
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    push_cast; rfl
  have hhigh : ∀ k ∈ Finset.Ico (j + 1) N, Real.smoothTransition (N * ρ - k) •
      (R ((k + 1) / N) - R (k / N)) = 0 := fun k hk => by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  rw [stepPath, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ,
    Finset.sum_congr rfl hlow, Finset.sum_range_sub (fun k : ℕ => R ((k : ℝ) / N)),
    Finset.sum_eq_zero hhigh]
  simp only [Nat.cast_zero, zero_div, add_zero]
  abel

lemma stepPath_zero {N : ℕ} (R : ℝ → Point × Point) : stepPath N R 0 = R 0 := by
  simp [stepPath, Real.smoothTransition.zero_of_nonpos]

lemma stepPath_one {N : ℕ} (hN : 0 < N) (R : ℝ → Point × Point) : stepPath N R 1 = R 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have hM : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [stepPath_eq (lt_add_one j) ⟨?_, ?_⟩]
  · push_cast
    rw [mul_one, add_sub_cancel_left, Real.smoothTransition.one, one_smul, div_self hM]
    abel
  · push_cast; exact (div_le_one (by positivity)).2 (by linarith)
  · push_cast; exact (one_le_div (by positivity)).2 le_rfl

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- Families of paths of frames are smoothed, keeping the ends and, where `w` is one, the path
`f`. -/
theorem exists_smooth_frames {R : A → ℝ → Point × Point}
    (hR : Continuous fun p : A × ℝ => R p.1 p.2)
    (hi : ∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(R a ρ).1, (R a ρ).2])
    {w : A → ℝ} (hw : Continuous w) (hw₀ : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    {f f' : ℝ → Point × Point} (hf : ∀ ρ, HasDerivAt f (f' ρ) ρ) (hf' : Continuous f')
    (hwf : ∀ a, w a ≠ 0 → ∀ ρ ∈ Icc (0 : ℝ) 1, R a ρ = f ρ) :
    ∃ F F' : A → ℝ → Point × Point,
      (∀ a ρ, HasDerivAt (F a) (F' a ρ) ρ) ∧ Continuous (fun p : A × ℝ => F p.1 p.2) ∧
      Continuous (fun p : A × ℝ => F' p.1 p.2) ∧
      (∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(F a ρ).1, (F a ρ).2]) ∧
      (∀ a, F a 0 = R a 0 ∧ F a 1 = R a 1) ∧ (∀ a, w a = 1 → F a = f) ∧
      ∀ a, w a = 0 → (∀ ρ ∈ Icc (0 : ℝ) 1, R a ρ = R a 0) → ∀ ρ, F a ρ = R a 0 := by
  have ho : IsOpen {p : Point × Point | LinearIndependent ℝ ![p.1, p.2]} :=
    isOpen_setOfPred_linearIndependent.preimage
      (f := fun p : Point × Point => ![p.1, p.2]) (by fun_prop)
  have hK : IsCompact ((univ : Set A) ×ˢ Icc (0 : ℝ) 1) := isCompact_univ.prod isCompact_Icc
  obtain ⟨η, hη, hsub⟩ := (hK.image hR).exists_thickening_subset_open ho
    (by rintro _ ⟨p, hp, rfl⟩; exact hi p.1 p.2 hp.2)
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set A) ×ˢ Icc (0 : ℝ) 1,
      dist (R p.1 (p.2 + h)) (R p.1 p.2) < η := by
    refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : Continuous fun z : ℝ × (A × ℝ) => dist (R z.2.1 (z.2.2 + z.1)) (R z.2.1 z.2.2) :=
      (hR.comp (f := fun z : ℝ × (A × ℝ) => (z.2.1, z.2.2 + z.1)) (by fun_prop)).dist
        (hR.comp continuous_snd)
    exact (hc.continuousAt (x := (0, p))).eventually (Iio_mem_nhds (by simpa using hη))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN₀ : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
  have hN₁ : 0 < N := by exact_mod_cast hN₀
  have hnear : ∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1, dist (stepPath N (R a) ρ) (R a ρ) < η := by
    intro a ρ hρ
    obtain ⟨j, hj, hjρ⟩ : ∃ j < N, ρ ∈ Icc ((j : ℝ) / N) ((j + 1) / N) := by
      refine ⟨min (N - 1) ⌊(N : ℝ) * ρ⌋₊, by omega, ?_, ?_⟩
      · rw [div_le_iff₀ hN₀]
        refine le_trans ?_ (mul_comm (N : ℝ) ρ).le
        exact le_trans (by exact_mod_cast min_le_right _ _)
          (Nat.floor_le (mul_nonneg hN₀.le hρ.1))
      · rw [le_div_iff₀ hN₀]
        rcases le_total (N - 1) ⌊(N : ℝ) * ρ⌋₊ with h | h
        · rw [min_eq_left h, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
          nlinarith [hρ.2]
        · rw [min_eq_right h]
          have := Nat.lt_floor_add_one ((N : ℝ) * ρ)
          linarith
    rw [stepPath_eq hj hjρ]
    have hstep : 1 / (N : ℝ) < δ := by rwa [one_div_lt hN₀ hδ]
    have e : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := by ring
    have hb : ∀ x, x ∈ Icc ((j : ℝ) / N) ((j + 1) / N) → dist (R a x) (R a ρ) < η := fun x hx => by
      have := hball (y := x - ρ) ?_ (a, ρ) ⟨trivial, hρ⟩
      · simpa using this
      · rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hx.1, hx.2, hjρ.1, hjρ.2]
    have hle : (j : ℝ) / N ≤ (j + 1) / N := by rw [e]; linarith [one_div_pos.2 hN₀]
    refine mem_ball_iff_norm'.1 ?_ |> fun h => by rwa [dist_comm, dist_eq_norm]
    exact (convex_ball (R a ρ) η).add_smul_sub_mem (Metric.mem_ball.2 (hb _ ⟨le_rfl, hle⟩))
      (Metric.mem_ball.2 (hb _ ⟨hle, le_rfl⟩))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun ρ => (hf ρ).continuousAt
  refine ⟨fun a ρ => (1 - w a) • stepPath N (R a) ρ + w a • f ρ,
    fun a ρ => (1 - w a) • stepPathDeriv N (R a) ρ + w a • f' ρ,
    fun a ρ => (((hasDerivAt_stepPath N (R a) ρ).fun_const_smul (1 - w a)).fun_add
      ((hf ρ).fun_const_smul (w a))),
    ?_, ?_, fun a ρ hρ => ?_, fun a => ⟨?_, ?_⟩, fun a h => funext fun ρ => by simp [h],
    fun a h hc ρ => ?_⟩
  · unfold stepPath
    have := hR
    fun_prop
  · unfold stepPathDeriv
    have := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have := hR
    fun_prop
  · refine hsub (Metric.mem_thickening_iff.2 ⟨R a ρ, ⟨(a, ρ), ⟨trivial, hρ⟩, rfl⟩, ?_⟩)
    have h1 : f ρ = R a ρ ∨ w a = 0 := by
      rcases eq_or_ne (w a) 0 with h | h
      exacts [Or.inr h, Or.inl (hwf a h ρ hρ).symm]
    rcases h1 with h | h
    · exact convex_ball (R a ρ) η (Metric.mem_ball.2 (hnear a ρ hρ))
        (show f ρ ∈ Metric.ball (R a ρ) η by simp [h, hη]) (sub_nonneg.2 (hw₀ a).2) (hw₀ a).1
        (sub_add_cancel 1 (w a))
    · simpa [h] using hnear a ρ hρ
  · rcases eq_or_ne (w a) 0 with h | h
    · simp [h, stepPath_zero]
    · simp only [stepPath_zero, ← hwf a h 0 (left_mem_Icc.2 zero_le_one)]
      rw [← add_smul, sub_add_cancel, one_smul]
  · rcases eq_or_ne (w a) 0 with h | h
    · simp [h, stepPath_one hN₁]
    · simp only [stepPath_one hN₁, ← hwf a h 1 (right_mem_Icc.2 zero_le_one)]
      rw [← add_smul, sub_add_cancel, one_smul]
  · simp only [h, sub_zero, one_smul, zero_smul, add_zero, stepPath]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    rw [hc _ ⟨by positivity, (div_le_one hN₀).2 (by linarith)⟩,
      hc _ ⟨by positivity, (div_le_one hN₀).2 (by linarith)⟩, sub_self, smul_zero]

end Canon.Skein.RibbonLevel

end
