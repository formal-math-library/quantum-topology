/-
The choice of logarithms in the volume conjecture for closed manifolds.
-/
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.Value
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The choice of logarithms in the Chen–Yang conjecture

A logarithm of a non-zero number is determined up to `2π i ℤ`.  Multiplied by `4π i / r` the
different logarithms have real parts spaced by `8π² / r`, which tends to `0`.  So logarithms `ℓ r`
chosen anew for each `r` can give the limit of `(4π i / r) ℓ r` any real part.  A stronger form of
the conjecture asks for logarithms such that `2π i (ℓ (r + 2) - ℓ r)` has the same limit.  This
determines the real part modulo `4π²`, and there are such logarithms exactly when the quotients of
successive invariants converge to the number that the limit prescribes.

## Main results

* `ConjectureProofs.ChenYang.exists_log_tendsto`: logarithms chosen anew for each `r`.
* `ConjectureProofs.ChenYang.exists_int_eq_of_tendsto_sub`: the condition on the differences
  determines the real part of the limit modulo `4π²`.
* `ConjectureProofs.ChenYang.exists_log_of_tendsto_div`: the logarithms from the quotients.
* `ConjectureProofs.ChenYang.closedVolume_conclusion_of_tendsto_div`: the reduction.
-/

open scoped Manifold ContDiff Real Topology
open Filter

namespace ConjectureProofs.ChenYang

/-- If non-zero numbers grow at the rate `v`, then logarithms of them can be chosen so that
`4π i / r` times them tends to `c + i v`, for an arbitrary real `c`.  So this limit alone says
nothing about the arguments of the numbers. -/
theorem exists_log_tendsto {l : Filter ℕ} (hl : l ≤ atTop) {R : ℕ → ℂ} {v : ℝ}
    (hne : ∀ᶠ r in l, R r ≠ 0)
    (hlim : Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) l (𝓝 v)) (c : ℝ) :
    ∃ ℓ : ℕ → ℂ, (∀ᶠ r in l, Complex.exp (ℓ r) = R r) ∧
      Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) l (𝓝 ((c : ℂ) + v * Complex.I)) := by
  -- the nearest branch to the argument `-c r / 4π`
  let k : ℕ → ℤ := fun r => round ((-(c * r / (4 * π)) - Complex.arg (R r)) / (2 * π))
  refine ⟨fun r => Complex.log (R r) + k r * (2 * π * Complex.I), ?_, ?_⟩
  · filter_upwards [hne] with r hr
    rw [Complex.exp_add, Complex.exp_log hr, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hre : Tendsto (fun r : ℕ =>
        -(4 * π / r * (Complex.arg (R r) + k r * (2 * π)))) l (𝓝 c) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun r =>
        norm_nonneg _) ?_ ((tendsto_const_div_atTop_nhds_zero_nat (4 * π * π)).mono_left hl))
      filter_upwards [hl (eventually_gt_atTop 0)] with r hr
      have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
      have hpi := Real.pi_pos
      have h := abs_sub_round ((-(c * r / (4 * π)) - Complex.arg (R r)) / (2 * π))
      rw [Real.norm_eq_abs, show -(4 * π / r * (Complex.arg (R r) + k r * (2 * π))) - c =
        8 * π * π / r *
          ((-(c * r / (4 * π)) - Complex.arg (R r)) / (2 * π) - (k r : ℝ)) by field_simp; ring,
        abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    have := (((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const Complex.I))
    refine this.congr fun r => ?_
    simp only [Function.comp_apply]
    nth_rewrite 1 [← Complex.re_add_im (Complex.log (R r))]
    rw [Complex.log_re, Complex.log_im]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The filter of the large odd numbers is carried into itself by `r ↦ r + 2`. -/
theorem tendsto_add_two_odd :
    Tendsto (fun r : ℕ => r + 2) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) :=
  tendsto_inf.2 ⟨(tendsto_add_atTop_nat 2).mono_left inf_le_left,
    tendsto_principal.2 (mem_inf_of_right fun r (hr : Odd r) => hr.add_even even_two)⟩

/-- If successive logarithms differ by numbers with a limit, then the quotients of successive
invariants converge. -/
theorem tendsto_div_of_tendsto_sub {R ℓ : ℕ → ℂ} {L : ℂ}
    (hℓ : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r)
    (h : Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 L)) :
    Tendsto (fun r : ℕ => R (r + 2) / R r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (Complex.exp (L / (2 * π * Complex.I)))) := by
  refine ((Complex.continuous_exp.tendsto _).comp (h.div_const (2 * π * Complex.I))).congr' ?_
  filter_upwards [hℓ, tendsto_add_two_odd.eventually hℓ] with r h0 h2
  rw [Function.comp_apply, mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero, Complex.exp_sub, h0, h2]

/-- **The phase is fixed**: the number `c` for which there are logarithms with converging differences
is determined up to a multiple of `4π²`. -/
theorem exists_int_eq_of_tendsto_sub {R ℓ ℓ' : ℕ → ℂ} {c c' v : ℝ}
    (hℓ : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r)
    (h : Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (c + v * Complex.I)))
    (hℓ' : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ' r) = R r)
    (h' : Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ' (r + 2) - ℓ' r))
      (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (c' + v * Complex.I))) :
    ∃ n : ℤ, c' = c + n * (4 * π ^ 2) := by
  have : (atTop ⊓ 𝓟 {r : ℕ | Odd r}).NeBot := by
    rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hU
    exact ⟨2 * N + 1, hN _ (by omega), ⟨N, rfl⟩⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (tendsto_nhds_unique (tendsto_div_of_tendsto_sub hℓ h) (tendsto_div_of_tendsto_sub hℓ' h'))
  refine ⟨n, ?_⟩
  have h1 := congrArg (· * (2 * π * Complex.I)) hn
  simp only [add_mul, div_mul_cancel₀ _ Complex.two_pi_I_ne_zero] at h1
  have h2 := congrArg Complex.re h1
  rw [show (n : ℂ) * (2 * π * Complex.I) * (2 * π * Complex.I) = ((-(n * (4 * π ^ 2)) : ℝ) : ℂ) by
    push_cast
    linear_combination (4 * n * π ^ 2 : ℂ) * Complex.I_sq, Complex.add_re, Complex.ofReal_re] at h2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero] at h2
  linarith

/-- **Logarithms from quotients**: if the quotients of successive numbers tend to
`exp (L / 2πi)`, then there are logarithms `ℓ r` of the numbers such that `2πi (ℓ (r + 2) - ℓ r)`
and `(4πi/r) ℓ r` both tend to `L`. -/
theorem exists_log_of_tendsto_div {R : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun r : ℕ => R (r + 2) / R r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (Complex.exp (L / (2 * π * Complex.I))))) :
    ∃ ℓ : ℕ → ℂ, (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
      Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 L) ∧
      Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 L) := by
  set K : ℂ := L / (2 * π * Complex.I) with hK
  -- the logarithm of the quotient near `K`
  let d : ℕ → ℂ := fun r => K + Complex.log (R (r + 2) / R r * Complex.exp (-K))
  have hq : Tendsto (fun r : ℕ => R (r + 2) / R r * Complex.exp (-K)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 1) := by
    simpa [← Complex.exp_add] using h.mul_const (Complex.exp (-K))
  have hd : Tendsto d (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 K) := by
    simpa using (hq.clog (by simp)).const_add K
  have hne : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R (r + 2) / R r ≠ 0 :=
    h.eventually_ne (Complex.exp_ne_zero _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 hne)
  let r₀ := 2 * N + 1
  have h0 : ∀ k, R (r₀ + 2 * k + 2) / R (r₀ + 2 * k) ≠ 0 := fun k =>
    hN _ (by omega) ⟨N + k, by omega⟩
  let ℓ : ℕ → ℂ := fun r =>
    Complex.log (R r₀) + ∑ j ∈ Finset.range ((r - r₀) / 2), d (r₀ + 2 * j)
  have hℓk : ∀ k, ℓ (r₀ + 2 * k) =
      Complex.log (R r₀) + ∑ j ∈ Finset.range k, d (r₀ + 2 * j) := fun k => by
    simp only [ℓ, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left k two_pos]
  have hexpd : ∀ k, Complex.exp (d (r₀ + 2 * k)) = R (r₀ + 2 * k + 2) / R (r₀ + 2 * k) :=
    fun k => by
    rw [Complex.exp_add, Complex.exp_log (mul_ne_zero (h0 k) (Complex.exp_ne_zero _)), mul_comm,
      mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hexp : ∀ k, Complex.exp (ℓ (r₀ + 2 * k)) = R (r₀ + 2 * k) := fun k => by
    induction k with
    | zero =>
      rw [hℓk, Finset.sum_range_zero, add_zero, mul_zero, add_zero,
        Complex.exp_log fun hz => h0 0 (by simp [hz])]
    | succ k ih =>
      rw [hℓk, Finset.sum_range_succ, ← add_assoc, ← hℓk, Complex.exp_add, ih, hexpd,
        mul_div_cancel₀ _ (fun hz => h0 k (by simp [hz]))]
      rfl
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, ∃ k, r = r₀ + 2 * k := by
    refine eventually_inf_principal.2 (eventually_atTop.2 ⟨r₀, fun r hr ⟨m, hm⟩ => ⟨m - N, ?_⟩⟩)
    simp only [r₀] at hr ⊢
    omega
  refine ⟨ℓ, hev.mono fun r ⟨k, hk⟩ => hk ▸ hexp k, ?_, ?_⟩
  · have hlim := hd.const_mul (2 * π * Complex.I)
    rw [hK, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero] at hlim
    refine hlim.congr' (hev.mono fun r ⟨k, hk⟩ => ?_)
    simp only [hk, show r₀ + 2 * k + 2 = r₀ + 2 * (k + 1) by ring, hℓk, Finset.sum_range_succ]
    ring
  · -- the mean value of the first `k` differences tends to `K`
    have hu : Tendsto (fun k : ℕ => d (r₀ + 2 * k)) atTop (𝓝 K) :=
      hd.comp (tendsto_inf.2 ⟨tendsto_atTop_mono (fun k => (by omega : k ≤ r₀ + 2 * k)) tendsto_id,
        tendsto_principal.2 (Eventually.of_forall fun k => ⟨N + k, by simp only [r₀]; ring⟩)⟩)
    have hg : Tendsto (fun r : ℕ => (r - r₀) / 2) atTop atTop :=
      (Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_sub_atTop_nat r₀)
    have hlim := ((tendsto_const_div_atTop_nhds_zero_nat (4 * π * Complex.I * Complex.log (R r₀))).add
      (((tendsto_const_nhds (x := (1 / 2 : ℂ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((r₀ : ℂ) / 2))).mul
          ((hu.cesaro_smul.comp hg).const_mul (4 * π * Complex.I))))
    have hL : 0 + (1 / 2 - 0) * (4 * π * Complex.I * K) = L := by
      rw [hK]
      field_simp
      ring
    rw [hL] at hlim
    refine (hlim.mono_left inf_le_left).congr' ?_
    filter_upwards [hev, (eventually_gt_atTop r₀).filter_mono inf_le_left] with r ⟨k, hk⟩ hr
    have hk0 : (k : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      omega
    have hr0 : (r₀ + 2 * k : ℂ) ≠ 0 := by
      exact_mod_cast (show r₀ + 2 * k ≠ 0 by omega)
    simp only [Function.comp_apply, hk, hℓk, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left k two_pos,
      Complex.real_smul]
    push_cast
    field_simp
    ring

/-- The exponent `(c + i v) / 2πi` in the form `(v - i c) / 2π`. -/
theorem add_mul_I_div (c v : ℝ) :
    ((c : ℂ) + v * Complex.I) / (2 * π * Complex.I) = (v - c * Complex.I) / (2 * π) := by
  have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination (c : ℂ) * Complex.I_sq

/-- **The conjecture from the quotients**: all that the conjecture claims of the invariants, and the
convergence of the differences of successive logarithms, follow if the quotients of successive ones
tend to `exp ((Vol M - i c) / 2π)`, where `c` is a value of the Chern–Simons invariant. -/
theorem closedVolume_conclusion_of_tendsto_div {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) {c : ℝ} (hc : Hyperbolic.IsChernSimonsInvariant oM c)
    {R : ℕ → ℂ} (h : Tendsto (fun r : ℕ => R (r + 2) / R r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (Complex.exp (((Hyperbolic.volume M).toReal - c * Complex.I) / (2 * π))))) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
      (∃ (ℓ : ℕ → ℂ) (c : ℝ), Hyperbolic.IsChernSimonsInvariant oM c ∧
        (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
        Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I)) ∧
        Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I))) ∧
      Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 (Hyperbolic.volume M).toReal) := by
  rw [← add_mul_I_div] at h
  obtain ⟨ℓ, hℓ, hd, ht⟩ := exists_log_of_tendsto_div h
  refine ⟨hℓ.mono fun r hr => hr ▸ Complex.exp_ne_zero _, ⟨ℓ, c, hc, hℓ, hd, ht⟩, ?_⟩
  have him := (Complex.continuous_im.tendsto _).comp ht
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add] at him
  refine him.congr' (hℓ.mono fun r hr => ?_)
  simp only [Function.comp_apply]
  rw [← hr, Complex.norm_exp, Real.log_exp,
    show (4 * π * Complex.I / r * ℓ r : ℂ) = ((4 * π / r : ℝ) : ℂ) * (Complex.I * ℓ r) by
      push_cast; ring, Complex.im_ofReal_mul, Complex.I_mul_im]

end ConjectureProofs.ChenYang
