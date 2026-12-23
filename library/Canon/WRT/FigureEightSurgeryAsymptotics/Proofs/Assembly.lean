/-
From the lattice sum to the asymptotics of the invariants.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.DoubleSum
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# The invariants from the lattice sum

An asymptotic formula for the lattice sum at the saddle passes to the opposite slope by
conjugation, and gives that of the normalised invariant: the prefactors are a power of the level, a
constant and phases of rate a multiple of `π²`, up to a factor `1 + O(1/r)`.

## Main results

* `WRT.FigureEightAsymptotics.HasLatticeAsymptotic.neg`: the opposite slope.
* `WRT.FigureEightAsymptotics.HasLatticeAsymptotic.exists_isBigO`: the normalised invariant.
* `WRT.FigureEightAsymptotics.ne_zero_and_tendsto_log_norm`: non-vanishing and growth.
-/

noncomputable section

open Complex Filter Asymptotics
open scoped Real Topology ComplexConjugate Manifold

namespace WRT.FigureEightAsymptotics

/-- The lattice sum of the slope `p` is `γ exp (r Φ / 4π) (1 + O(1/r))`, `γ ≠ 0`. -/
def HasLatticeAsymptotic (p : ℤ) (Φ : ℂ) : Prop :=
  ∃ γ : ℂ, γ ≠ 0 ∧
    (fun r : ℕ => latticeSum p r / (γ * cexp (r * Φ / (4 * π))) - 1)
      =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹

/-- The asymptotics for the slope `-p` is the conjugate of that for `p`. -/
theorem HasLatticeAsymptotic.neg {p : ℤ} {Φ : ℂ} (h : HasLatticeAsymptotic p Φ) :
    HasLatticeAsymptotic (-p) (conj Φ) := by
  obtain ⟨γ, hγ, hO⟩ := h
  refine ⟨-conj γ, by simpa using hγ, IsBigO.of_norm_left (hO.norm_left.congr' ?_ .rfl)⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with r hr
  conv_rhs => rw [← Complex.norm_conj]
  congr 1
  simp [latticeSum_neg, ← Complex.exp_conj, map_div₀, map_ofNat, neg_div_neg_eq]

/-- Two sequences tending to `1` at the rate `1/r` have a product doing so. -/
theorem isBigO_mul_sub_one {a b : ℕ → ℂ}
    (ha : (fun r => a r - 1) =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹)
    (hb : (fun r => b r - 1) =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹) :
    (fun r => a r * b r - 1) =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹ := by
  have hinv : (fun r : ℕ => (r : ℝ)⁻¹) =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun _ => (1 : ℝ) :=
    (tendsto_inv_atTop_nhds_zero_nat.mono_left inf_le_left).isBigO_one ℝ
  have hab := (ha.mul (hb.trans hinv)).congr_right fun r => mul_one _
  exact ((hab.add ha).add hb).congr_left fun r => by ring

/-- The quotient of the level and the sine of the value on the 3-sphere. -/
theorem isBigO_sqrt_div_sin :
    (fun r : ℕ => ((Real.sqrt r / (2 * Real.sin (2 * π / r)) /
        ((r : ℝ) ^ (3 / 2 : ℝ) / (4 * π)) : ℝ) : ℂ) - 1)
      =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹ := by
  refine IsBigO.of_bound (8 * π) ((eventually_ge_atTop 8).filter_mono inf_le_left |>.mono
    fun r hr => ?_)
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  set x := 2 * π / r with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hr0]
    have : (8 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [Real.pi_le_four]
  have hlo := Real.sin_gt_sub_cube hx0
  have hhi := (Real.sin_lt hx0).le
  have hsin : 0 < Real.sin x := by nlinarith [pow_le_one₀ hx0.le hx1 (n := 2)]
  have e : Real.sqrt r / (2 * Real.sin x) / ((r : ℝ) ^ (3 / 2 : ℝ) / (4 * π)) - 1 =
      (x - Real.sin x) / Real.sin x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr0
    generalize Real.sin x = s at hsin ⊢
    rw [hx]
    field_simp
    ring
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, e, norm_inv,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0,
    abs_of_nonneg (div_nonneg (by linarith) hsin.le), div_le_iff₀ hsin]
  have h4 : 8 * π * (r : ℝ)⁻¹ = 4 * x := by rw [hx]; ring
  rw [h4]
  nlinarith [pow_le_one₀ hx0.le hx1 (n := 2), mul_pos hx0 hx0]

/-- A phase of rate `1/r`. -/
theorem isBigO_exp_div_sub_one (c : ℂ) :
    (fun r : ℕ => cexp (c / r) - 1) =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖c‖
  refine IsBigO.of_bound (2 * ‖c‖) ((eventually_ge_atTop (max N 1)).filter_mono inf_le_left |>.mono
    fun r hr => ?_)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_of_max_le_right hr
  have hn : ‖c / r‖ = ‖c‖ * (r : ℝ)⁻¹ := by rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
  have hle : ‖c / (r : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]
    exact hN.trans (by exact_mod_cast le_of_max_le_left hr)
  refine (Complex.norm_exp_sub_one_le hle).trans (le_of_eq ?_)
  rw [hn, norm_inv, Real.norm_natCast]
  ring

/-- The normalised invariant from the lattice sum: it grows as `r^(3/2)` times the exponential of
the conjugate rate, changed by a multiple of `iπ²`. -/
theorem HasLatticeAsymptotic.exists_isBigO {p : ℤ} {Φ : ℂ} (h : HasLatticeAsymptotic p Φ)
    (τ : ℕ → ℂ)
    (hτ : ∀ r : ℕ, Odd r → 3 ≤ r →
      τ r = conj (surgeryValue p r) / ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)) :
    ∃ (w : ℂ) (k : ℤ), w ≠ 0 ∧
      (fun r : ℕ => τ r / (w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
          cexp (r * ((Φ.re : ℂ) + I * ((-Φ.im + k * π ^ 2 : ℝ) : ℂ)) / (4 * π))) - 1)
        =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹ := by
  obtain ⟨γ, hγ, hO⟩ := h
  set σ : ℂ := (Int.sign p : ℂ)
  refine ⟨I * cexp (-(π * I * σ / 4)) * conj γ / (4 * π), -Int.sign p - 3 * p, ?_, ?_⟩
  · simp [hγ, Real.pi_ne_zero, Complex.exp_ne_zero]
  have hc : (fun r : ℕ => conj (latticeSum p r) / (conj γ * cexp (r * conj Φ / (4 * π))) - 1)
      =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹ := by
    refine IsBigO.of_norm_left (hO.norm_left.congr_left fun r => ?_)
    conv_lhs => rw [← Complex.norm_conj]
    congr 1
    simp [← Complex.exp_conj, map_div₀, map_ofNat]
  refine (isBigO_mul_sub_one (isBigO_mul_sub_one (isBigO_exp_div_sub_one (π * I * (p - 3 * σ)))
    isBigO_sqrt_div_sin) hc).congr' ?_ .rfl
  filter_upwards [((eventually_ge_atTop 3).filter_mono inf_le_left),
    mem_inf_of_right (mem_principal_self _)] with r h3 hodd
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrp : (0 : ℝ) < (r : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hrp' : (((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrp.ne'
  have hphase : cexp (π * I * (σ * (-3 / r - (r + 1) / 4) - p * (3 * r / 4 - 1 / r))) =
      cexp (π * I * (p - 3 * σ) / r) * cexp (-(π * I * σ / 4)) *
        cexp (r * (I * ((-Int.sign p - 3 * p : ℤ) * π ^ 2)) / (4 * π)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hexp : cexp (r * ((Φ.re : ℂ) +
      I * ((-Φ.im + (-Int.sign p - 3 * p : ℤ) * π ^ 2 : ℝ) : ℂ)) / (4 * π)) =
      cexp (r * conj Φ / (4 * π)) *
        cexp (r * (I * ((-Int.sign p - 3 * p : ℤ) * π ^ 2)) / (4 * π)) := by
    rw [← Complex.exp_add, show conj Φ = (Φ.re : ℂ) + I * (-Φ.im : ℝ) from
      Complex.ext (by simp) (by simp)]
    congr 1
    push_cast
    ring
  rw [hτ r hodd h3, conj_surgeryValue_div_eq p hodd, hphase, hexp]
  have hg : (conj γ : ℂ) ≠ 0 := by simpa using hγ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Complex.ofReal_div (Real.sqrt r / _)]
  push_cast
  field_simp

/-- Non-vanishing and growth rate of a sequence `w r^(3/2) exp (r (V + i c) / 4π) (1 + O(1/r))`. -/
theorem ne_zero_and_tendsto_log_norm {τ : ℕ → ℂ} {w : ℂ} {V c : ℝ} (hw : w ≠ 0)
    (h : (fun r : ℕ => τ r / (w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
      cexp (r * ((V : ℂ) + I * c) / (4 * π))) - 1)
        =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹) :
    (∀ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), τ r ≠ 0) ∧
      Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖τ r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  set d : ℕ → ℂ := fun r => w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
    cexp (r * ((V : ℂ) + I * c) / (4 * π))
  have ht : Tendsto (fun r => ‖τ r / d r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 1) := by
    simpa [d] using
      ((h.trans_tendsto (tendsto_inv_atTop_nhds_zero_nat.mono_left inf_le_left)).add_const
        (1 : ℂ)).norm
  have hne : ∀ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), τ r ≠ 0 ∧ d r ≠ 0 :=
    (ht.eventually_ne one_ne_zero).mono fun r hr =>
      ⟨fun h0 => hr (by simp [h0]), fun h0 => hr (by simp [h0])⟩
  refine ⟨hne.mono fun r hr => hr.1, ?_⟩
  have hinv : Tendsto (fun r : ℕ => 4 * π / (r : ℝ)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_div_atTop _).mono_left inf_le_left
  have hlog : Tendsto (fun r : ℕ => Real.log r / r) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have hsum := ((hinv.mul ((ht.log one_ne_zero).add_const (Real.log ‖w‖))).add
    (hlog.const_mul (6 * π))).add_const V
  simp only [mul_zero, zero_mul, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hne, (eventually_ge_atTop 1).filter_mono inf_le_left] with r hr hr1
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr1
  have hd : Real.log ‖d r‖ = Real.log ‖w‖ + 3 / 2 * Real.log r + r * V / (4 * π) := by
    have hrp := Real.rpow_pos_of_pos hr0 (3 / 2 : ℝ)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hrp.le,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hw) hrp.ne') (Real.exp_ne_zero _),
      Real.log_mul (norm_ne_zero_iff.2 hw) hrp.ne', Real.log_exp, Real.log_rpow hr0]
    congr 1
    simp [Complex.div_re, mul_re, normSq_ofReal]
    field_simp
  rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hr.1) (norm_ne_zero_iff.2 hr.2), hd]
  field_simp
  ring

end WRT.FigureEightAsymptotics

end
