import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Links2.Hyperbolic.Busemann
import Canon.Published2.Hyperbolic.PoissonKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the Poisson kernel of hyperbolic 3-space
-/

namespace Published2.PoissonKernelTests

open Published2.Hyperbolic
open _root_.Hyperbolic (moebius moebiusAtInfinity)
open _root_.Hyperbolic.UpperHalfSpace (mk)
open MeasureTheory Filter Topology
open scoped OnePoint Real MatrixGroups

/-- Every point sees the boundary plane with the total mass `π`. -/
theorem integral_poissonKernel (p : _root_.Hyperbolic.UpperHalfSpace) :
    ∫ w : ℂ, poissonKernel p w = π := by
  have ht := p.t_pos
  have h₁ : ∫ w : ℂ, poissonKernel p w = ∫ w : ℂ, (p.t / (‖w‖ ^ 2 + p.t ^ 2)) ^ 2 := by
    rw [← integral_sub_left_eq_self _ volume p.z]
    simp only [poissonKernel, sub_sub_cancel, Complex.normSq_eq_norm_sq]
  have hne : ∀ r : ℝ, r ^ 2 + p.t ^ 2 ≠ 0 := fun r => by positivity
  have h₂ : ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ ℂ - 1) • (p.t / (r ^ 2 + p.t ^ 2)) ^ 2 =
      0 - -(p.t ^ 2) / (2 * (0 ^ 2 + p.t ^ 2)) := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun r : ℝ =>
      -(p.t ^ 2) / (2 * (r ^ 2 + p.t ^ 2)))
      (fun r _ => ?_) (fun r hr => ?_) ?_
    · have h := ((((hasDerivAt_id r).pow 2).add_const (p.t ^ 2)).const_mul 2).inv
        (by simpa using hne r) |>.const_mul (-(p.t ^ 2))
      refine (h.congr_of_eventuallyEq (.of_forall fun x => by simp [div_eq_mul_inv])).congr_deriv ?_
      have := hne r
      simp [Complex.finrank_real_complex]
      field_simp
    · have : (0 : ℝ) < r := hr
      positivity
    · refine Tendsto.div_atTop tendsto_const_nhds ?_
      refine Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right _ _ ?_)
      exact tendsto_pow_atTop two_ne_zero
  rw [h₁, integral_fun_norm_addHaar volume fun r : ℝ => (p.t / (r ^ 2 + p.t ^ 2)) ^ 2, h₂]
  simp [Measure.real, Complex.volume_ball, Complex.finrank_real_complex]
  field_simp

/-- The second derivative of the kernel in a horizontal direction. -/
theorem deriv_deriv_horizontal {c a d : ℝ} (hd : 0 < d) (x : ℝ) :
    deriv (deriv fun s : ℝ => (c / ((s - a) ^ 2 + d)) ^ 2) x =
      24 * c ^ 2 * (x - a) ^ 2 / ((x - a) ^ 2 + d) ^ 4 - 4 * c ^ 2 / ((x - a) ^ 2 + d) ^ 3 := by
  have hN : ∀ s : ℝ, (s - a) ^ 2 + d ≠ 0 := fun s => by positivity
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s - a) ^ 2 + d) (2 * (s - a)) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const a).pow 2).add_const d
  have h₁ : deriv (fun s : ℝ => (c / ((s - a) ^ 2 + d)) ^ 2) =
      fun s => -4 * c ^ 2 * (s - a) / ((s - a) ^ 2 + d) ^ 3 := funext fun s => by
    have h := (((hq s).inv (hN s)).const_mul c).pow 2
    refine ((h.congr_of_eventuallyEq (.of_forall fun x => by
      simp [div_eq_mul_inv])).congr_deriv ?_).deriv
    have := hN s
    simp
    field_simp
    ring
  rw [h₁]
  have h := (((hasDerivAt_id x).sub_const a).const_mul (-4 * c ^ 2)).div ((hq x).pow 3)
    (pow_ne_zero 3 (hN x))
  refine (h.congr_deriv ?_).deriv
  have := hN x
  simp
  field_simp
  ring

/-- The kernel is a harmonic function of the point: in the coordinates `(x + i y, t)` the Laplacian
of hyperbolic 3-space, `t² (∂² / ∂x² + ∂² / ∂y² + ∂² / ∂t²) - t ∂ / ∂t`, vanishes on it. -/
theorem harmonic_poissonKernel (w : ℂ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ x y t (ht : 0 < t), K x y t = poissonKernel (mk ⟨x, y⟩ t ht) w) (x y : ℝ) {t : ℝ}
    (ht : 0 < t) :
    t ^ 2 * (deriv (deriv fun s => K s y t) x + deriv (deriv fun s => K x s t) y +
      deriv (deriv fun s => K x y s) t) - t * deriv (fun s => K x y s) t = 0 := by
  have hK' : ∀ x y s : ℝ, 0 < s → K x y s =
      (s / ((x - w.re) ^ 2 + (y - w.im) ^ 2 + s ^ 2)) ^ 2 := fun x y s hs => by
    rw [hK x y s hs, poissonKernel]
    simp [Complex.normSq_apply, sq]
  have hx : (fun s => K s y t) = fun s => (t / ((s - w.re) ^ 2 + ((y - w.im) ^ 2 + t ^ 2))) ^ 2 :=
    funext fun s => by rw [hK' s y t ht, add_assoc]
  have hy : (fun s => K x s t) = fun s => (t / ((s - w.im) ^ 2 + ((x - w.re) ^ 2 + t ^ 2))) ^ 2 :=
    funext fun s => by rw [hK' x s t ht]; ring
  set e : ℝ := (x - w.re) ^ 2 + (y - w.im) ^ 2 with he
  have he₀ : 0 ≤ e := by positivity
  have hN : ∀ s : ℝ, 0 < s → e + s ^ 2 ≠ 0 := fun s hs => by positivity
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => e + s ^ 2) (2 * s) s := fun s => by
    simpa using ((hasDerivAt_id s).pow 2).const_add e
  have h₁ : ∀ s : ℝ, 0 < s → deriv (fun s => K x y s) s =
      2 * s / (e + s ^ 2) ^ 2 - 4 * s ^ 3 / (e + s ^ 2) ^ 3 := fun s hs => by
    have h := ((hasDerivAt_id s).div (hq s) (hN s hs)).pow 2
    refine ((h.congr_of_eventuallyEq ?_).congr_deriv ?_).deriv
    · filter_upwards [eventually_gt_nhds hs] with r hr using hK' x y r hr
    · have := hN s hs
      simp
      field_simp
      ring
  have h₂ : deriv (deriv fun s => K x y s) t =
      2 / (e + t ^ 2) ^ 2 - 20 * t ^ 2 / (e + t ^ 2) ^ 3 + 24 * t ^ 4 / (e + t ^ 2) ^ 4 := by
    have h := (((hasDerivAt_id t).const_mul 2).div ((hq t).pow 2) (pow_ne_zero 2 (hN t ht))).sub
      ((((hasDerivAt_id t).pow 3).const_mul 4).div ((hq t).pow 3) (pow_ne_zero 3 (hN t ht)))
    refine ((h.congr_of_eventuallyEq ?_).congr_deriv ?_).deriv
    · filter_upwards [eventually_gt_nhds ht] with r hr using h₁ r hr
    · have := hN t ht
      simp
      field_simp
      ring
  rw [hx, hy, deriv_deriv_horizontal (by positivity), deriv_deriv_horizontal (by positivity), h₂,
    h₁ t ht]
  have e₁ : (x - w.re) ^ 2 + ((y - w.im) ^ 2 + t ^ 2) = e + t ^ 2 := by rw [he]; ring
  have e₂ : (y - w.im) ^ 2 + ((x - w.re) ^ 2 + t ^ 2) = e + t ^ 2 := by rw [he]; ring
  have e₃ : (x - w.re) ^ 2 = e - (y - w.im) ^ 2 := by rw [he]; ring
  have := hN t ht
  rw [e₁, e₂, e₃]
  field_simp
  ring

/-- The Möbius transformation of a matrix of `SL(2, ℂ)` multiplies the kernel by the fourth power of
the absolute value of `c w + d`, so by the factor by which it shrinks areas of the plane at `w`. -/
theorem poissonKernel_moebius (g : SL(2, ℂ)) (p : _root_.Hyperbolic.UpperHalfSpace) {w : ℂ}
    (hw : g 1 0 * w + g 1 1 ≠ 0) :
    poissonKernel (moebius g p) ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)) =
      Complex.normSq (g 1 0 * w + g 1 1) ^ 2 * poissonKernel p w := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have ht := p.t_pos
  have hz : (moebius g p).z = ((g 0 0 * p.z + g 0 1) * (starRingEnd ℂ) (g 1 0 * p.z + g 1 1) +
      g 0 0 * (starRingEnd ℂ) (g 1 0) * (p.t : ℂ) ^ 2) /
      ((Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ) := rfl
  have hh : (moebius g p).t =
      p.t / (Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) := rfl
  have hNpos : 0 < Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 := by
    have := (moebius g p).t_pos
    rw [hh] at this
    exact (div_pos_iff_of_pos_left ht).1 this
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  set N : ℝ := Complex.normSq (c * p.z + d) + Complex.normSq c * p.t ^ 2 with hN
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have e₁ : (moebius g p).z - (a * w + b) / (c * w + d) =
      ((starRingEnd ℂ) (c * p.z + d) * (p.z - w) + (starRingEnd ℂ) c * (p.t : ℂ) ^ 2) /
        (N * (c * w + d)) := by
    have hN' : (N : ℂ) = (c * p.z + d) * (starRingEnd ℂ) (c * p.z + d) +
        c * (starRingEnd ℂ) c * (p.t : ℂ) ^ 2 := by
      rw [hN, Complex.mul_conj, Complex.mul_conj]
      push_cast
      ring
    rw [hz, div_sub_div _ _ hN₀ hw]
    congr 1
    rw [hN']
    linear_combination ((starRingEnd ℂ) (c * p.z + d) * (p.z - w) +
      (starRingEnd ℂ) c * (p.t : ℂ) ^ 2) * hdet
  have e₂ : Complex.normSq ((starRingEnd ℂ) (c * p.z + d) * (p.z - w) +
      (starRingEnd ℂ) c * (p.t : ℂ) ^ 2) + p.t ^ 2 * Complex.normSq (c * w + d) =
      N * (Complex.normSq (p.z - w) + p.t ^ 2) := by
    have h₁ : c * w + d = (c * p.z + d) - c * (p.z - w) := by ring
    have h₂ : ((starRingEnd ℂ) (c * p.z + d) * (p.z - w) *
        (starRingEnd ℂ) ((starRingEnd ℂ) c * (p.t : ℂ) ^ 2)).re =
        p.t ^ 2 * ((c * p.z + d) * (starRingEnd ℂ) (c * (p.z - w))).re := by
      rw [← Complex.conj_re ((c * p.z + d) * _), ← Complex.re_ofReal_mul]
      congr 1
      simp
      ring
    rw [h₁, Complex.normSq_add, Complex.normSq_sub, h₂, hN]
    simp only [Complex.normSq_mul, Complex.normSq_conj, map_pow, Complex.normSq_ofReal]
    ring
  have hw' : 0 < Complex.normSq (c * w + d) := Complex.normSq_pos.2 hw
  have hD : 0 < Complex.normSq (p.z - w) + p.t ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (by positivity)
  have e₃ : Complex.normSq ((moebius g p).z - (a * w + b) / (c * w + d)) + (moebius g p).t ^ 2 =
      (Complex.normSq (p.z - w) + p.t ^ 2) / (N * Complex.normSq (c * w + d)) := by
    rw [e₁, hh, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
    field_simp
    linarith
  rw [poissonKernel, e₃, hh, poissonKernel]
  field_simp

/-- The Poisson kernel is positive. -/
theorem poissonKernel_pos (p : _root_.Hyperbolic.UpperHalfSpace) (w : ℂ) :
    0 < poissonKernel p w := by
  have := p.t_pos
  have : 0 < Complex.normSq (p.z - w) + p.t ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (by positivity)
  rw [poissonKernel]
  positivity

/-- The normalised kernel is one at the base point. -/
theorem normalizedPoissonKernel_self (o : _root_.Hyperbolic.UpperHalfSpace) (ξ : OnePoint ℂ) :
    normalizedPoissonKernel o o ξ = 1 := by
  cases ξ with
  | infty => exact (congrArg (· ^ 2) (div_self o.t_pos.ne')).trans (one_pow 2)
  | coe w => exact div_self (poissonKernel_pos o w).ne'

/-- Change of the base point. -/
theorem normalizedPoissonKernel_mul (o p q : _root_.Hyperbolic.UpperHalfSpace) (ξ : OnePoint ℂ) :
    normalizedPoissonKernel o p ξ * normalizedPoissonKernel p q ξ =
      normalizedPoissonKernel o q ξ := by
  have := o.t_pos
  have := p.t_pos
  cases ξ with
  | infty =>
    change (p.t / o.t) ^ 2 * (q.t / p.t) ^ 2 = (q.t / o.t) ^ 2
    field_simp
  | coe w =>
    have := poissonKernel_pos o w
    have := poissonKernel_pos p w
    change poissonKernel p w / poissonKernel o w * (poissonKernel q w / poissonKernel p w) =
      poissonKernel q w / poissonKernel o w
    field_simp

/-- The normalised kernel does not change when an isometry of `SL(2, ℂ)` moves the base point, the
point and the ideal point. -/
theorem normalizedPoissonKernel_moebius (g : SL(2, ℂ)) (o p : _root_.Hyperbolic.UpperHalfSpace)
    (ξ : OnePoint ℂ) :
    normalizedPoissonKernel (moebius g o) (moebius g p) (moebiusAtInfinity g ξ) =
      normalizedPoissonKernel o p ξ := by
  have hh : ∀ (g : SL(2, ℂ)) (p : _root_.Hyperbolic.UpperHalfSpace), (moebius g p).t =
      p.t / (Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) :=
    fun _ _ => rfl
  have hcoe : ∀ (g : SL(2, ℂ)) (o p : _root_.Hyperbolic.UpperHalfSpace) (w : ℂ),
      normalizedPoissonKernel (moebius g o) (moebius g p) (moebiusAtInfinity g w) =
        normalizedPoissonKernel o p w := fun g o p w => by
    have hg : moebiusAtInfinity g w = if g 1 0 * w + g 1 1 = 0 then ∞ else
        (((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) : ℂ) : OnePoint ℂ) := by
      rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
      rfl
    rw [hg]
    split_ifs with hw
    · have hc : g 1 0 ≠ 0 := fun h => by
        have hd := g.det_coe
        rw [Matrix.det_fin_two] at hd
        rw [h, zero_mul, zero_add] at hw
        simp [h, hw] at hd
      have hN : ∀ q : _root_.Hyperbolic.UpperHalfSpace, (moebius g q).t =
          q.t / (Complex.normSq (q.z - w) + q.t ^ 2) / Complex.normSq (g 1 0) := fun q => by
        rw [hh, show g 1 0 * q.z + g 1 1 = g 1 0 * (q.z - w) by linear_combination hw,
          Complex.normSq_mul, ← mul_add, div_div, mul_comm]
      change ((moebius g p).t / (moebius g o).t) ^ 2 = poissonKernel p w / poissonKernel o w
      rw [hN, hN, div_div_div_cancel_right₀ (Complex.normSq_pos.2 hc).ne', div_pow]
      rfl
    · change poissonKernel _ _ / poissonKernel _ _ = poissonKernel p w / poissonKernel o w
      rw [poissonKernel_moebius g p hw, poissonKernel_moebius g o hw, mul_div_mul_left]
      exact pow_ne_zero 2 (Complex.normSq_pos.2 hw).ne'
  cases ξ with
  | coe w => exact hcoe g o p w
  | infty =>
    have hg : moebiusAtInfinity g ∞ =
      if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) := by
      rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
      rfl
    have hinv : moebiusAtInfinity g⁻¹ (moebiusAtInfinity g ∞) = ∞ := by
      rw [moebiusAtInfinity, moebiusAtInfinity, map_inv, inv_smul_smul]
    by_cases hc : g 1 0 = 0
    · rw [hg, if_pos hc]
      have hd : g 1 1 ≠ 0 := fun h => by
        have hd := g.det_coe
        rw [Matrix.det_fin_two] at hd
        simp [h, hc] at hd
      change ((moebius g p).t / (moebius g o).t) ^ 2 = (p.t / o.t) ^ 2
      rw [hh, hh, hc]
      simp only [zero_mul, zero_add, map_zero, add_zero]
      rw [div_div_div_cancel_right₀ (Complex.normSq_pos.2 hd).ne']
    · rw [hg, if_neg hc] at hinv ⊢
      rw [← hcoe g⁻¹, hinv, map_inv, IsometryEquiv.inv_apply_self, IsometryEquiv.inv_apply_self]

/-- The normalised kernel at an ideal point is `exp (-2 b p)`, where the Busemann function `b` of
the ideal point is the limit of the differences of the distances from `p` and `o` to a point that
runs to the ideal point along a geodesic line. -/
theorem tendsto_exp_busemann (g : SL(2, ℂ)) (o p : _root_.Hyperbolic.UpperHalfSpace) :
    Tendsto (fun s : ℝ => Real.exp (-2 * (dist p (moebius g (mk 0 (Real.exp s) (Real.exp_pos s))) -
      dist o (moebius g (mk 0 (Real.exp s) (Real.exp_pos s)))))) atTop
      (𝓝 (normalizedPoissonKernel o p (moebiusAtInfinity g ∞))) := by
  have hg : ∀ q : _root_.Hyperbolic.UpperHalfSpace, moebius g (moebius g⁻¹ q) = q := fun q => by
    rw [map_inv, IsometryEquiv.apply_inv_self]
  have h := (_root_.Hyperbolic.UpperHalfSpace.tendsto_exp_dist_sub_dist (moebius g⁻¹ o)
    (moebius g⁻¹ p)).pow 2
  have e : normalizedPoissonKernel o p (moebiusAtInfinity g ∞) =
      ((moebius g⁻¹ p).t / (moebius g⁻¹ o).t) ^ 2 := by
    have := normalizedPoissonKernel_moebius g (moebius g⁻¹ o) (moebius g⁻¹ p) ∞
    rwa [hg, hg] at this
  rw [e]
  have hd : ∀ q x : _root_.Hyperbolic.UpperHalfSpace,
      dist (moebius g⁻¹ q) x = dist q (moebius g x) := fun q x => by
    rw [← (moebius g).dist_eq, hg]
  refine h.congr fun s => ?_
  rw [← Real.exp_nat_mul, hd, hd]
  congr 1
  push_cast
  ring

/-- The normalised kernel is a continuous function on the sphere at infinity. -/
theorem continuous_normalizedPoissonKernel (o p : _root_.Hyperbolic.UpperHalfSpace) :
    Continuous (normalizedPoissonKernel o p) := by
  have hN : ∀ (q : _root_.Hyperbolic.UpperHalfSpace) (w : ℂ),
      0 < Complex.normSq (q.z - w) + q.t ^ 2 := fun q w =>
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos q.t_pos 2)
  have hK : ∀ q : _root_.Hyperbolic.UpperHalfSpace, Continuous (poissonKernel q) := fun q =>
    (continuous_const.div ((Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).add
      continuous_const) fun w => (hN q w).ne').pow 2
  rw [OnePoint.continuous_iff]
  refine ⟨?_, (hK p).div (hK o) fun w => (poissonKernel_pos o w).ne'⟩
  change Tendsto (fun w : ℂ => poissonKernel p w / poissonKernel o w) _ (𝓝 ((p.t / o.t) ^ 2))
  set f : _root_.Hyperbolic.UpperHalfSpace → ℂ → ℝ := fun q u =>
    Complex.normSq (q.z * u - 1) + q.t ^ 2 * Complex.normSq u with hf
  have hc : ∀ q, Tendsto (fun w : ℂ => f q w⁻¹) (coclosedCompact ℂ) (𝓝 1) := fun q => by
    have h₁ : Continuous (f q) := (Complex.continuous_normSq.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).add
        (continuous_const.mul Complex.continuous_normSq)
    have h₂ := h₁.tendsto 0
    have h₃ : f q 0 = 1 := by simp [hf]
    rw [h₃] at h₂
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact h₂.comp tendsto_inv₀_cobounded
  have h := (((hc o).div (hc p) one_ne_zero).const_mul (p.t / o.t)).pow 2
  rw [div_one, mul_one] at h
  refine h.congr' ?_
  have h₀ : ∀ᶠ w : ℂ in coclosedCompact ℂ, w ≠ 0 := by
    rw [coclosedCompact_eq_cocompact]
    exact isCompact_singleton.compl_mem_cocompact
  filter_upwards [h₀] with w hw
  have hq : ∀ q : _root_.Hyperbolic.UpperHalfSpace,
      f q w⁻¹ = (Complex.normSq (q.z - w) + q.t ^ 2) / Complex.normSq w := fun q => by
    rw [add_div, ← Complex.normSq_div, sub_div, div_self hw]
    simp only [hf, div_eq_mul_inv, map_inv₀]
  have ho := (hN o w).ne'
  have hp := (hN p w).ne'
  have hw' := (Complex.normSq_pos.2 hw).ne'
  have := o.t_pos
  rw [Pi.div_apply, hq, hq, poissonKernel, poissonKernel]
  field_simp

/-- From the point of height one over the origin the kernel is the density of the spherical area:
the equator sees a quarter of the density at the south pole. -/
theorem poissonKernel_basePoint {w : ℂ} (hw : ‖w‖ = 1) :
    poissonKernel (mk 0 1 one_pos) w = poissonKernel (mk 0 1 one_pos) 0 / 4 := by
  have h₁ : (mk 0 1 one_pos).z = 0 := rfl
  have h₂ : (mk 0 1 one_pos).t = 1 := rfl
  rw [poissonKernel, poissonKernel, h₁, h₂, zero_sub, Complex.normSq_neg,
    Complex.normSq_eq_norm_sq, hw]
  norm_num

end Published2.PoissonKernelTests
