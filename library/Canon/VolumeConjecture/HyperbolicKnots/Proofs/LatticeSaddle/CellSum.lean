import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.TwistKnots.DoubleKernelSquare
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeSum

/-!
# Sums of mixed derivatives over the cells of a lattice

A function of three complex variables is differentiated in the first two, and the values at the
centres of a finite set of cells are added.  The sum is an integral over the cells, moved below and
above the real points in the first two variables, against a kernel with double poles in each of
them.  The error is governed by the function near the outer facets and at one height of the third
variable.

## Main definitions

* `KashaevVolumeConjecture.LatticeSaddle.mixedDeriv`: the derivative.
* `KashaevVolumeConjecture.LatticeSaddle.cellIntegral`: the integral over a moved cell.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.norm_sum_mixedDeriv_sub_le`: the sum against the integrals.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped Real
open VolumeConjecture.Expansion KashaevVolumeConjecture.TwistKnots

namespace KashaevVolumeConjecture.LatticeSaddle

variable {N : ℕ} {Y A C : ℝ} {f : ℂ → ℂ} {U : Set ℂ}

/-- A sum of differences between neighbours in the first coordinate. -/
theorem norm_sum_sub_le_of_ends {κ : Type*} {S : Finset (ℤ × κ)} {h : ℤ × κ → ℂ}
    (h1 : ∀ k ∈ S, (k.1 + 1, k.2) ∉ S → ‖h (k.1 + 1, k.2)‖ ≤ C)
    (h2 : ∀ k ∈ S, (k.1 - 1, k.2) ∉ S → ‖h k‖ ≤ C) (hC : 0 ≤ C) :
    ‖∑ k ∈ S, (h (k.1 + 1, k.2) - h k)‖ ≤ S.card * (2 * C) := by
  classical
  have e : ∑ k ∈ S with (k.1 + 1, k.2) ∈ S, h (k.1 + 1, k.2) =
      ∑ k ∈ S with (k.1 - 1, k.2) ∈ S, h k :=
    Finset.sum_nbij' (fun k => (k.1 + 1, k.2)) (fun k => (k.1 - 1, k.2))
      (fun k hk => by simpa using (Finset.mem_filter.1 hk).symm)
      (fun k hk => by simpa using (Finset.mem_filter.1 hk).symm) (by simp) (by simp) (by simp)
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not S
    (fun k => (k.1 + 1, k.2) ∈ S) fun k => h (k.1 + 1, k.2), ← Finset.sum_filter_add_sum_filter_not
    S (fun k => (k.1 - 1, k.2) ∈ S) h, e, add_sub_add_left_eq_sub]
  have key : ∀ (p : ℤ × κ → Prop) [DecidablePred p] (g : ℤ × κ → ℂ), (∀ k ∈ S, ¬p k → ‖g k‖ ≤ C) →
      ‖∑ k ∈ S with ¬p k, g k‖ ≤ S.card * C := fun p _ g hg =>
    (norm_sum_le_of_le _ fun k hk => hg k (Finset.mem_filter.1 hk).1
      (Finset.mem_filter.1 hk).2).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.filter_subset _ _)
  refine (norm_sub_le _ _).trans ((add_le_add (key _ _ h1) (key _ _ h2)).trans_eq ?_)
  ring

/-- The period of the kernel. -/
theorem doubleKernel_add_int (hN : 0 < N) (z : ℂ) (a : ℤ) :
    doubleKernel N (z + a / N) = doubleKernel N z := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h : rootExp N (z + a / N) = rootExp N z := by
    rw [rootExp, rootExp, exp_eq_exp_iff_exists_int]
    exact ⟨a, by field_simp⟩
  rw [doubleKernel, doubleKernel, h]

/-- The derivative at the centre of a cell as an integral over the boundary of a rectangle. -/
theorem deriv_center_eq (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N) (a : ℤ)
    (hY : 0 < Y) (hmem : ∀ x ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N), ∀ y : ℝ, |y| ≤ Y →
      (x : ℂ) + y * I ∈ U) :
    deriv f ((2 * a + 1) / (2 * N)) = -(2 * π * I * N ^ 2) *
      edgeIntegral (fun z => f z * doubleKernel N z) ((a : ℝ) / N) (((a : ℝ) + 1) / N) Y := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := sum_deriv_eq_edgeIntegral (f := fun z => f (z + a / N))
    (U := (fun z : ℂ => z + a / N) ⁻¹' U) (hU.preimage (by fun_prop))
    (hf.comp (by fun_prop) fun z hz => hz) hN (Nat.zero_le 1) hY fun z h0 h1 h2 => ?_
  · simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton,
      deriv_comp_add_const, Nat.cast_zero, mul_zero, zero_add, zero_div, Nat.cast_one] at h
    rw [show (2 * (a : ℂ) + 1) / (2 * N) = 1 / (2 * N) + a / N by field_simp; ring, h]
    congr 1
    have hx : ∀ c : ℂ, ∫ x : ℝ in (0 : ℝ)..1 / N, f (x + c + a / N) * doubleKernel N (x + c) =
        ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N, f (x + c) * doubleKernel N (x + c) := fun c => by
      have e := intervalIntegral.integral_comp_add_right (a := 0) (b := 1 / (N : ℝ))
        (fun x : ℝ => f (x + c) * doubleKernel N (x + c)) ((a : ℝ) / N)
      rw [zero_add, ← add_div, add_comm 1] at e
      rw [← e]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [ofReal_add, ofReal_div, ofReal_intCast, ofReal_natCast]
      rw [← doubleKernel_add_int hN (x + c) a, add_right_comm (x : ℂ) c]
    have h1 := hx (-(Y * I))
    have h3 : ∀ x y : ℝ, f (x + y * I + a / N) * doubleKernel N (x + y * I) =
        f ((x + a / N : ℝ) + y * I) * doubleKernel N ((x + a / N : ℝ) + y * I) := fun x y => by
      rw [← doubleKernel_add_int hN _ a]
      push_cast
      ring_nf
    simp only [← sub_eq_add_neg] at h1
    rw [edgeIntegral, edgeIntegral, h1, hx (Y * I)]
    simp only [h3, zero_add, ← add_div, add_comm (1 : ℝ)]
  · have hx : z.re + a / N ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) := by
      simp only [Nat.cast_zero, zero_div, Nat.cast_one] at h0 h1
      rw [add_div]
      exact ⟨by linarith, by linarith⟩
    have e : z + a / N = ((z.re + a / N : ℝ) : ℂ) + z.im * I := by
      conv_lhs => rw [← re_add_im z]
      push_cast
      ring
    rw [mem_preimage, e]
    exact hmem _ hx z.im h2

/-- A bound of the exponential at a height of at least half a step. -/
theorem exp_neg_le_of_one_le (h : 1 ≤ 2 * N * Y) : Real.exp (-(2 * π * N * Y)) ≤ 1 / 4 := by
  have h2 : -(2 * π * N * Y) ≤ -2 := by nlinarith [Real.two_le_pi]
  refine (Real.exp_le_exp.2 h2).trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)]

/-- On a horizontal line not too close to the real axis the kernel is at most one. -/
theorem norm_doubleKernel_le_one (hN : 0 < N) {z : ℂ} (hz : 1 ≤ 2 * N * |z.im|) :
    ‖doubleKernel N z‖ ≤ 1 := by
  have key : ∀ w : ℂ, 1 ≤ 2 * N * -w.im → ‖centredKernel N w‖ ≤ 1 := fun w hw => by
    have h1 := exp_neg_le_of_one_le hw
    rw [mul_neg, neg_neg] at h1
    exact (norm_centredKernel_le hN (h1.trans (by norm_num))).trans (by linarith)
  rcases le_total z.im 0 with h | h
  · have h1 := key (z - 1 / 2) (by rw [abs_of_nonpos h] at hz; simpa using hz)
    rwa [centredKernel, sub_add_cancel] at h1
  · have h1 := key (1 / 2 - z) (by rw [abs_of_nonneg h] at hz; simpa using hz)
    rwa [centredKernel, sub_add_eq_add_sub, add_halves, doubleKernel_one_sub hN] at h1

/-- The kernel is continuous on a horizontal line away from the real axis. -/
theorem continuous_doubleKernel_line (hN : 0 < N) {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => doubleKernel N (x - y * I) := by
  have h := (continuous_centredKernel hN hy).comp (continuous_sub_right (1 / 2 : ℝ))
  refine h.congr fun x => ?_
  rw [Function.comp_apply, centredKernel]
  congr 1
  push_cast
  ring

/-- The integral over the part of a horizontal line above a cell against the kernel. -/
def kernelLine (N : ℕ) (Y : ℝ) (f : ℂ → ℂ) (a : ℤ) (σ : ℝ) : ℂ :=
  ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N,
    f (x - σ * Y * I) * doubleKernel N (x - σ * Y * I)

/-- **One variable**: the sum of the derivatives at the centres of cells against the integrals of an
approximation `q` over the two lines. -/
theorem norm_sum_deriv_add_le {κ : Type*} [DecidableEq κ] {S : Finset (ℤ × κ)} {p q : κ → ℂ → ℂ}
    {V : κ → Set ℂ} (hV : ∀ t, IsOpen (V t)) (hp : ∀ t, DifferentiableOn ℂ (p t) (V t))
    (hN : 0 < N) (hY : 1 ≤ 2 * N * Y) (hA : 0 ≤ A)
    (hmem : ∀ k ∈ S, ∀ x ∈ Icc ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N), ∀ y : ℝ, |y| ≤ Y →
      (x : ℂ) + y * I ∈ V k.2)
    (hside : ∀ k ∈ S, ∀ x : ℝ, (x = (k.1 : ℝ) / N ∧ (k.1 - 1, k.2) ∉ S ∨
      x = ((k.1 : ℝ) + 1) / N ∧ (k.1 + 1, k.2) ∉ S) → ∀ y : ℝ, |y| ≤ Y → ‖p k.2 (x + y * I)‖ ≤ A)
    (hq : ∀ k ∈ S, ∀ σ ∈ ({1, -1} : Finset ℝ), IntervalIntegrable
      (fun x : ℝ => q k.2 (x - σ * Y * I) * doubleKernel N (x - σ * Y * I)) volume
        ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N))
    (hpq : ∀ a : ℤ, ∀ x ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N), ∀ σ ∈ ({1, -1} : Finset ℝ),
      ‖∑ k ∈ S with k.1 = a, (p k.2 (x - σ * Y * I) - q k.2 (x - σ * Y * I))‖ ≤
        (S.filter fun k => k.1 = a).card * C) :
    ‖∑ k ∈ S, (deriv (p k.2) ((2 * k.1 + 1) / (2 * N)) + 2 * π * I * N ^ 2 *
      ∑ σ ∈ ({1, -1} : Finset ℝ), σ * kernelLine N Y (q k.2) k.1 σ)‖ ≤
        S.card * (8 * π * N ^ 2 * Y * A + 4 * π * N * C) := by
  classical
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hY0 : 0 < Y := by
    by_contra! h
    nlinarith
  have hle : ∀ a : ℤ, (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := fun a => by gcongr; linarith
  have hσ : ∀ σ ∈ ({1, -1} : Finset ℝ), |σ| = 1 := by simp
  have hpair : ∀ g : ℝ → ℂ, ∑ σ ∈ ({1, -1} : Finset ℝ), σ * g σ = g 1 - g (-1) := fun g => by
    rw [Finset.sum_pair (by norm_num)]
    push_cast
    ring
  set V' : ℤ × κ → ℂ := fun k => ∫ y : ℝ in -Y..Y,
    p k.2 (((k.1 : ℝ) / N : ℝ) + y * I) * doubleKernel N (((k.1 : ℝ) / N : ℝ) + y * I)
  -- the first part
  have hE : ∀ k ∈ S, deriv (p k.2) ((2 * k.1 + 1) / (2 * N)) + 2 * π * I * N ^ 2 *
      ∑ σ ∈ ({1, -1} : Finset ℝ), σ * kernelLine N Y (p k.2) k.1 σ =
      2 * π * N ^ 2 * (V' (k.1 + 1, k.2) - V' k) := fun k hk => by
    rw [deriv_center_eq (hV k.2) (hp k.2) hN k.1 hY0 (hmem k hk), edgeIntegral, hpair]
    simp only [kernelLine, V', ofReal_one, one_mul, ofReal_neg, neg_mul, sub_neg_eq_add,
      Int.cast_add, Int.cast_one]
    linear_combination (-(2 * (π : ℂ) * N ^ 2)) *
      ((∫ y : ℝ in -Y..Y, p k.2 ((((k.1 : ℝ) + 1) / N : ℝ) + y * I) *
        doubleKernel N ((((k.1 : ℝ) + 1) / N : ℝ) + y * I)) -
        ∫ y : ℝ in -Y..Y, p k.2 (((k.1 : ℝ) / N : ℝ) + y * I) *
          doubleKernel N (((k.1 : ℝ) / N : ℝ) + y * I)) * I_mul_I
  have hK : ∀ (a : ℤ) (y : ℝ), ‖doubleKernel N (((a : ℝ) / N : ℝ) + y * I)‖ ≤ 1 := fun a y => by
    have h := norm_doubleKernel_side_le hN 0 y
    rw [← doubleKernel_add_int hN _ a] at h
    refine le_trans (le_of_eq ?_) (h.trans (Real.exp_le_one_iff.2 (by
      rw [neg_nonpos]
      positivity)))
    congr 2
    push_cast
    ring
  have hend : ∀ (t : κ) (a : ℤ), (∀ y : ℝ, |y| ≤ Y → ‖p t (((a : ℝ) / N : ℝ) + y * I)‖ ≤ A) →
      ‖V' (a, t)‖ ≤ 2 * Y * A := fun t a h => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) fun y hy => ?_).trans_eq
      (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at hy
    rw [norm_mul, ← mul_one A]
    have h1 := h y (abs_le.2 ⟨hy.1.le, hy.2⟩)
    exact mul_le_mul h1 (hK a y) (norm_nonneg _) ((norm_nonneg _).trans h1)
  have h1 : ‖∑ k ∈ S, (V' (k.1 + 1, k.2) - V' k)‖ ≤ S.card * (2 * (2 * Y * A)) := by
    refine norm_sum_sub_le_of_ends (fun k hk hk' => hend _ _ fun y hy => ?_)
      (fun k hk hk' => hend _ _ (hside k hk _ (.inl ⟨rfl, hk'⟩))) (by positivity)
    simpa using hside k hk _ (.inr ⟨rfl, hk'⟩) y hy
  -- the second part
  have hline : ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ x : ℝ, (x : ℂ) - σ * Y * I = x + (-(σ * Y) : ℝ) * I ∧
      |-(σ * Y)| = Y := fun σ h x => by
    refine ⟨by push_cast; ring, ?_⟩
    rw [abs_neg, abs_mul, hσ σ h, one_mul, abs_of_pos hY0]
  have hp' : ∀ k ∈ S, ∀ σ ∈ ({1, -1} : Finset ℝ), IntervalIntegrable
      (fun x : ℝ => p k.2 (x - σ * Y * I) * doubleKernel N (x - σ * Y * I)) volume
        ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N) := fun k hk σ h => by
    refine ContinuousOn.intervalIntegrable_of_Icc (hle k.1) (ContinuousOn.fun_mul ?_ ?_)
    · refine (hp k.2).continuousOn.comp (by fun_prop) fun x hx => ?_
      rw [(hline σ h x).1]
      exact hmem k hk x hx _ (hline σ h x).2.le
    · have hne : σ * Y ≠ 0 := fun h0 => by
        have := (hline σ h 0).2
        rw [h0, neg_zero, abs_zero] at this
        exact hY0.ne this
      simpa using (continuous_doubleKernel_line hN hne).continuousOn
  have h2 : ∀ σ ∈ ({1, -1} : Finset ℝ),
      ‖∑ k ∈ S, (kernelLine N Y (p k.2) k.1 σ - kernelLine N Y (q k.2) k.1 σ)‖ ≤
        S.card * (C / N) := fun σ h => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k.1) (t := S.image fun k => k.1)
      fun k hk => Finset.mem_image_of_mem _ hk, Finset.card_eq_sum_card_image (fun k => k.1) S,
      Nat.cast_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    have e : ∑ k ∈ S with k.1 = a, (kernelLine N Y (p k.2) k.1 σ - kernelLine N Y (q k.2) k.1 σ) =
        ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N,
          (∑ k ∈ S with k.1 = a, (p k.2 (x - σ * Y * I) - q k.2 (x - σ * Y * I))) *
            doubleKernel N (x - σ * Y * I) := by
      simp only [Finset.sum_mul, sub_mul]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hkS, rfl⟩ := Finset.mem_filter.1 hk
        rw [intervalIntegral.integral_sub (hp' k hkS σ h) (hq k hkS σ h), kernelLine, kernelLine]
      · intro k hk
        obtain ⟨hkS, rfl⟩ := Finset.mem_filter.1 hk
        exact (hp' k hkS σ h).sub (hq k hkS σ h)
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (S.filter fun k => k.1 = a).card * C) fun x hx => ?_).trans_eq ?_
    · rw [uIoc_of_le (hle a)] at hx
      have h3 := hpq a x (Ioc_subset_Icc_self hx) σ h
      rw [norm_mul, ← mul_one (((S.filter fun k => k.1 = a).card : ℝ) * C)]
      refine mul_le_mul h3 (norm_doubleKernel_le_one hN ?_) (norm_nonneg _)
        ((norm_nonneg _).trans h3)
      rw [(hline σ h x).1]
      simpa [(hline σ h x).2, ← abs_mul] using hY
    · rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      ring
  have e : ∑ k ∈ S, (deriv (p k.2) ((2 * k.1 + 1) / (2 * N)) + 2 * π * I * N ^ 2 *
      ∑ σ ∈ ({1, -1} : Finset ℝ), σ * kernelLine N Y (q k.2) k.1 σ) =
      2 * π * N ^ 2 * (∑ k ∈ S, (V' (k.1 + 1, k.2) - V' k)) - 2 * π * I * N ^ 2 *
        ∑ σ ∈ ({1, -1} : Finset ℝ), σ *
          ∑ k ∈ S, (kernelLine N Y (p k.2) k.1 σ - kernelLine N Y (q k.2) k.1 σ) := by
    rw [hpair, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hE k hk, hpair, hpair]
    ring
  have hnorm : ∀ X : ℂ, ‖2 * π * N ^ 2 * X‖ = 2 * π * N ^ 2 * ‖X‖ := fun X => by
    simp [abs_of_pos Real.pi_pos]
  have hnorm' : ∀ X : ℂ, ‖2 * π * I * N ^ 2 * X‖ = 2 * π * N ^ 2 * ‖X‖ := fun X => by
    simp [abs_of_pos Real.pi_pos]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [hnorm, hnorm', hpair]
  have h3 := (norm_sub_le _ _).trans (add_le_add (h2 1 (by simp)) (h2 (-1) (by simp)))
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq ?_
  field_simp
  ring

/-- An integral over a cube as an iterated integral, the last variable first. -/
theorem setIntegral_cell_eq {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℂ} {k : Fin (n + 1) → ℤ}
    {H : ℝ → ℂ} (hG : ContinuousOn G (cell N k))
    (hH : ∀ a ∈ Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N),
      ∫ x in cell N (Fin.tail k), G (Fin.cons a x) = H a) :
    IntervalIntegrable H volume ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ∧
      ∫ x in cell N k, G x = ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N, H a := by
  have hle : (k 0 : ℝ) / N ≤ ((k 0 : ℝ) + 1) / N := by gcongr; linarith
  obtain ⟨h1, h2⟩ := setIntegral_cell_succ hG
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle, h2, intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc]
  exact ⟨h1.congr_fun hH measurableSet_Icc, setIntegral_congr_fun measurableSet_Icc hH⟩

/-- A continuous function on a cell is continuous on its slices. -/
theorem continuousOn_cons {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℂ} {k : Fin (n + 1) → ℤ}
    (hG : ContinuousOn G (cell N k)) {a : ℝ} (ha : a ∈ Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N)) :
    ContinuousOn (fun x => G (Fin.cons a x)) (cell N (Fin.tail k)) :=
  hG.comp (Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_const
    continuous_id).continuousOn fun _ hx => cons_mem_cell_iff.2 ⟨ha, hx⟩

/-- The integral over a cell of the line. -/
theorem setIntegral_cell_one {G : (Fin 1 → ℝ) → ℂ} {k : Fin 1 → ℤ}
    (hG : ContinuousOn G (cell N k)) :
    ∫ x in cell N k, G x = ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N, G ![a] := by
  refine (setIntegral_cell_eq hG fun a _ => ?_).2
  rw [setIntegral_congr_fun (measurableSet_cell N _) (g := fun _ => G ![a]) fun x _ => by
    rw [Subsingleton.elim x ![]]; rfl, setIntegral_const, volume_real_cell]
  simp

/-- The integral over a cell of the plane as an iterated integral. -/
theorem setIntegral_cell_two {G : (Fin 2 → ℝ) → ℂ} {k : Fin 2 → ℤ}
    (hG : ContinuousOn G (cell N k)) :
    IntervalIntegrable (fun a : ℝ => ∫ b : ℝ in (k 1 : ℝ) / N..((k 1 : ℝ) + 1) / N, G ![a, b])
      volume ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ∧
    ∫ x in cell N k, G x = ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N,
      ∫ b : ℝ in (k 1 : ℝ) / N..((k 1 : ℝ) + 1) / N, G ![a, b] :=
  setIntegral_cell_eq hG fun _ ha => setIntegral_cell_one (continuousOn_cons hG ha)

/-- The integral over a cell of the space as an iterated integral. -/
theorem setIntegral_cell_three {G : (Fin 3 → ℝ) → ℂ} {k : Fin 3 → ℤ}
    (hG : ContinuousOn G (cell N k)) :
    IntervalIntegrable (fun a : ℝ => ∫ b : ℝ in (k 1 : ℝ) / N..((k 1 : ℝ) + 1) / N,
      ∫ c : ℝ in (k 2 : ℝ) / N..((k 2 : ℝ) + 1) / N, G ![a, b, c])
      volume ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ∧
    ∫ x in cell N k, G x = ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N,
      ∫ b : ℝ in (k 1 : ℝ) / N..((k 1 : ℝ) + 1) / N,
        ∫ c : ℝ in (k 2 : ℝ) / N..((k 2 : ℝ) + 1) / N, G ![a, b, c] :=
  setIntegral_cell_eq hG fun _ ha => (setIntegral_cell_two (continuousOn_cons hG ha)).2

/-- **Two variables**: a derivative in the first and a plain sum in the second. -/
theorem norm_sum_pair_le {S : Finset (ℤ × ℤ)} {G : ℂ → ℂ → ℂ} {W : Set (ℂ × ℂ)} {Z B : ℝ}
    (hW : IsOpen W) (hG : DifferentiableOn ℂ (fun p : ℂ × ℂ => G p.1 p.2) W) (hN : 0 < N)
    (hY : 1 ≤ 2 * N * Y) (hZ : 1 ≤ 2 * N * Z) (hB : 0 ≤ B)
    (hmem : ∀ k ∈ S, ∀ x ∈ Icc ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N),
      ∀ t ∈ Icc ((k.2 : ℝ) / N) (((k.2 : ℝ) + 1) / N), ∀ y z : ℝ, |y| ≤ Y → |z| ≤ Z →
        ((x : ℂ) + y * I, (t : ℂ) + z * I) ∈ W)
    (hside : ∀ k ∈ S, ∀ x : ℝ, (x = (k.1 : ℝ) / N ∧ (k.1 - 1, k.2) ∉ S ∨
      x = ((k.1 : ℝ) + 1) / N ∧ (k.1 + 1, k.2) ∉ S) →
        ∀ t ∈ Icc ((k.2 : ℝ) / N) (((k.2 : ℝ) + 1) / N), ∀ y : ℝ, |y| ≤ Y → ‖G (x + y * I) t‖ ≤ B)
    (hside' : ∀ k ∈ S, ∀ x ∈ Icc ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N), ∀ t : ℝ,
      (t = (k.2 : ℝ) / N ∧ (k.1, k.2 - 1) ∉ S ∨ t = ((k.2 : ℝ) + 1) / N ∧ (k.1, k.2 + 1) ∉ S) →
        ∀ y z : ℝ, |y| ≤ Y → |z| ≤ Z →
          ‖G (x + y * I) (t + z * I)‖ * Real.exp (-(2 * π * N * |z|)) ≤ B)
    (hline : ∀ k ∈ S, ∀ x ∈ Icc ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N),
      ∀ t ∈ Icc ((k.2 : ℝ) / N) (((k.2 : ℝ) + 1) / N), ∀ y z : ℝ, |y| ≤ Y → |z| = Z →
        ‖G (x + y * I) (t + z * I)‖ * Real.exp (-(2 * π * N * Z)) ≤ B) :
    ‖∑ k ∈ S, (deriv (fun v => G v ((2 * k.2 + 1) / (2 * N))) ((2 * k.1 + 1) / (2 * N)) +
      2 * π * I * N ^ 2 * ∑ τ ∈ ({1, -1} : Finset ℝ), τ * kernelLine N Y
        (fun v => N * ∫ t : ℝ in (k.2 : ℝ) / N..((k.2 : ℝ) + 1) / N, G v t) k.1 τ)‖ ≤
      S.card * (8 * π * N ^ 2 * Y * B + 4 * π * N * ((4 + 4 * N * Z) * B)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpos : ∀ {y : ℝ}, 1 ≤ 2 * N * y → 0 < y := fun {y} hy => by
    by_contra! h
    nlinarith
  have hle : ∀ a : ℤ, (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := fun a => by gcongr; linarith
  have hc : ∀ a : ℤ, (2 * (a : ℝ) + 1) / (2 * N) ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) := by
    intro a
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith
  have hc' : ∀ a : ℤ, (2 * (a : ℂ) + 1) / (2 * N) = ((2 * (a : ℝ) + 1) / (2 * N) : ℝ) := fun a => by
    push_cast; rfl
  have hline' : ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ x : ℝ, (x : ℂ) - σ * Y * I = x + (-(σ * Y) : ℝ) * I ∧
      |-(σ * Y)| ≤ Y := fun σ h x => by
    refine ⟨by push_cast; ring, le_of_eq ?_⟩
    rw [abs_neg, abs_mul, show |σ| = 1 by revert σ; simp, one_mul, abs_of_pos (hpos hY)]
  refine norm_sum_deriv_add_le (κ := ℤ) (S := S) (p := fun c v => G v ((2 * c + 1) / (2 * N)))
    (q := fun c v => N * ∫ t : ℝ in (c : ℝ) / N..((c : ℝ) + 1) / N, G v t)
    (V := fun c => (fun v => (v, (2 * (c : ℂ) + 1) / (2 * N))) ⁻¹' W)
    (fun c => hW.preimage (by fun_prop)) (fun c => hG.comp (f := fun v : ℂ =>
      (v, (2 * (c : ℂ) + 1) / (2 * N))) (by fun_prop) fun v hv => hv) hN hY hB
    (fun k hk x hx y hy => ?_) (fun k hk x hx y hy => ?_) (fun k hk σ hσ => ?_)
    fun a x hx σ hσ => ?_
  · have h := hmem k hk x hx _ (hc k.2) y 0 hy (by simpa using (hpos hZ).le)
    rw [ofReal_zero, zero_mul, add_zero, ← hc'] at h
    exact h
  · simp only [hc']
    exact hside k hk x hx _ (hc k.2) y hy
  · have hne : σ * Y ≠ 0 := mul_ne_zero (by rintro rfl; simp at hσ) (hpos hY).ne'
    have h := (setIntegral_cell_two (N := N) (k := ![k.1, k.2])
      (G := fun x => G (x 0 - σ * Y * I) (x 1)) ?_).1
    · refine (h.const_mul (N : ℂ)).mul_continuousOn ?_
      simpa using (continuous_doubleKernel_line hN hne).continuousOn
    · refine hG.continuousOn.comp (f := fun x : Fin 2 → ℝ => ((x 0 : ℂ) - σ * Y * I, (x 1 : ℂ)))
        (by fun_prop) fun x hx => ?_
      have h := hmem k hk (x 0) ⟨hx.1 0, hx.2 0⟩ (x 1) ⟨hx.1 1, hx.2 1⟩ _ 0 (hline' σ hσ 0).2
        (by simpa using (hpos hZ).le)
      rw [← (hline' σ hσ _).1, ofReal_zero, zero_mul, add_zero] at h
      exact h
  · set T := (S.filter fun k => k.1 = a).image fun k => k.2
    have hinj : InjOn (fun k : ℤ × ℤ => k.2) (S.filter fun k => k.1 = a) := fun k hk l hl h =>
      Prod.ext ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hl).2.symm) h
    have hT : ∀ {c : ℤ}, c ∈ T ↔ (a, c) ∈ S := fun {c} => by
      simp only [T, Finset.mem_image, Finset.mem_filter]
      exact ⟨by rintro ⟨k, ⟨hk, rfl⟩, rfl⟩; exact hk, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
    have hexp := (exp_neg_le_of_one_le hZ).trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    have h := VolumeConjecture.Expansion.norm_sum_sub_intervalIntegral_le (g := G (x - σ * Y * I))
      (V := (fun t => ((x : ℂ) - σ * Y * I, t)) ⁻¹' W) (B := B) (hW.preimage (by fun_prop))
      (hG.comp (f := fun t : ℂ => ((x : ℂ) - σ * Y * I, t)) (by fun_prop) fun v hv => hv)
      hN (hpos hZ) hexp T (fun c hc t ht z hz => ?_) (fun c hc t ht z hz => ?_)
      fun c hc t ht z hz => ?_
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_image hinj,
        Finset.card_image_of_injOn hinj, mul_assoc ((S.filter fun k => k.1 = a).card : ℝ)] at h
      simpa only [hc'] using h
    all_goals
      have h1 := (hline' σ hσ x).2
      simp only [mem_preimage, (hline' σ hσ x).1]
    · exact hmem _ (hT.1 hc) x hx t ht _ _ h1 hz
    · exact hline _ (hT.1 hc) x hx t ht _ _ h1 hz
    · simp only [hT] at ht
      exact hside' _ (hT.1 hc) x hx t ht _ _ h1 hz

/-- The mixed derivative in the first two of three variables. -/
def mixedDeriv (F : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  deriv (fun u => deriv (fun v => F ![u, v, z 2]) (z 1)) (z 0)

/-- The integral over a cube that is moved to the heights `-σ Y₀` and `-τ Y₁`, against the kernels
of the first two variables. -/
def cellIntegral (N : ℕ) (Y : Fin 3 → ℝ) (F : (Fin 3 → ℂ) → ℂ) (k : Fin 3 → ℤ) (σ τ : ℝ) : ℂ :=
  ∫ x in cell N k, F (complexPoint x ![-(σ * Y 0), -(τ * Y 1), 0]) *
    (doubleKernel N (x 0 - σ * Y 0 * I) * doubleKernel N (x 1 - τ * Y 1 * I))

section Three

variable {U : Set (Fin 3 → ℂ)} {F : (Fin 3 → ℂ) → ℂ} {Y : Fin 3 → ℝ} {B : ℝ}
  {S : Finset (Fin 3 → ℤ)}

/-- The point with given real and imaginary parts, by coordinates. -/
theorem complexPoint_vec (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) : complexPoint ![x₀, x₁, x₂] ![y₀, y₁, y₂] =
    ![(x₀ : ℂ) + y₀ * I, (x₁ : ℂ) + y₁ * I, (x₂ : ℂ) + y₂ * I] := by
  ext i
  fin_cases i <;> rfl

/-- The points of a cell of the space, by coordinates. -/
theorem vec_mem_cell {k : Fin 3 → ℤ} {x₀ x₁ x₂ : ℝ} : ![x₀, x₁, x₂] ∈ cell N k ↔
    x₀ ∈ Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ∧
    x₁ ∈ Icc ((k 1 : ℝ) / N) (((k 1 : ℝ) + 1) / N) ∧
    x₂ ∈ Icc ((k 2 : ℝ) / N) (((k 2 : ℝ) + 1) / N) := by
  simp only [cell, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  tauto

/-- A point is holomorphic in its first coordinate. -/
theorem differentiable_vec_zero (c d : ℂ) : Differentiable ℂ fun u : ℂ => ![u, c, d] :=
  differentiable_pi.2 fun i => by fin_cases i <;> simp

/-- A point is holomorphic in its second coordinate. -/
theorem differentiable_vec_one (u d : ℂ) : Differentiable ℂ fun v : ℂ => ![u, v, d] :=
  differentiable_pi.2 fun i => by fin_cases i <;> simp

/-- A point is holomorphic in its last two coordinates. -/
theorem differentiable_vec_pair (u : ℂ) : Differentiable ℂ fun p : ℂ × ℂ => ![u, p.1, p.2] :=
  differentiable_pi.2 fun i => by
    fin_cases i
    exacts [differentiable_const _, differentiable_fst, differentiable_snd]

/-- The derivative in the second variable is differentiable in the first. -/
theorem differentiableOn_deriv_one (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (c d : ℂ) :
    DifferentiableOn ℂ (fun u => deriv (fun v => F ![u, v, d]) c)
      ((fun u => ![u, c, d]) ⁻¹' U) := by
  refine ((StableMappingClass.Moduli.differentiableOn_fderiv_apply hU hF (Pi.single 1 1)).comp
    (differentiable_vec_zero c d).differentiableOn fun u hu => hu).congr fun u hu => ?_
  have h1 : HasDerivAt (fun v : ℂ => ![u, v, d]) (Pi.single 1 1 : Fin 3 → ℂ) c :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_const _ _, hasDerivAt_id _, hasDerivAt_const _ _]
  exact ((hF.differentiableAt (hU.mem_nhds hu)).hasFDerivAt.comp_hasDerivAt _ h1).deriv

/-- The sum over the second and third variable, moved to the height `-τ Y₁`. -/
def planeIntegral (N : ℕ) (Y : ℝ) (F : (Fin 3 → ℂ) → ℂ) (t : ℤ × ℤ) (u : ℂ) : ℂ :=
  ∑ τ ∈ ({1, -1} : Finset ℝ), τ * kernelLine N Y
    (fun v => N * ∫ s : ℝ in (t.2 : ℝ) / N..((t.2 : ℝ) + 1) / N, F ![u, v, s]) t.1 τ

/-- The integrand of the integral over a cube is continuous. -/
theorem continuousOn_mul_kernel (hF : ContinuousOn F U) (hN : 0 < N) {k : Fin 3 → ℤ} {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hmem : ∀ x ∈ cell N k, complexPoint x ![-α, -β, 0] ∈ U) :
    ContinuousOn (fun x : Fin 3 → ℝ => F (complexPoint x ![-α, -β, 0]) *
      (doubleKernel N (x 0 - α * I) * doubleKernel N (x 1 - β * I))) (cell N k) := by
  refine (hF.comp (by fun_prop) hmem).fun_mul ?_
  exact (((continuous_doubleKernel_line hN hα).comp (continuous_apply (0 : Fin 3))).mul
    ((continuous_doubleKernel_line hN hβ).comp (continuous_apply (1 : Fin 3)))).continuousOn

/-- The integral over the first variable of the sum over the other two. -/
theorem kernelLine_planeIntegral {a b c : ℤ} {σ : ℝ}
    (hc : ∀ τ ∈ ({1, -1} : Finset ℝ), ContinuousOn (fun x : Fin 3 → ℝ =>
      F (complexPoint x ![-(σ * Y 0), -(τ * Y 1), 0]) *
        (doubleKernel N (x 0 - σ * Y 0 * I) * doubleKernel N (x 1 - τ * Y 1 * I)))
          (cell N ![a, b, c])) :
    IntervalIntegrable (fun x : ℝ => planeIntegral N (Y 1) F (b, c) (x - σ * Y 0 * I) *
      doubleKernel N (x - σ * Y 0 * I)) volume ((a : ℝ) / N) (((a : ℝ) + 1) / N) ∧
    kernelLine N (Y 0) (planeIntegral N (Y 1) F (b, c)) a σ =
      N * ∑ τ ∈ ({1, -1} : Finset ℝ), τ * cellIntegral N Y F ![a, b, c] σ τ := by
  set J : ℝ → ℝ → ℂ := fun τ x =>
    ∫ y : ℝ in (b : ℝ) / N..((b : ℝ) + 1) / N, ∫ z : ℝ in (c : ℝ) / N..((c : ℝ) + 1) / N,
      F (complexPoint ![x, y, z] ![-(σ * Y 0), -(τ * Y 1), 0]) *
        (doubleKernel N (x - σ * Y 0 * I) * doubleKernel N (y - τ * Y 1 * I))
  have hJ : ∀ τ ∈ ({1, -1} : Finset ℝ),
      IntervalIntegrable (J τ) volume ((a : ℝ) / N) (((a : ℝ) + 1) / N) ∧
        cellIntegral N Y F ![a, b, c] σ τ =
          ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N, J τ x := fun τ hτ => by
    have h := setIntegral_cell_three (hc τ hτ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact h
  have hq : ∀ x : ℝ, planeIntegral N (Y 1) F (b, c) (x - σ * Y 0 * I) *
      doubleKernel N (x - σ * Y 0 * I) = N * (J 1 x - J (-1) x) := fun x => by
    have h1 : ∀ τ : ℝ, kernelLine N (Y 1) (fun v => N * ∫ s : ℝ in (c : ℝ) / N..((c : ℝ) + 1) / N,
        F ![x - σ * Y 0 * I, v, s]) b τ * doubleKernel N (x - σ * Y 0 * I) = N * J τ x := by
      intro τ
      simp only [kernelLine, J]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [mul_assoc, mul_assoc, ← intervalIntegral.integral_mul_const]
      refine congrArg _ (intervalIntegral.integral_congr fun z _ => ?_)
      simp only [complexPoint_vec]
      push_cast
      ring_nf
    rw [planeIntegral, Finset.sum_pair (by norm_num)]
    push_cast
    linear_combination h1 1 - h1 (-1)
  have h1 := hJ 1 (by simp)
  have h2 := hJ (-1) (by simp)
  simp only [kernelLine, hq]
  refine ⟨(h1.1.sub h2.1).const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1.1 h2.1, ← h1.2, ← h2.2,
    Finset.sum_pair (by norm_num)]
  push_cast
  ring

/-- The Cauchy estimate for the derivative at the centre of a cell. -/
theorem norm_deriv_center_le {g : ℂ → ℂ} {V : Set ℂ} {b : ℤ} (hg : DifferentiableOn ℂ g V)
    (hN : 0 < N) (h : ∀ v : ℂ, v.re ∈ Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N) →
      |v.im| ≤ 1 / (2 * N) → v ∈ V ∧ ‖g v‖ ≤ B) :
    ‖deriv g ((2 * b + 1) / (2 * N))‖ ≤ 2 * N * B := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hR : (0 : ℝ) < 1 / (2 * N) := by positivity
  have hball : ∀ v ∈ Metric.closedBall ((2 * (b : ℂ) + 1) / (2 * N)) (1 / (2 * N)),
      v ∈ V ∧ ‖g v‖ ≤ B := fun v hv => by
    rw [mem_closedBall_iff_norm, show (2 * (b : ℂ) + 1) / (2 * N) =
      ((2 * (b : ℝ) + 1) / (2 * N) : ℝ) by push_cast; rfl] at hv
    have h1 := abs_le.1 ((abs_re_le_norm _).trans hv)
    have h2 := (abs_im_le_norm _).trans hv
    rw [sub_re, ofReal_re] at h1
    rw [sub_im, ofReal_im, sub_zero] at h2
    have h3 : (2 * (b : ℝ) + 1) / (2 * N) = b / N + 1 / (2 * N) := by field_simp
    have h4 : ((b : ℝ) + 1) / N = b / N + 1 / (2 * N) + 1 / (2 * N) := by
      field_simp
      ring
    exact h v ⟨by linarith, by linarith⟩ h2
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hg.diffContOnCl_ball fun v hv =>
    (hball v hv).1) fun v hv => (hball v (Metric.sphere_subset_closedBall hv)).2).trans_eq ?_
  field_simp

/-- **Three variables**: derivatives in the first two and a plain sum in the third. -/
theorem norm_sum_mixedDeriv_sub_le (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hN : 0 < N)
    (hY : ∀ j, 1 ≤ 2 * N * Y j) (S : Finset (Fin 3 → ℤ))
    (hmem : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ Y i) → complexPoint x y ∈ U)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ Y i) →
      (j = 2 ∨ y 2 = 0) → ‖F (complexPoint x y)‖ * Real.exp (-(2 * π * N * |y 2|)) ≤ B)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ Y i) → |y 2| = Y 2 →
      ‖F (complexPoint x y)‖ * Real.exp (-(2 * π * N * Y 2)) ≤ B) :
    ‖(∑ k ∈ S, mixedDeriv F (complexPoint (cellCenter N k) 0)) - (2 * π * I * N ^ 2) ^ 2 * N *
      ∑ k ∈ S, ∑ σ ∈ ({1, -1} : Finset ℝ), ∑ τ ∈ ({1, -1} : Finset ℝ),
        σ * τ * cellIntegral N Y F k σ τ‖ ≤ S.card * (4000 * N ^ 3 * (∑ j, Y j) * B) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpos : ∀ j, 0 < Y j := fun j => by
    have := hY j
    by_contra! h
    nlinarith
  have hB : 0 ≤ B := le_trans (by positivity) (hline k₀ hk₀ _ (cellCenter_mem_cell N k₀) Y
    (fun i => (abs_of_pos (hpos i)).le) (abs_of_pos (hpos 2)))
  have hle : ∀ a : ℤ, (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := fun a => by gcongr; linarith
  have hc : ∀ a : ℤ, (2 * (a : ℝ) + 1) / (2 * N) ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) := by
    intro a
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith
  have hc' : ∀ a : ℤ, (2 * (a : ℂ) + 1) / (2 * N) = ((2 * (a : ℝ) + 1) / (2 * N) : ℝ) := fun a => by
    push_cast; rfl
  have hσ' : ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ (j : Fin 3) (x : ℝ),
      (x : ℂ) - σ * Y j * I = x + (-(σ * Y j) : ℝ) * I ∧ |-(σ * Y j)| ≤ Y j := fun σ h j x => by
    refine ⟨by push_cast; ring, le_of_eq ?_⟩
    rw [abs_neg, abs_mul, show |σ| = 1 by revert σ; simp, one_mul, abs_of_pos (hpos j)]
  have hY0 : ∀ j, |(0 : ℝ)| ≤ Y j := fun j => by simpa using (hpos j).le
  have hall : ∀ {y₀ y₁ y₂ : ℝ}, |y₀| ≤ Y 0 → |y₁| ≤ Y 1 → |y₂| ≤ Y 2 →
      ∀ i, |(![y₀, y₁, y₂] : Fin 3 → ℝ) i| ≤ Y i := fun h0 h1 h2 i => by
    fin_cases i
    exacts [h0, h1, h2]
  -- the indices as triples
  set e : (Fin 3 → ℤ) → ℤ × (ℤ × ℤ) := fun k => (k 0, (k 1, k 2))
  have he : Function.Injective e := fun k l h => by
    simp only [e, Prod.mk.injEq] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have hvec : ∀ k : Fin 3 → ℤ, ![k 0, k 1, k 2] = k := fun k => by
    ext i
    fin_cases i <;> rfl
  set T := S.image e
  have hT : ∀ {k : ℤ × (ℤ × ℤ)}, k ∈ T ↔ ![k.1, k.2.1, k.2.2] ∈ S := fun {k} => by
    simp only [T, Finset.mem_image]
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨l, hl, rfl⟩
    rwa [hvec]
  have hcont : ∀ k ∈ S, ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ τ ∈ ({1, -1} : Finset ℝ), ContinuousOn
      (fun x : Fin 3 → ℝ => F (complexPoint x ![-(σ * Y 0), -(τ * Y 1), 0]) *
        (doubleKernel N (x 0 - σ * Y 0 * I) * doubleKernel N (x 1 - τ * Y 1 * I))) (cell N k) :=
    fun k hk σ hσ τ hτ => by
      have h := continuousOn_mul_kernel (α := σ * Y 0) (β := τ * Y 1) hF.continuousOn hN
        (mul_ne_zero (by rintro rfl; simp at hσ) (hpos 0).ne')
        (mul_ne_zero (by rintro rfl; simp at hτ) (hpos 1).ne')
        fun x hx => hmem k hk x hx _ (hall (hσ' σ hσ 0 0).2 (hσ' τ hτ 1 0).2 (hY0 2))
      simpa using h
  have hfacet : ∀ (j : Fin 3) {k : ℤ × (ℤ × ℤ)}, k ∈ T → ∀ {x : Fin 3 → ℝ},
      x ∈ cell N ![k.1, k.2.1, k.2.2] →
      (x j = ((![k.1, k.2.1, k.2.2] : Fin 3 → ℤ) j : ℝ) / N ∧
        ![k.1, k.2.1, k.2.2] - Pi.single j 1 ∉ S ∨
        x j = (((![k.1, k.2.1, k.2.2] : Fin 3 → ℤ) j : ℝ) + 1) / N ∧
        ![k.1, k.2.1, k.2.2] + Pi.single j 1 ∉ S) → IsOuterFacet N S j x :=
    fun j k hk x hx h => ⟨_, hT.1 hk, hx, h⟩
  have key := norm_sum_deriv_add_le (S := T)
    (p := fun t u => deriv (fun v => F ![u, v, (2 * t.2 + 1) / (2 * N)]) ((2 * t.1 + 1) / (2 * N)))
    (q := fun t u => -(2 * π * I * N ^ 2) * planeIntegral N (Y 1) F t u)
    (A := 2 * N * B) (C := 8 * π * N ^ 2 * Y 1 * B + 4 * π * N * ((4 + 4 * N * Y 2) * B))
    (fun t => hU.preimage (differentiable_vec_zero _ _).continuous)
    (fun t => differentiableOn_deriv_one hU hF _ _) hN (hY 0) (by positivity)
    (fun k hk x hx y hy => ?_) (fun k hk x hx y hy => ?_) (fun k hk σ hσ => ?_)
    fun a x hx σ hσ => ?_
  · have hz : ∀ (k : Fin 3 → ℤ) j, complexPoint (cellCenter N k) 0 j = (2 * k j + 1) / (2 * N) :=
      fun k j => by simp [cellCenter]
    have hsum : ∀ k ∈ S, ∀ σ ∈ ({1, -1} : Finset ℝ), kernelLine N (Y 0)
        (fun u => -(2 * π * I * N ^ 2) * planeIntegral N (Y 1) F (k 1, k 2) u) (k 0) σ =
        -(2 * π * I * N ^ 2) * (N * ∑ τ ∈ ({1, -1} : Finset ℝ), τ * cellIntegral N Y F k σ τ) :=
      fun k hk σ hσ => by
        have h := (kernelLine_planeIntegral (N := N) (a := k 0) (b := k 1) (c := k 2) (F := F)
          (Y := Y) (σ := σ) fun τ hτ => by rw [hvec]; exact hcont k hk σ hσ τ hτ).2
        rw [hvec] at h
        rw [← h, kernelLine, kernelLine, ← intervalIntegral.integral_const_mul]
        simp only [mul_assoc]
    rw [Finset.sum_image he.injOn, Finset.card_image_of_injective S he] at key
    refine le_of_eq_of_le ?_ (key.trans ?_)
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
      have h1 := hsum k hk 1 (by simp)
      have h2 := hsum k hk (-1) (by simp)
      simp only [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at h1 h2 ⊢
      simp only [mixedDeriv, hz, e, h1, h2]
      ring
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : 8 * π * N ^ 2 * Y 0 * (2 * N * B) + 4 * π * N * (8 * π * N ^ 2 * Y 1 * B +
          4 * π * N * ((4 + 4 * N * Y 2) * B)) ≤ N ^ 3 * B * (16 * π * Y 0 + 32 * π ^ 2 * Y 1 +
            192 * π ^ 2 * Y 2) := by
        have := hY 2
        have : 0 ≤ N ^ 2 * B * π ^ 2 := by positivity
        nlinarith
      have h2 : 16 * π * Y 0 + 32 * π ^ 2 * Y 1 + 192 * π ^ 2 * Y 2 ≤ 4000 * ∑ j, Y j := by
        have h3 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
        rw [Fin.sum_univ_three]
        nlinarith [hpos 0, hpos 1, hpos 2, Real.pi_le_four]
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
      ring
  · have h := hmem _ (hT.1 hk) _ (vec_mem_cell.2 ⟨hx, hc k.2.1, hc k.2.2⟩) _
      (hall hy (hY0 1) (hY0 2))
    rw [complexPoint_vec, ofReal_zero, zero_mul, add_zero, add_zero, ← hc', ← hc'] at h
    exact h
  · have hx' : x ∈ Icc ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N) := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [left_mem_Icc.2 (hle _), right_mem_Icc.2 (hle _)]
    refine norm_deriv_center_le (V := (fun v => ![(x : ℂ) + y * I, v,
      (2 * (k.2.2 : ℂ) + 1) / (2 * N)]) ⁻¹' U) (hF.comp
        (differentiable_vec_one _ _).differentiableOn fun v hv => hv) hN fun v h1 h2 => ?_
    have h3 : |v.im| ≤ Y 1 := h2.trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith [hY 1])
    have h4 : ![x, v.re, (2 * (k.2.2 : ℝ) + 1) / (2 * N)] ∈ cell N ![k.1, k.2.1, k.2.2] :=
      vec_mem_cell.2 ⟨hx', h1, hc k.2.2⟩
    have h5 := hmem _ (hT.1 hk) _ h4 _ (hall hy h3 (hY0 2))
    have h6 := hside 0 _ (hfacet 0 hk h4 (hx.imp (And.imp_right fun h => ?_)
      (And.imp_right fun h => ?_))) _ (hall hy h3 (hY0 2)) (.inr rfl)
    · rw [complexPoint_vec, re_add_im, ofReal_zero, zero_mul, add_zero, ← hc'] at h5 h6
      exact ⟨h5, by simpa using h6⟩
    all_goals
      rw [hT] at h
      refine fun h' => h ?_
      convert h' using 1
      ext i
      fin_cases i <;> simp
  · simp only [mul_assoc (-(2 * π * I * N ^ 2) : ℂ)]
    exact (kernelLine_planeIntegral fun τ hτ => hcont _ (hT.1 hk) σ hσ τ hτ).1.const_mul _
  · set T' := (T.filter fun k => k.1 = a).image fun k => k.2
    have hinj : InjOn (fun k : ℤ × (ℤ × ℤ) => k.2) (T.filter fun k => k.1 = a) := fun k hk l hl h =>
      Prod.ext ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hl).2.symm) h
    have hT' : ∀ {t : ℤ × ℤ}, t ∈ T' ↔ (a, t) ∈ T := fun {t} => by
      simp only [T', Finset.mem_image, Finset.mem_filter]
      exact ⟨by rintro ⟨k, ⟨hk, rfl⟩, rfl⟩; exact hk, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hσ' σ hσ 0 x
    have h := norm_sum_pair_le (S := T') (G := fun v s => F ![(x : ℂ) - σ * Y 0 * I, v, s])
      (W := (fun p : ℂ × ℂ => ![(x : ℂ) - σ * Y 0 * I, p.1, p.2]) ⁻¹' U) (Y := Y 1) (Z := Y 2)
      (B := B) (hU.preimage (differentiable_vec_pair _).continuous)
      (hF.comp (differentiable_vec_pair _).differentiableOn fun v hv => hv) hN (hY 1) (hY 2)
      hB (fun t ht v hv s hs y z hy hz => ?_) (fun t ht v hv s hs y hy => ?_)
      (fun t ht v hv s hs y z hy hz => ?_) fun t ht v hv s hs y z hy hz => ?_
    · rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at h
      simpa only [planeIntegral, neg_mul, sub_neg_eq_add] using h
    · have h3 := hmem _ (hT.1 (hT'.1 ht)) ![x, v, s] (vec_mem_cell.2 ⟨hx, hv, hs⟩) _ (hall h2 hy hz)
      rw [complexPoint_vec, ← h1] at h3
      exact h3
    · have hv' : v ∈ Icc ((t.1 : ℝ) / N) (((t.1 : ℝ) + 1) / N) := by
        rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [left_mem_Icc.2 (hle _), right_mem_Icc.2 (hle _)]
      have h3 := hside 1 ![x, v, s] (hfacet 1 (hT'.1 ht) (vec_mem_cell.2 ⟨hx, hv', hs⟩) (hv.imp
        (And.imp_right fun h => ?_) (And.imp_right fun h => ?_))) _ (hall h2 hy (hY0 2)) (.inr rfl)
      · rw [complexPoint_vec, ← h1, ofReal_zero, zero_mul, add_zero] at h3
        simpa using h3
      all_goals
        rw [hT', hT] at h
        refine fun h' => h ?_
        convert h' using 1
        ext i
        fin_cases i <;> simp
    · have hs' : s ∈ Icc ((t.2 : ℝ) / N) (((t.2 : ℝ) + 1) / N) := by
        rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [left_mem_Icc.2 (hle _), right_mem_Icc.2 (hle _)]
      have h3 := hside 2 ![x, v, s] (hfacet 2 (hT'.1 ht) (vec_mem_cell.2 ⟨hx, hv, hs'⟩) (hs.imp
        (And.imp_right fun h => ?_) (And.imp_right fun h => ?_))) _ (hall h2 hy hz) (.inl rfl)
      · rw [complexPoint_vec, ← h1] at h3
        exact h3
      all_goals
        rw [hT', hT] at h
        refine fun h' => h ?_
        convert h' using 1
        ext i
        fin_cases i <;> simp
    · have h3 := hline _ (hT.1 (hT'.1 ht)) ![x, v, s] (vec_mem_cell.2 ⟨hx, hv, hs⟩) _
        (hall h2 hy hz.le) hz
      rw [complexPoint_vec, ← h1] at h3
      exact h3

end Three

end KashaevVolumeConjecture.LatticeSaddle
