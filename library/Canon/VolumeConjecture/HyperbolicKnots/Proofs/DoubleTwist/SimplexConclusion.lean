import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.InnerCells
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.JonesSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexTails
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Tails
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.GrowthRate

/-!
# Kashaev's conjecture for a double twist knot from the growth of its sum

Kashaev's invariants of a double twist knot are the sum of the mixed derivatives of `simplexTerm`
over the cells of a simplex.  The cells near the faces of the simplex do not matter if the growth
rate is larger than the rate on the faces.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.kashaevConjectureFor_of_eventually_tendsto`
-/

noncomputable section

open Complex Finset Filter Topology
open Hyperbolic VolumeConjecture.Expansion
open scoped Manifold Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots LatticeSaddle

variable {k l : ℤ}

/-- At the lattice colours the Gaussian term is at most `1`. -/
theorem norm_gaussTerm_le (n : ℕ) (r : ℤ) (a : ℕ) :
    ‖gaussTerm (n + 1) r (colourPoint n a)‖ ≤ 1 := by
  set u : ℝ := (2 * a + 1) / (2 * (n + 1)) with hu
  have h : colourPoint n a = u := by
    rw [colourPoint, hu]
    push_cast
    rfl
  rw [gaussTerm, h, show (2 * π * u : ℂ) = (2 * π * u : ℝ) by push_cast; rfl, ← ofReal_sin,
    norm_mul, norm_real, show (π * I * (n + 1 : ℕ) * (r * (u - 1 / 2) ^ 2) : ℂ) =
      (π * (n + 1 : ℕ) * (r * (u - 1 / 2) ^ 2) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]
  exact Real.abs_sin_le_one _

/-- The simplex has at most `N ^ 3` cells. -/
theorem card_simplexCells_le (N : ℕ) : (simplexCells N).card ≤ N ^ 3 := by
  refine card_image_le.trans ((card_filter_le _ _).trans_eq ?_)
  rw [card_product, card_product, card_range]
  ring

/-- The cells near the faces do not matter. -/
theorem eventually_norm_sum_sub_innerCells_le (k l : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ‖∑ i ∈ range N, bandSum N i k * bandSum N i l / sineProduct N i ^ 4 -
        4 / N ^ 4 * ∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l)
          (complexPoint (cellCenter N κ) 0)‖ ≤
        Real.exp (N * (6 * lobachevsky (π / 3) / π + ε)) := by
  set ρ := 6 * lobachevsky (π / 3) / π
  obtain ⟨η₀, hη₀, h₀⟩ := exists_norm_mixedDeriv_simplexTerm_le_exp k l (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hη₀)] with η hη
  filter_upwards [h₀, eventually_sineProduct_quotient_le (half_pos hε), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat 3).eventually_le_const hη.1,
    eventually_const_mul_pow_le_exp (4 + 32 * π ^ 2) 1 (half_pos hε)] with N h1 h2 hN hNη h3
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set E := Real.exp (N * (ρ + ε / 2)) with hE
  have hsub : innerCells N η ⊆ simplexCells N := by
    classical exact filter_subset _ _
  have hcells : ‖∑ κ ∈ simplexCells N \ innerCells N η, mixedDeriv (simplexTerm N k l)
      (complexPoint (cellCenter N κ) 0)‖ ≤ N ^ 3 * E := by
    refine (norm_sum_le_of_le _ (n := fun _ => E) fun κ hκ => ?_).trans ?_
    · obtain ⟨hκ1, hκ2⟩ := mem_sdiff.1 hκ
      obtain ⟨i, hi⟩ := exists_re_corner_le hκ1 hκ2
      refine h1 κ ?_ ⟨i, hi.trans (by linarith [hη.2])⟩
      simp only [simplexCells, mem_image, mem_filter, mem_product, mem_range, Prod.exists] at hκ1
      obtain ⟨a, b, s, h4, rfl⟩ := hκ1
      intro j
      fin_cases j <;> simp [cornerIndex] <;> omega
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact_mod_cast (card_le_card sdiff_subset).trans (card_simplexCells_le N)
  have hrest : ∀ R : ℕ → ℕ → ℕ → ℂ, (∀ a b s, s < N → ‖R a b s‖ ≤ 8 * π ^ 2 * E) →
      ‖∑ a ∈ range N, ∑ b ∈ range N, ∑ s ∈ range N, R a b s‖ ≤ N ^ 3 * (8 * π ^ 2 * E) := by
    intro R hR
    refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le _
      fun s hs => hR a b s (mem_range.1 hs)).trans_eq ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have key := sum_bandSum_mul_eq n k l
  rw [← sum_sdiff hsub] at key
  have hR := hrest (fun a b s => if a + b < s then gaussTerm (n + 1) k (colourPoint n a) *
    gaussTerm (n + 1) l (colourPoint n b) * (8 * π ^ 2 *
      (sineProduct (n + 1) s * sineProduct (n + 1) (s - a - b - 1) /
        (sineProduct (n + 1) (s - a) * sineProduct (n + 1) (s - b))) ^ 2) else 0) ?_
  · set R := ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ s ∈ range (n + 1),
      (if a + b < s then gaussTerm (n + 1) k (colourPoint n a) *
        gaussTerm (n + 1) l (colourPoint n b) * (8 * π ^ 2 *
          (sineProduct (n + 1) s * sineProduct (n + 1) (s - a - b - 1) /
            (sineProduct (n + 1) (s - a) * sineProduct (n + 1) (s - b))) ^ 2) else 0 : ℂ) with hRdef
    set D := ∑ κ ∈ simplexCells (n + 1) \ innerCells (n + 1) η, mixedDeriv
      (simplexTerm (n + 1) k l) (complexPoint (cellCenter (n + 1) κ) 0) with hD
    rw [show (n.succ : ℂ) = n + 1 by push_cast; rfl, key, mul_add, add_sub_right_comm,
      add_sub_cancel_right]
    have hN1 : (1 : ℝ) ≤ (n.succ : ℝ) := Nat.one_le_cast.2 hN
    have hn : ‖(n + 1 : ℂ)‖ = n.succ := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, hn, norm_ofNat,
      show (n.succ : ℝ) * (ρ + ε) = n.succ * (ε / 2) + n.succ * (ρ + ε / 2) by ring,
      Real.exp_add, ← hE]
    have hm : (0 : ℝ) < n.succ := Nat.cast_pos.2 hN
    have h5 : 4 / (n.succ : ℝ) ^ 4 * ‖D‖ ≤ 4 * E := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : ‖D‖ ≤ (n.succ : ℝ) ^ 4 * E := hcells.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by norm_num)) (Real.exp_nonneg _))
      linarith
    have h6 : 4 / (n.succ : ℝ) ^ 2 * ‖R‖ ≤ 32 * π ^ 2 * n.succ * E := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hR (by norm_num)).trans_eq ?_
      ring
    refine (add_le_add h5 h6).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)))
    rw [← add_mul, pow_one]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    linarith
  · intro a b s hs
    split_ifs with h
    · rw [norm_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (norm_gaussTerm_le n k a)
        (norm_nonneg _) (norm_gaussTerm_le n l b))).trans ?_
      have h5 := h2 a b s h hs
      simp only [sineProduct_two_mul] at h5
      rw [show (8 * π ^ 2 * (sineProduct (n + 1) s * sineProduct (n + 1) (s - a - b - 1) /
        (sineProduct (n + 1) (s - a) * sineProduct (n + 1) (s - b))) ^ 2 : ℂ) =
          (8 * π ^ 2 * (sineProduct (n + 1) s * sineProduct (n + 1) (s - a - b - 1) /
            (sineProduct (n + 1) (s - a) * sineProduct (n + 1) (s - b))) ^ 2 : ℝ) by
              push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    · rw [norm_zero]
      positivity

/-- A smaller error does not change the growth. -/
theorem tendsto_of_norm_sub_le {A T : ℕ → ℂ} {s ρ : ℝ} {V C : ℂ} (hρ : ρ < V.re)
    (h : Tendsto (fun N : ℕ => A N / (((N : ℝ) ^ s : ℝ) * cexp (N * V))) atTop (𝓝 C))
    (hT : ∀ᶠ N : ℕ in atTop, ‖T N - 4 / N ^ 2 * A N‖ ≤ Real.exp (N * ρ)) :
    Tendsto (fun N : ℕ => (N / (4 * π)) ^ 2 * T N / (((N : ℝ) ^ s : ℝ) * cexp (N * V)))
      atTop (𝓝 (C / (4 * π ^ 2))) := by
  have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 - s) _ (sub_pos.2 hρ)).comp
    tendsto_natCast_atTop_atTop).const_mul (1 / (4 * π) ^ 2)
  rw [mul_zero] at h0
  refine (h.div_const (4 * π ^ 2)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    h0)
  filter_upwards [hT, eventually_gt_atTop 0] with N hN h0
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 h0
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have hp : 0 < (N : ℝ) ^ s := Real.rpow_pos_of_pos hN0 _
  set D : ℂ := ((N : ℝ) ^ s : ℝ) * cexp (N * V) with hD
  have hDn : ‖D‖ = N ^ s * Real.exp (N * V.re) := by
    rw [hD, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hp.le]
    simp
  have e : A N / D / (4 * π ^ 2) - (N / (4 * π)) ^ 2 * T N / D =
      -((N / (4 * π)) ^ 2 * (T N - 4 / N ^ 2 * A N) / D) := by
    field_simp
    ring
  rw [dist_eq_norm, e, norm_neg, norm_div, hDn, norm_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_eq ?_
  rw [norm_pow, norm_div, norm_mul, norm_natCast, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_ofNat, Function.comp_apply, sub_eq_add_neg 2 s,
    Real.rpow_add hN0, Real.rpow_neg hN0.le, Real.rpow_ofNat,
    show N * ρ = -(V.re - ρ) * N + N * V.re by ring, Real.exp_add]
  field_simp

/-- **Kashaev's conjecture for a double twist knot from the growth of its sum** over the inner cells
of the simplex. -/
theorem kashaevConjectureFor_of_eventually_tendsto (hk : k ≠ 0) (hl : l ≠ 0) {K : SphereKnot}
    (hK : Knot.IsDoubleTwist k l K) {V : ℂ} (hV : 6 * lobachevsky (π / 3) / π < V.re)
    (ht : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ C ≠ 0, Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
      (∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0)) /
        (N ^ 5 * cexp (N * V))) atTop (𝓝 C))
    (hvol : (Hyperbolic.volume ↥K.complement).toReal = 2 * π * V.re) :
    ColoredJones.KashaevConjectureFor K := by
  set ρ := 6 * lobachevsky (π / 3) / π
  obtain ⟨η, ⟨C, hC, h⟩, hη⟩ := (ht.and
    (eventually_norm_sum_sub_innerCells_le k l (half_pos (sub_pos.2 hV)))).exists
  have h1 : Tendsto (fun N : ℕ => (∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l)
      (complexPoint (cellCenter N κ) 0)) / N ^ 2 / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * cexp (N * V)))
        atTop (𝓝 C) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hN2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have h2 : (N : ℝ) ^ (3 / 2 : ℝ) = √N ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
      norm_num
    have h3 : ((√N ^ 3 : ℝ) : ℂ) * (√N ^ 3 : ℝ) = N ^ 3 := by
      rw [← ofReal_mul, ← mul_pow, Real.mul_self_sqrt hN'.le]
      push_cast
      rfl
    have h4 : ((√N ^ 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [h2, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 5 hN2) (exp_ne_zero _))
      (mul_ne_zero (pow_ne_zero 2 hN2) (mul_ne_zero h4 (exp_ne_zero _)))]
    linear_combination (∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l)
      (complexPoint (cellCenter N κ) 0)) * N ^ 2 * cexp (N * V) * h3
  refine kashaevConjectureFor_of_tendsto (div_ne_zero hC (by simp [Real.pi_ne_zero]))
    (tendsto_of_norm_sub_le (T := fun N => ∑ i ∈ range N, bandSum N i k * bandSum N i l /
      sineProduct N i ^ 4) (ρ := ρ + (V.re - ρ) / 2) (by linarith) h1 ?_) ?_ hvol
  · filter_upwards [hη, eventually_gt_atTop 0] with N hN h0
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    rwa [show 4 / (N : ℂ) ^ 2 * ((∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l)
      (complexPoint (cellCenter N κ) 0)) / N ^ 2) = 4 / N ^ 4 * ∑ κ ∈ innerCells N η,
        mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0) by field_simp]
  · filter_upwards [eventually_gt_atTop 1] with N hN
    rw [norm_ofLink_eq_bandSum hk hl hK hN, norm_mul, norm_pow, norm_div, norm_mul]
    simp [abs_of_pos Real.pi_pos]

end KashaevVolumeConjecture.DoubleTwist

end
