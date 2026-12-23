import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeBall

/-!
# A lattice sum that does not vanish

Let the terms of a finite sum be a constant times `exp h` at the centres of the cubes of a set `S`
of indices, and small outside `S`.  If `h` is below a level on the lines and outer facets of the
cubes, the sum is close to an integral over the cubes carried into a plane `x + i (v + A (x - x₀))`.
When the real part of that integral near the saddle outweighs the rest of the plane and all the
errors, the sum is not zero.  All constants are explicit.

## Main results

* `VolumeConjecture.ModularityAux.sum_ne_zero_of_plane`: the criterion.
-/

noncomputable section

open MeasureTheory Set Matrix VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- A sum over `T` is not zero when its terms are `K exp h` at the centres of the cubes of `S` and
at most `‖K‖ exp b₀` elsewhere, `h` has real part at most `b` on the lines and the outer facets,
at most `b₁` on the plane off `G`, and the integral over `G` outweighs the errors. -/
theorem sum_ne_zero_of_plane {U : Set (Fin n → ℂ)} {h : (Fin n → ℂ) → ℂ} {N : ℕ}
    {Y : Fin n → ℝ} {Ym b b₀ b₁ L I : ℝ} {h₀ : ℂ} {x₀ v : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {G : Set (Fin n → ℝ)}
    {S T : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} {K : ℂ}
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) (hN : 0 < N)
    (hY : ∀ j, 0 < Y j) (hYm : ∀ j, Y j ≤ Ym)
    (hexp : ∀ j, Real.exp (-(2 * Real.pi * N * Y j)) ≤ 1 / 2)
    (hST : S ⊆ T) (hK : K ≠ 0)
    (ha : ∀ k ∈ S, a k = K * Complex.exp (h (complexPoint (cellCenter N k) 0)))
    (hrest : ∀ k ∈ T, k ∉ S → ‖a k‖ ≤ ‖K‖ * Real.exp b₀)
    (hmemY : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| = Y j →
      (h (complexPoint x (Pi.single j y))).re - 2 * Real.pi * N * Y j ≤ b)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ y, |y| ≤ Y j →
      (h (complexPoint x (Pi.single j y))).re - 2 * Real.pi * N * |y| ≤ b)
    (hseg : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      (h (complexPoint x (s • (v + A *ᵥ (x - x₀))))).re ≤ b)
    (hL : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * ((v + A *ᵥ (x - x₀)) i : ℂ)) j‖ ≤ L)
    (hG : G ⊆ ⋃ k ∈ S, cell N k) (hGm : MeasurableSet G)
    (hI : I ≤ (∫ x in G, Complex.exp (h (complexPoint x (v + A *ᵥ (x - x₀))) - h₀)).re)
    (hfar : ∀ k ∈ S, ∀ x ∈ cell N k, x ∉ G →
      (h (complexPoint x (v + A *ᵥ (x - x₀)))).re ≤ b₁)
    (hbound : T.card * Real.exp (b₀ - h₀.re) +
        S.card * (4 * n + N * (4 * n * Ym + 2 * n * L)) * Real.exp (b - h₀.re) +
        ‖(1 + Complex.I • A.map Complex.ofReal).det‖ * S.card * Real.exp (b₁ - h₀.re) <
      (N : ℝ) ^ n * ‖(1 + Complex.I • A.map Complex.ofReal).det‖ * I) :
    ∑ k ∈ T, a k ≠ 0 := by
  intro hzero
  have hmain := norm_sum_sub_setIntegral_biUnion_le (F := fun z => Complex.exp (h z))
    (B := Real.exp b) (L := L) hU hh.cexp hN hY hYm hexp hmemY hmemv
    (fun k hk x hx j y hy => by
      rw [Complex.norm_exp, ← Real.exp_add, ← sub_eq_add_neg]
      exact Real.exp_le_exp.2 (hline k hk x hx j y hy))
    (fun j x hx y hy => by
      rw [Complex.norm_exp, ← Real.exp_add, ← sub_eq_add_neg]
      exact Real.exp_le_exp.2 (hside j x hx y hy))
    (fun j x hx s hs => by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (hseg j x hx s hs)) hL
  set D := (1 + Complex.I • A.map Complex.ofReal).det
  set W := ⋃ k ∈ S, cell N k
  set g : (Fin n → ℝ) → ℂ := fun x => Complex.exp (h (complexPoint x (v + A *ᵥ (x - x₀))))
  set E := ∑ k ∈ S, Complex.exp (h (complexPoint (cellCenter N k) 0))
  have hWi : IntegrableOn g W := integrableOn_affineShift hh.cexp hmemv
  have hWt := (isCompact_biUnion_cell N S).measure_lt_top (μ := volume)
  -- the part of the plane off `G`
  have hfar' : ‖(∫ x in W, g x) - ∫ x in G, g x‖ ≤ S.card / (N : ℝ) ^ n * Real.exp b₁ := by
    rw [← setIntegral_sdiff hGm hWi hG]
    refine (norm_setIntegral_le_of_norm_le_const (C := Real.exp b₁)
      ((measure_mono Set.sdiff_subset).trans_lt hWt) fun x hx => ?_).trans ?_
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx.1
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (hfar k hk x hxk hx.2)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((measureReal_mono (μ := volume) Set.sdiff_subset
        hWt.ne).trans (volume_real_biUnion_cell_le S)) (Real.exp_pos b₁).le
  -- the integral near the saddle
  have hcore : Real.exp h₀.re * I ≤ ‖∫ x in G, g x‖ := by
    have e : ∫ x in G, g x = Complex.exp h₀ *
        ∫ x in G, Complex.exp (h (complexPoint x (v + A *ᵥ (x - x₀))) - h₀) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [g, ← Complex.exp_add, add_sub_cancel])
    rw [e, norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (hI.trans (Complex.re_le_norm _)) (Real.exp_pos _).le
  -- the terms off `S` carry the whole sum
  have hout : ‖E‖ ≤ T.card * Real.exp b₀ := by
    have h1 : ∑ k ∈ T \ S, a k = -(K * E) := by
      rw [eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_congr rfl ha,
        Finset.sum_sdiff hST, hzero]
    have h2 := norm_sum_le_of_le (T \ S) (f := a) (n := fun _ => ‖K‖ * Real.exp b₀) fun k hk =>
      hrest k (Finset.mem_sdiff.1 hk).1 (Finset.mem_sdiff.1 hk).2
    rw [h1, norm_neg, norm_mul, Finset.sum_const, nsmul_eq_mul, mul_left_comm] at h2
    refine (le_of_mul_le_mul_left h2 (norm_pos_iff.2 hK)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos b₀).le)
    exact Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNn : (0 : ℝ) < (N : ℝ) ^ n := pow_pos hN' n
  have hlow : (N : ℝ) ^ n * (‖D‖ * (Real.exp h₀.re * I - S.card / (N : ℝ) ^ n * Real.exp b₁)) ≤
      T.card * Real.exp b₀ + S.card * (4 * n + N * (4 * n * Ym + 2 * n * L)) * Real.exp b := by
    refine le_trans ?_ (add_le_add hout hmain)
    refine le_trans ?_ (norm_le_norm_add_norm_sub _ _)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [norm_le_norm_add_norm_sub' (∫ x in G, g x) (∫ x in W, g x),
        norm_sub_rev (∫ x in G, g x) (∫ x in W, g x)]) (norm_nonneg D)) hNn.le
  have hexp₁ : ∀ c : ℝ, Real.exp (c - h₀.re) * Real.exp h₀.re = Real.exp c := fun c => by
    rw [← Real.exp_add, sub_add_cancel]
  have hb := mul_lt_mul_of_pos_right hbound (Real.exp_pos h₀.re)
  rw [add_mul, add_mul, mul_assoc _ (Real.exp (b₀ - h₀.re)), mul_assoc _ (Real.exp (b - h₀.re)),
    mul_assoc _ (Real.exp (b₁ - h₀.re)), hexp₁, hexp₁, hexp₁] at hb
  have e : (N : ℝ) ^ n * (‖D‖ * (Real.exp h₀.re * I - S.card / (N : ℝ) ^ n * Real.exp b₁)) =
      (N : ℝ) ^ n * ‖D‖ * I * Real.exp h₀.re - ‖D‖ * S.card * Real.exp b₁ := by
    field_simp
  linarith

end VolumeConjecture.ModularityAux

end
