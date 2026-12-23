import Canon.VolumeConjecture.Modularity.Proofs.CuspData
import Canon.VolumeConjecture.Modularity.Proofs.CuspExpansion
import Canon.VolumeConjecture.Modularity.Proofs.CuspNormBound
import Canon.VolumeConjecture.Modularity.Proofs.Twist.ConstantTerm

/-!
# The expansion of a q-Pochhammer sum at every cusp

At the cusp `a / c` the sum at `γ (ρ + k)` is the sum at `ρ` times the lattice sum over one box,
which has an expansion in `M⁻¹`, `M = c (ρ + k) + e`, the same for every box and every `ρ`, and a
remainder over the indices outside the region of the saddle.  There the real value is below the
rate, so the remainder is negligible; the leading coefficient is a non-zero factor times the sum
over the residues `cuspTwist`.

## Main results

* `VolumeConjecture.ModularityAux.exists_pos_realValue_le`: the margin outside the saddle region.
* `VolumeConjecture.ModularityAux.hasCuspExpansion_sumAt`: the expansion at every cusp.
-/

noncomputable section

open Complex Finset Filter Topology Asymptotics VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n}

/-- Outside the interior of the saddle region the real value is below the level by a margin,
uniformly on the unit cube. -/
theorem exists_pos_realValue_le {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ}
    (B : D.SaddleBounds x₀ v K R₀ Y cf r) (hout : OutOfRangeBelow D r) :
    ∃ η > 0, ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → x ∉ interior K →
      D.realValue x ≤ r - η := by
  have h : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1 \ interior K, D.realValue x < r := fun x hx => by
    have hx' : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨hx.1.1 i, hx.1.2 i⟩
    by_cases hr : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1
    · exact B.outside x hx' hr hx.2
    · obtain ⟨j, hj⟩ := not_forall.1 hr
      exact hout x hx' ⟨j, fun h => hj (Set.Ioo_subset_Icc_self h)⟩
  obtain ⟨η, hη, hle⟩ := (eventually_mem_nhdsWithin.and (eventually_forall_le_sub
    (isCompact_Icc.diff isOpen_interior) D.continuous_realValue.continuousOn h)).exists
  exact ⟨η, hη, fun x hx hK => hle x ⟨⟨fun i => (hx i).1, fun i => (hx i).2⟩, hK⟩⟩

/-- Eventually no symbol leaves the range on the saddle region. -/
theorem eventually_realArg_mem_Ico {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ}
    (B : D.SaddleBounds x₀ v K R₀ Y cf r) :
    ∀ᶠ M : ℝ in atTop, ∀ y ∈ K, ∀ j,
      (D.term j).realArg y + (D.term j).offset / M ∈ Set.Ico (0 : ℝ) 1 := by
  suffices h : ∀ j, ∀ᶠ M : ℝ in atTop, ∀ y ∈ K,
      (D.term j).realArg y + (D.term j).offset / M ∈ Set.Ico (0 : ℝ) 1 from
    (eventually_all.2 h).mono fun M h y hy j => h j y hy
  intro j
  obtain ⟨δ, hδ, h₀, h₁⟩ := (eventually_mem_nhdsWithin.and ((eventually_forall_le_sub B.isCompact
    (D.term j).continuous_realArg.continuousOn.neg (ς := 0)
    fun x hx => neg_lt_zero.2 (B.inner x hx j).1).and (eventually_forall_le_sub B.isCompact
    (D.term j).continuous_realArg.continuousOn fun x hx => (B.inner x hx j).2))).exists
  have hlim : Tendsto (fun M : ℝ => ((D.term j).offset : ℝ) / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hlim.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)] with M hM y hy
  have e₀ := h₀ y hy
  simp only [Pi.neg_apply] at e₀
  exact ⟨by linarith [hM.1], by linarith [hM.2, h₁ y hy]⟩

/-- The constant of the expansion at a cusp is not zero. -/
theorem sum_exp_splitCoeff_mul_integral_ne_zero (hD : IsSplittable D) {x₀ v : Fin n → ℝ}
    {K R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ} (B : D.SaddleBounds x₀ v K R₀ Y cf r) {a b e : ℤ}
    {c : ℕ} (hc : 0 < c) (hdet : a * e - b * c = 1)
    (htwist : cuspTwist D c (exp (-(2 * π * I * a / c)))
      (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0) :
    (∑ ρ ∈ Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c,
        exp (splitCoeff D a c e ρ 0 (complexPoint x₀ v))) *
      ∫ u : Fin n → ℝ, exp (saddleForm D.potential (complexPoint x₀ v) (realVec u)) ≠ 0 := by
  have hz₀ : complexPoint x₀ v ∈ D.domain := B.mem_domain B.mem_set v
  have hfg : ∀ᶠ z in 𝓝 (complexPoint x₀ v), ∀ w,
      HasDerivAt (fun t : ℂ => D.potential (z + t • w)) (∑ i, D.gradient z i * w i) 0 := by
    filter_upwards [D.isOpen_domain.mem_nhds hz₀] with z hz w
    simpa [DilogData.lineDeriv_eq_sum] using D.hasDerivAt_potential_line (z := z) (q := w) (t := 0)
      (by simpa using hz)
  rw [sum_exp_splitCoeff_zero hD hc ⟨b, by linarith⟩ hz₀ B.critical]
  simp only [mul_div_assoc] at htwist ⊢
  refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) htwist) (integral_exp_saddleForm_ne_zero
    D.isOpen_domain hz₀ D.differentiableOn_potential
    (fderiv_eq_zero_of_gradient D.isOpen_domain hz₀ D.differentiableOn_potential hfg.self_of_nhds
      (funext B.critical))
    (S := {x | x₀ + x ∈ interior R₀})
    ((isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa using B.mem_interior))
    (half_pos B.form_pos) (fun x hx => ?_) hfg fun w i => D.hasDerivAt_gradient hz₀ w i)
  have e : complexPoint x₀ v + realVec x = complexPoint (x₀ + x) v := by
    funext i; simp [realVec]; ring
  have h := B.re_plane_le (interior_subset hx)
  rwa [add_sub_cancel_left, ← e] at h

/-- **The expansion at every cusp.** With certified bounds at a saddle `z₀`, the bound out of
range, sums without zeros and non-zero sums over the residues, the sum has an expansion at every
cusp with the rate at `z₀`. -/
theorem hasCuspExpansion_sumAt (hD : IsSplittable D) {x₀ v : Fin n → ℝ}
    {K R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ} (B : D.SaddleBounds x₀ v K R₀ Y cf r)
    (hσ : D.signSum + n = 3) (hout : OutOfRangeBelow D r)
    (hne : ∀ q : ℕ, 1 ≤ q → ∀ z : ℂ, IsPrimitiveRoot z q → sumAt D q z ≠ 0)
    (htwist : ∀ (a : ℤ) (c : ℕ), 0 < c → IsCoprime a c →
      cuspTwist D c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0) :
    HasCuspExpansion (fun x : ℚ => sumAt D x.den (exp (-(2 * π * I * (x : ℂ)))))
      (D.rate (complexPoint x₀ v)) := by
  classical
  intro a b e c hc hdet
  have hac : IsCoprime a c := ⟨e, -b, by linear_combination hdet⟩
  obtain ⟨φ, hφ₀, hφ⟩ := exists_box_expansion D hD B hσ hc hdet
  refine ⟨φ, fun h => ?_, fun ρ m => ?_⟩
  · rw [h, eq_comm] at hφ₀
    exact mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2
      (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hc)) n).ne'))
      (sum_exp_splitCoeff_mul_integral_ne_zero hD B hc hdet (htwist a c hc hac)) hφ₀
  obtain ⟨C, M₁, hC⟩ := hφ m
  obtain ⟨η, hη, hmargin⟩ := exists_pos_realValue_le B hout
  set q := ρ.den with hq
  have hq0 : 0 < q := ρ.den_pos
  obtain ⟨M₂, hnorm⟩ := exists_norm_summandAt_cusp_le (D := D) hc hdet hq0 (half_pos hη)
  set z : ℂ := exp (-(2 * π * I * (ρ : ℂ))) with hz
  have hzprim : IsPrimitiveRoot z q := by
    rw [hz, exp_neg]
    exact (isPrimitiveRoot_exp_rat ρ).inv
  set J := sumAt D q z with hJ
  have hJne : J ≠ 0 := hne q hq0 z hzprim
  have hb : 0 < η / 2 / c := div_pos (half_pos hη) (Nat.cast_pos.2 hc)
  have hdecay : ∀ᶠ M : ℝ in atTop, M ^ (n + m) * Real.exp (-(η / 2 / c) * M) ≤ 1 := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + m : ℕ) : ℝ) _ hb
      ).eventually (ge_mem_nhds one_pos)] with M hM
    rwa [Real.rpow_natCast] at hM
  set Mk : ℕ → ℝ := fun k => ((c * (ρ + k) + e : ℚ) : ℝ) with hMk
  have hMtop : Tendsto Mk atTop atTop := by
    have h : Mk = fun k : ℕ => (c : ℝ) * (k : ℝ) + ((c : ℝ) * ρ + e) := by
      funext k; simp only [Mk]; push_cast; ring
    rw [h]
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (Nat.cast_pos.2 hc))
  set A : ℝ := ((∑ K' ∈ D.indices q, ‖summandAt D q K' z‖) * |C| + (q : ℝ) ^ n) / ‖J‖ + ‖φ m‖
  refine IsBigO.of_bound A ?_
  filter_upwards [hMtop.eventually (eventually_ge_atTop M₁),
    hMtop.eventually (eventually_ge_atTop M₂), hMtop.eventually (eventually_ge_atTop (1 : ℝ)),
    hMtop.eventually hdecay, hMtop.eventually (eventually_realArg_mem_Ico B)] with
    k hk₁ hk₂ hM hdec hrange
  set M := Mk k with hMdef
  have hM0 : 0 < M := one_pos.trans_le hM
  have hpos : 0 < (c : ℚ) * (ρ + k) + e := by
    rw [← Rat.cast_lt (K := ℝ)]; simpa [M, Mk] using hM0
  set x : ℝ := ((ρ + k : ℚ) : ℝ) with hx
  have hMx : M = c * x + e := by simp [M, Mk, x]
  have hden : (ρ + k : ℚ).den = q := Rat.add_natCast_den ρ k
  have hz' : exp (-(2 * π * I * (x : ℂ))) = z := by
    rw [hz, exp_eq_exp_iff_exists_int]
    exact ⟨-(k : ℤ), by simp [x]; ring⟩
  set N := (((a : ℚ) * (ρ + k) + b) / (c * (ρ + k) + e)).den with hNdef
  have hN : (N : ℝ) = q * M := by
    rw [hNdef, cast_den_cusp hdet hpos, hden, hMx]
  have hdvd : (c : ℤ) ∣ N - e * q := hden ▸ dvd_den_cusp_sub hdet hpos
  have hω : IsPrimitiveRoot (cuspRoot a c M) N := by
    rw [hMx]; exact isPrimitiveRoot_cuspRoot hc hdet hpos
  have hJγ : exp (-(2 * π * I * ((((a : ℚ) * (ρ + k) + b) / (c * (ρ + k) + e) : ℚ) : ℂ))) =
      cuspRoot a c M := by
    rw [hMx, cuspRoot_eq hc hdet (hMx ▸ hM0.ne')]
    simp [x]
  have hbox : ∀ y ∈ K, ∀ i, y i ∈ Set.Ico (0 : ℝ) 1 :=
    fun y hy i => Set.Ioo_subset_Ico_self (B.box y hy i)
  set Dn : ℂ := ((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((M / c : ℝ) * D.rate (complexPoint x₀ v))
    with hDn
  set S : ℂ := ∑ i ∈ range (m + 1), φ i / (M : ℂ) ^ i
  set L : (Fin n → ℤ) → ℂ := fun K' => ∑ σ ∈ boxResidues e M N K' K,
    exp (splitExponent D a c e M σ fun i => (boxCoord e M K' σ i : ℂ))
  set rest : ℂ := ∑ k' ∈ D.indices N with boxFract M k' ∉ K, summandAt D N k' (cuspRoot a c M)
  have hsum : sumAt D N (cuspRoot a c M) =
      ∑ K' ∈ D.indices q, summandAt D q K' z * L K' + rest := by
    rw [sumAt_cusp hD hc hdet hMx hM hN hdvd hω hbox hrange, hz']
  have hDn0 : Dn ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hM0 _).ne') (exp_ne_zero _)
  have hL : ∀ K' ∈ D.indices q, ‖L K' / Dn - S‖ ≤ |C| / M ^ (m + 1) := fun K' hK' =>
    (hC M hk₁ K' _ fun σ => mem_boxResidues hM0 hN hbox hK').trans
      (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
  have hrest : ‖rest / Dn‖ ≤ (q : ℝ) ^ n / M ^ m := by
    have hle : ∀ k' ∈ (D.indices N).filter fun k' => boxFract M k' ∉ K,
        ‖summandAt D N k' (cuspRoot a c M)‖ ≤ Real.exp (M / c * (r - η / 2)) := fun k' hk' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hk'
      refine (hnorm x M N k' hk₂ hMx hN hω (hz' ▸ hzprim) h1).trans (Real.exp_le_exp.2 ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hmargin (boxFract M k') (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
        fun h => h2 (interior_subset h)]
    have hcard : (((D.indices N).filter fun k' => boxFract M k' ∉ K).card : ℝ) ≤
        (q : ℝ) ^ n * M ^ n := by
      rw [← mul_pow, ← hN]
      exact_mod_cast ((card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp)))
    have hDn1 : Real.exp (M / c * r) ≤ ‖Dn‖ := by
      have h1 : (1 : ℝ) ≤ M ^ (3 / 2 : ℝ) := Real.one_le_rpow hM (by norm_num)
      have h2 : r ≤ (D.rate (complexPoint x₀ v)).re := by
        simpa [DilogData.rate] using B.le_value
      rw [hDn, norm_mul, norm_real, norm_exp, Real.norm_eq_abs, abs_of_pos (one_pos.trans_le h1),
        re_ofReal_mul]
      exact le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (by positivity)))
        (le_mul_of_one_le_left (Real.exp_pos _).le h1)
    rw [norm_div]
    calc ‖rest‖ / ‖Dn‖ ≤ (q : ℝ) ^ n * M ^ n * Real.exp (M / c * (r - η / 2)) /
          Real.exp (M / c * r) := by
            refine div_le_div₀ (by positivity) ((norm_sum_le_of_le _ hle).trans ?_)
              (Real.exp_pos _) hDn1
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = (q : ℝ) ^ n * (M ^ (n + m) * Real.exp (-(η / 2 / c) * M)) / M ^ m := by
            rw [mul_div_assoc, ← Real.exp_sub, pow_add]
            field_simp
            ring_nf
      _ ≤ (q : ℝ) ^ n / M ^ m :=
            div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hdec)
              (by positivity)
  simp only [hJγ, hsum]
  rw [show sumAt D ρ.den (exp (-(2 * π * I * (ρ : ℂ)))) = J from rfl,
    show J * exp (D.rate (complexPoint x₀ v) * (M : ℂ) / c) * ((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      J * Dn by rw [hDn]; push_cast; ring_nf]
  have key : (∑ K' ∈ D.indices q, summandAt D q K' z * L K' + rest) / (J * Dn) -
      ∑ i ∈ range m, φ i / (M : ℂ) ^ i =
        ((∑ K' ∈ D.indices q, summandAt D q K' z * (L K' / Dn - S)) + rest / Dn) / J +
          φ m / (M : ℂ) ^ m := by
    simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul]
    rw [show ∑ K' ∈ D.indices q, summandAt D q K' z = J from rfl]
    simp only [S, sum_range_succ]
    field_simp
    ring
  rw [key, norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos hM0 m)]
  refine (norm_add_le _ _).trans ?_
  rw [show A * (M ^ m)⁻¹ = ((∑ K' ∈ D.indices q, ‖summandAt D q K' z‖) * |C| / M ^ m +
    (q : ℝ) ^ n / M ^ m) / ‖J‖ + ‖φ m‖ / M ^ m by simp only [A]; ring]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [norm_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ hrest))
      (norm_nonneg _)
    refine (norm_sum_le_of_le _ fun K' hK' => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hL K' hK') (norm_nonneg _))).trans ?_
    rw [← sum_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hM0 m)
      (pow_le_pow_right₀ hM m.le_succ)
  · rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hM0]

end VolumeConjecture.ModularityAux

end
