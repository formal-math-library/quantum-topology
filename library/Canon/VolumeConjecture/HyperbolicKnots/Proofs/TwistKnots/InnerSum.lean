import Canon.Lemmas.TwistKnots.KernelSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.WeightBound

/-!
# The inner sum of the twist knots

For a fixed outer colour the sum of the weights over the inner colours is `N` times the integral of
the interpolated weights, up to terms of the smaller rate `tailRate`.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.colour N c`: the centred outer colour `c`.
* `KashaevVolumeConjecture.TwistKnots.innerFun`: a combination of the weight and its derivative.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_norm_innerSum_sub_le`
-/

noncomputable section

open Complex Set Filter Topology MeasureTheory
open WRT.FigureEightAsymptotics (factor factorExponent)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ} {u τ D E : ℂ}

/-- A combination of the weight and its derivative in the outer colour. -/
def innerFun (N : ℕ) (u D E τ : ℂ) : ℂ := D * innerTerm N u τ + E * innerDeriv N u τ

/-- The bound of the weights for the combinations. -/
theorem exists_norm_innerFun_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ u t y : ℝ, |u| ≤ 1 / 4 →
    |t| ≤ 23 / 200 → |y| ≤ 1 → (57 / 500 ≤ |t| ∨ |y| = 1) → ∀ D E : ℂ,
      ‖innerFun N u D E (t + y * I)‖ * Real.exp (-(2 * π * N * |y|)) ≤
        C * N * (‖D‖ + ‖E‖) * Real.exp (N * tailRate) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := exists_norm_innerTerm_le
  obtain ⟨K, hK0, hK⟩ := exists_norm_deriv_factorExponent_le (isCompact_angleBox (2 * π * 1))
    (angleBox_subset _)
  refine ⟨C * (1 + 3 * π * K), by positivity, ?_⟩
  filter_upwards [hC, hK, eventually_ge_atTop 2] with N hN hKN hN2 u t y hu ht hy hfar D E
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨m0, -, m2, m3⟩ := angles_mem (M := 1) (u := u) (τ := t + y * I) hN2
    (by rw [ofReal_re]; linarith) (by simp) (by simpa using ht) (by simpa using hy)
  have h1 : ‖D + E * (π * (deriv (factorExponent (2 * N)) (π / 2 + π * u) -
      deriv (factorExponent (2 * N)) (innerAngle N u + π * (t + y * I)) -
        deriv (factorExponent (2 * N)) (innerAngle N u - π * (t + y * I))))‖ ≤
      ‖D‖ + ‖E‖ * (π * (3 * (K * N))) := by
    refine norm_add_le_of_le le_rfl ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg E)))
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le_of_le (norm_sub_le_of_le (hKN _ m0) (hKN _ m2))
      (hKN _ m3)).trans_eq ?_) hπ.le
    ring
  have h2 : ‖D‖ + ‖E‖ * (π * (3 * (K * N))) ≤ (1 + 3 * π * K) * N * (‖D‖ + ‖E‖) := by
    have h3 : ‖D‖ ≤ N * ‖D‖ := le_mul_of_one_le_left (norm_nonneg D) hN'
    have h4 : 0 ≤ 3 * π * K * N * ‖D‖ := by positivity
    have h5 : 0 ≤ N * ‖E‖ := by positivity
    linarith
  rw [innerFun, innerDeriv, show ∀ a b : ℂ, D * a + E * (a * b) = a * (D + E * b) from
    fun a b => by ring, norm_mul, mul_right_comm]
  refine (mul_le_mul (hN u t y hu ht hy hfar) (h1.trans h2) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- The domain of the difference of the inner colours. -/
def innerDomain (N : ℕ) (u : ℂ) : Set ℂ :=
  {τ | innerAngle N u + π * τ ∈ angleStrip ∧ innerAngle N u - π * τ ∈ angleStrip}

/-- The domain of the difference of the inner colours is open. -/
theorem isOpen_innerDomain (N : ℕ) (u : ℂ) : IsOpen (innerDomain N u) :=
  (isOpen_angleStrip.preimage (by fun_prop)).inter (isOpen_angleStrip.preimage (by fun_prop))

/-- The combinations are holomorphic in the difference of the inner colours. -/
theorem differentiableOn_innerFun (hN : 2 ≤ N) (u D E : ℂ) :
    DifferentiableOn ℂ (innerFun N u D E) (innerDomain N u) := by
  have hf := WRT.FigureEightAsymptotics.differentiableOn_factor (r := 2 * N) (by omega)
  have hd := (WRT.FigureEightAsymptotics.differentiableOn_factorExponent (r := 2 * N)
    (by omega)).deriv isOpen_angleStrip
  have hp : DifferentiableOn ℂ (fun τ : ℂ => innerAngle N u + π * τ) (innerDomain N u) := by
    fun_prop
  have hm : DifferentiableOn ℂ (fun τ : ℂ => innerAngle N u - π * τ) (innerDomain N u) := by
    fun_prop
  have ht : DifferentiableOn ℂ (innerTerm N u) (innerDomain N u) :=
    (((hf.comp hp fun τ hτ => hτ.1).mul (hf.comp hm fun τ hτ => hτ.2)).pow 2).const_mul _
  exact (ht.const_mul D).add ((ht.mul ((((hd.comp hp fun τ hτ => hτ.1).const_sub _).sub
    (hd.comp hm fun τ hτ => hτ.2)).const_mul (π : ℂ))).const_mul E)

/-- The centred outer colour. -/
def colour (N c : ℕ) : ℝ := (2 * c + 1) / (2 * N) - 1 / 2

/-- The first inner colour of the sum about the saddle. -/
def innerStart (N c : ℕ) : ℕ := (77 * N - 100 * c + 199) / 200

/-- The half width of the sum about the saddle. -/
theorem innerStart_bounds (hN : 1000 ≤ N) {c : ℕ} (hc : 4 * c ≤ 3 * N) :
    2 * innerStart N c + c ≤ N ∧
      57 / 500 ≤ ((N : ℝ) - c) / (2 * N) - innerStart N c / N ∧
        ((N : ℝ) - c) / (2 * N) - innerStart N c / N ≤ 23 / 200 := by
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 77 * N ≤ 200 * innerStart N c + 100 * c := by rw [innerStart]; omega
  have h2 : 200 * innerStart N c + 100 * c ≤ 77 * N + 199 := by rw [innerStart]; omega
  have h1' : 77 * (N : ℝ) ≤ 200 * innerStart N c + 100 * c := by exact_mod_cast h1
  have h2' : 200 * (innerStart N c : ℝ) + 100 * c ≤ 77 * N + 199 := by exact_mod_cast h2
  have e : ((N : ℝ) - c) / (2 * N) - innerStart N c / N =
      (N - c - 2 * innerStart N c) / (2 * N) := by
    field_simp
  refine ⟨by omega, ?_, ?_⟩
  · rw [e, le_div_iff₀ (by linarith)]
    linarith
  · rw [e, div_le_iff₀ (by linarith)]
    linarith

/-- The colours near the centre. -/
theorem abs_colour_le (hN : 0 < N) {c : ℕ} (h₀ : N ≤ 4 * c) (h₁ : 4 * (c + 1) ≤ 3 * N) :
    |colour N c| ≤ 1 / 4 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h0 : (N : ℝ) ≤ 4 * c := by exact_mod_cast h₀
  have h1 : 4 * ((c : ℝ) + 1) ≤ 3 * N := by exact_mod_cast h₁
  have e : colour N c = (2 * c + 1 - N) / (2 * N) := by rw [colour]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- Shortening a symmetric interval of integration. -/
theorem norm_integral_sub_symm_le {g : ℝ → ℂ} {θ₀ θ S : ℝ} (hθ : 0 ≤ θ) (hθ₀ : θ ≤ θ₀)
    (hg : ContinuousOn g (Icc (-θ₀) θ₀)) (hS : ∀ τ, θ ≤ |τ| → |τ| ≤ θ₀ → ‖g τ‖ ≤ S) :
    ‖(∫ τ in -θ₀..θ₀, g τ) - ∫ τ in -θ..θ, g τ‖ ≤ 2 * S * (θ₀ - θ) := by
  have hint : ∀ a ∈ Icc (-θ₀) θ₀, ∀ b ∈ Icc (-θ₀) θ₀, IntervalIntegrable g volume a b :=
    fun a ha b hb => (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have i1 : -θ₀ ∈ Icc (-θ₀) θ₀ := ⟨le_rfl, by linarith⟩
  have i2 : -θ ∈ Icc (-θ₀) θ₀ := ⟨by linarith, by linarith⟩
  have i3 : θ ∈ Icc (-θ₀) θ₀ := ⟨by linarith, hθ₀⟩
  have i4 : θ₀ ∈ Icc (-θ₀) θ₀ := ⟨by linarith, le_rfl⟩
  have hl : ‖∫ τ in -θ₀..-θ, g τ‖ ≤ S * |-θ - -θ₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
      rw [uIoc_of_le (by linarith)] at hτ
      have := abs_of_nonpos (show τ ≤ 0 by linarith [hτ.2])
      exact hS τ (by linarith [hτ.2]) (by linarith [hτ.1])
  have hr : ‖∫ τ in θ..θ₀, g τ‖ ≤ S * |θ₀ - θ| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
      rw [uIoc_of_le hθ₀] at hτ
      have := abs_of_nonneg (show 0 ≤ τ by linarith [hτ.1])
      exact hS τ (by linarith [hτ.1]) (by linarith [hτ.2])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ i1 _ i3) (hint _ i3 _ i4),
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ i1 _ i2) (hint _ i2 _ i3),
    add_right_comm, add_sub_cancel_right]
  refine (norm_add_le_of_le hl hr).trans_eq ?_
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- The inner sum against the integral over its own range. -/
theorem norm_innerSum_sub_le (hN : 2 ≤ N) {c n : ℕ} {u θ S : ℝ} (hu : |u| ≤ 1 / 4)
    (hn : 2 * n + c ≤ N) (hθ : θ = ((N : ℝ) - c) / (2 * N) - n / N) (hθ' : θ ≤ 23 / 200)
    (hS : ∀ t y : ℝ, |t| ≤ θ → |y| ≤ 1 → (|t| = θ ∨ |y| = 1) →
      ‖innerFun N u D E (t + y * I)‖ * Real.exp (-(2 * π * N * |y|)) ≤ S) :
    ‖∑ i ∈ Finset.Ico n (N - c - n), innerFun N u D E ((2 * i + 1 - (N - c)) / (2 * N)) -
      N * ∫ τ : ℝ in -θ..θ, innerFun N u D E τ‖ ≤ N * (4 * S * (1 + 2 * θ)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hn' : 2 * (n : ℝ) + c ≤ N := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := by
    rw [hθ, show ((N : ℝ) - c) / (2 * N) - n / N = (N - c - 2 * n) / (2 * N) by field_simp]
    exact div_nonneg (by linarith) (by linarith)
  set s : ℝ := (N - c) / (2 * N) with hs
  have hm : ((N - c - n : ℕ) : ℝ) / N = s + θ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hθ, hs]
    field_simp
    ring
  have hn2 : (n : ℝ) / N = s - θ := by rw [hθ]; ring
  have hsum := norm_sum_sub_integral_le (N := N) (f := fun z => innerFun N u D E (z - s))
    (U := (fun z : ℂ => z - s) ⁻¹' innerDomain N u) (n := n) (m := N - c - n) (S := S)
    ((isOpen_innerDomain N u).preimage (by fun_prop))
    ((differentiableOn_innerFun hN u D E).comp (by fun_prop) fun z hz => hz) (by omega) (by omega)
    (fun z h1 h2 _ => by
      rw [hn2] at h1
      rw [hm] at h2
      obtain ⟨-, -, m2, m3⟩ := angles_mem (M := |(z - s).im|) (u := u) (τ := z - s) hN
        (by rw [ofReal_re]; linarith) (by simp)
        (by rw [sub_re, ofReal_re, abs_le]; constructor <;> linarith) le_rfl
      exact ⟨angleBox_subset _ m2, angleBox_subset _ m3⟩)
    (fun x y h1 h2 hy hxy => by
      rw [hn2] at h1 hxy
      rw [hm] at h2 hxy
      have := hS (x - s) y (abs_le.2 ⟨by linarith, by linarith⟩) hy (by
        rcases hxy with rfl | rfl | h
        · exact Or.inl (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hθ0])
        · exact Or.inl (by rw [add_sub_cancel_left, abs_of_nonneg hθ0])
        · exact Or.inr h)
      rwa [show ((x - s : ℝ) : ℂ) + y * I = x + y * I - s by push_cast; ring] at this)
  have hshift : ∫ x : ℝ in s - θ..s + θ, innerFun N u D E ((x : ℂ) - s) =
      ∫ τ : ℝ in -θ..θ, innerFun N u D E τ := by
    have := intervalIntegral.integral_comp_sub_right (a := s - θ) (b := s + θ)
      (fun x : ℝ => innerFun N u D E x) s
    rw [sub_sub_cancel_left, add_sub_cancel_left] at this
    rw [← this]
    simp
  have hpts : ∀ i : ℕ, ((2 * i + 1) / (2 * N) : ℂ) - s = (2 * i + 1 - (N - c)) / (2 * N) :=
    fun i => by
      rw [hs]
      push_cast
      ring
  simp only [hm, hn2, hshift, hpts] at hsum
  refine hsum.trans_eq ?_
  ring

/-- **The inner sum is an integral**, up to terms of rate `tailRate`. -/
theorem exists_norm_innerSum_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ c : ℕ, N ≤ 4 * c →
    4 * (c + 1) ≤ 3 * N → ∀ D E : ℂ,
      ‖∑ i ∈ Finset.Ico (innerStart N c) (N - c - innerStart N c),
          innerFun N (colour N c) D E ((2 * i + 1 - (N - c)) / (2 * N)) -
        N * ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200, innerFun N (colour N c) D E τ‖ ≤
        C * (N : ℝ) ^ 2 * (‖D‖ + ‖E‖) * Real.exp (N * tailRate) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_innerFun_le
  refine ⟨6 * C, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1000] with N hCN hN c h₀ h₁ D E
  have hN2 : 2 ≤ N := by omega
  obtain ⟨b1, b2, b3⟩ := innerStart_bounds hN (c := c) (by omega)
  have hu := abs_colour_le (by omega) h₀ h₁
  have hCu := hCN (colour N c)
  set S : ℝ := C * N * (‖D‖ + ‖E‖) * Real.exp (N * tailRate) with hS
  have hS0 : 0 ≤ S := by positivity
  generalize hθ : ((N : ℝ) - c) / (2 * N) - innerStart N c / N = θ at b2 b3
  have h1 := norm_innerSum_sub_le (D := D) (E := E) (S := S) hN2 hu b1 hθ.symm b3
    fun t y ht hy hty => hCu t y hu (ht.trans b3) hy (hty.imp (fun h => b2.trans_eq h.symm) id) D E
  have h2 := norm_integral_sub_symm_le (g := fun τ : ℝ => innerFun N (colour N c) D E τ) (S := S)
    (by linarith) b3 ((differentiableOn_innerFun hN2 (colour N c) D E).continuousOn.comp
      continuous_ofReal.continuousOn fun τ hτ => by
        obtain ⟨-, -, m2, m3⟩ := angles_mem (M := 0) (u := (colour N c : ℂ)) (τ := (τ : ℂ)) hN2
          (by rw [ofReal_re]; linarith) (by simp) (by rw [ofReal_re]; exact abs_le.2 hτ) (by simp)
        exact ⟨angleBox_subset _ m2, angleBox_subset _ m3⟩)
    fun τ h3 h4 => by simpa using hCu τ 0 hu h4 (by simp) (Or.inl (b2.trans h3)) D E
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (N : ℂ))
  rw [← norm_mul] at h3
  refine (le_of_eq (congrArg _ ?_)).trans ((norm_sub_le_of_le h1 h3).trans ?_)
  · ring
  · rw [norm_natCast, ← mul_add]
    have h6 : 4 * S * (1 + 2 * θ) + 2 * S * (23 / 200 - θ) ≤ 6 * S := by nlinarith
    refine (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg N)).trans_eq ?_
    rw [hS]
    ring

end KashaevVolumeConjecture.TwistKnots
