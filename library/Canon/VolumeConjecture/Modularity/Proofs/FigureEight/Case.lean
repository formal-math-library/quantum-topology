/-
Modularity of the Kashaev invariant of the figure-eight knot.
-/
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.ChernSimons
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Sum
import Canon.VolumeConjecture.Modularity.Proofs.RootValues
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The figure-eight case of the modularity theorem

For the figure-eight knot the value at a rational number is a sum of non-negative terms, so its
expansion at every cusp needs no non-vanishing hypothesis; the Chern–Simons invariant is zero.

## Main results

* `VolumeConjecture.ModularityAux.FigureEight.exists_modularity`: the conclusion of the
  modularity theorem for the figure-eight knot.
-/

noncomputable section

open scoped Manifold ContDiff Real MatrixGroups
open Filter Asymptotics

namespace VolumeConjecture.ModularityAux.FigureEight

open Canon (qPochhammer)
open FigureEightExpansion (rate rate_eq)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The moved root is a primitive root of the order of the denominator. -/
theorem isPrimitiveRoot_movedRoot (x : ℚ) : IsPrimitiveRoot (movedRoot x) x.den := by
  have h := isPrimitiveRoot_exp_rat (-x)
  rwa [Rat.den_neg_eq_den, show (2 * (π : ℂ) * Complex.I * ((-x : ℚ) : ℂ)) =
    -(2 * π * Complex.I * (x : ℂ)) by push_cast; ring] at h

/-- The value of the knot at a non-zero rational number. -/
theorem eval₂_ofLink_eq_value (hK : K.IsotopicB Knot.figureEight.toSphere) {x : ℚ} (hx : x ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K x.den) = ((value x.den (movedRoot x) : ℝ) : ℂ) := by
  have hnum : (x.num : ℝ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.2 hx
  have h := eval₂_ofLink_figureEight hK hnum x.den_nz
  have e : 2 * (π : ℂ) * Complex.I * x / 4 =
      2 * π * Complex.I / ((((x.den : ℕ) : ℝ) / (x.num : ℝ) : ℝ) : ℂ) / 4 := by
    push_cast
    rw [Rat.cast_def]
    field_simp
  have hu : Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _) =
      Units.mk0 (Complex.exp (2 * π * Complex.I / ((((x.den : ℕ) : ℝ) / (x.num : ℝ) : ℝ) : ℂ) / 4))
        (Complex.exp_ne_zero _) := Units.ext (congrArg Complex.exp e)
  rw [hu, h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [figureEightProd, qPochhammer, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [figureEightFactor, Real.cos_eq_one_iff _ |>.2 ⟨x.num, by ring⟩, ← Complex.normSq_eq_norm_sq,
    movedRoot, ← Complex.exp_nat_mul,
    show ((i + 1 : ℕ) : ℂ) * -(2 * π * Complex.I * x) =
      ((-(2 * π * x.num * (i + 1 : ℕ) / x.den) : ℝ) : ℂ) * Complex.I by
        rw [Rat.cast_def]; push_cast; field_simp,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  linear_combination -Real.sin_sq_add_cos_sq (2 * π * x.num * (i + 1 : ℕ) / x.den)

/-- The volume of the complement is `2π` times the rate of growth. -/
theorem volume_toReal (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (Hyperbolic.volume ↥K.complement).toReal = 2 * π * rate := by
  rw [volume_toReal_eq hK, Hyperbolic.figureEightVolume_zero, rate_eq,
    Hyperbolic.lobachevsky_pi_div_six]
  field_simp
  ring

/-- The power of a positive real multiple of a non-zero number. -/
theorem ofReal_mul_cpow {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((M : ℂ) * z) ^ w = (M : ℂ) ^ w * z ^ w := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hM.ne') hz),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hM.ne'), Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hM hz, ← Complex.ofReal_log hM.le, add_mul, Complex.exp_add]

/-- The denominator of a moved rational number. -/
theorem den_moved {a b e : ℤ} {c : ℕ} (hdet : a * e - b * c = 1) (x : ℚ)
    (hpos : (0 : ℚ) < c * x + e) :
    ((((a : ℚ) * x + b) / (c * x + e)).den : ℝ) = ((c : ℝ) * x + e) * x.den := by
  set P : ℤ := a * x.num + b * x.den
  set Q : ℤ := c * x.num + e * x.den
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  have hq : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  have hQ : (Q : ℚ) = (c * x + e) * x.den := by
    simp only [Q]; push_cast; linear_combination -(c : ℚ) * hx
  have hP : (P : ℚ) = (a * x + b) * x.den := by
    simp only [P]; push_cast; linear_combination -(a : ℚ) * hx
  have hQ0 : 0 < Q := by
    have : (0 : ℚ) < (Q : ℚ) := hQ ▸ mul_pos hpos hq
    exact_mod_cast this
  have hcop : Nat.Coprime P.natAbs Q.natAbs := by
    refine Int.isCoprime_iff_nat_coprime.1 ?_
    obtain ⟨u, v, huv⟩ : IsCoprime x.num (x.den : ℤ) :=
      Int.isCoprime_iff_nat_coprime.2 (by simpa using x.reduced)
    exact ⟨u * e - v * c, v * a - u * b, by
      linear_combination huv + (u * x.num + v * x.den) * hdet⟩
  have h := Rat.den_div_eq_of_coprime hQ0 hcop
  rw [hP, hQ, mul_div_mul_right _ _ hq.ne'] at h
  have h' : ((((a : ℚ) * x + b) / (c * x + e)).den : ℚ) = (Q : ℚ) := by exact_mod_cast h
  rw [hQ] at h'
  exact_mod_cast h'

/-- **The expansion at a cusp in the form of the values.** -/
theorem exists_value_expansion {c : ℕ} (hc : 0 < c) (e₀ : ℤ) :
    ∃ φ : ℕ → ℝ, 0 < φ 0 ∧ ∀ (a b e : ℤ), a * e - b * c = 1 → e ≡ e₀ [ZMOD c] → ∀ D m : ℕ,
      ∃ C X : ℝ, ∀ x : ℚ, X ≤ x → x.den ≤ D →
        0 < (c : ℝ) * x + e ∧ x ≠ 0 ∧ ((a : ℚ) * x + b) / (c * x + e) ≠ 0 ∧
        |value (((a : ℚ) * x + b) / (c * x + e)).den
              (movedRoot (((a : ℚ) * x + b) / (c * x + e))) /
            (value x.den (movedRoot x) * growth c ((c : ℝ) * x + e)) -
          ∑ i ∈ Finset.range m, φ i * ((c : ℝ) * x + e)⁻¹ ^ i| ≤
            C * ((c : ℝ) * x + e)⁻¹ ^ m := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_value_cusp_expansion hc e₀
  refine ⟨φ, hφ0, fun a b e hdet he D m => ?_⟩
  obtain ⟨C, M₀, h⟩ := hφ e he D m
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  refine ⟨C, max ((|M₀| + |(e : ℝ)| + 1) / c) (|(b : ℝ)| + 1), fun x hx hD => ?_⟩
  have hx1 := (le_max_left _ _).trans hx
  have hx2 := (le_max_right _ _).trans hx
  rw [div_le_iff₀ hcR] at hx1
  set M : ℝ := (c : ℝ) * x + e with hM
  have hM0 : 0 < M := by linarith [abs_nonneg M₀, neg_abs_le (e : ℝ), mul_comm (c : ℝ) (x : ℝ)]
  have hMM : M₀ ≤ M := by linarith [le_abs_self M₀, neg_abs_le (e : ℝ), mul_comm (c : ℝ) (x : ℝ)]
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx2
  have hpos : (0 : ℚ) < c * x + e := by
    have : (0 : ℝ) < (((c : ℚ) * x + e : ℚ) : ℝ) := by push_cast; exact hM0
    exact_mod_cast this
  have hne : ((a : ℚ) * x + b) ≠ 0 := by
    intro h0
    have h0' : (a : ℝ) * x + b = 0 := by exact_mod_cast h0
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : (b : ℝ) = 0 := by simpa using h0'
      have : b = 0 := by exact_mod_cast hb
      simp [this] at hdet
    · have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
      have h2 : |(a : ℝ)| * x = |(b : ℝ)| := by
        rw [← abs_of_pos hxpos, ← abs_mul, eq_neg_of_add_eq_zero_left h0', abs_neg]
      nlinarith [mul_le_mul_of_nonneg_right h1 hxpos.le]
  refine ⟨hM0, fun h0 => by simp [h0] at hxpos, div_ne_zero hne hpos.ne', ?_⟩
  set y : ℚ := ((a : ℚ) * x + b) / (c * x + e) with hy
  have hroot : cuspRoot a c M = movedRoot y := by
    rw [hM, cuspRoot_eq hc hdet hM0.ne', movedRoot, hy]
    push_cast
    rfl
  have hp := isPrimitiveRoot_movedRoot y
  have := h M hMM a b x y.den hdet hM hD (den_moved hdet x hpos) fun j hj hjN => by
    rw [hroot]; exact hp.pow_ne_one_of_pos_of_lt (by omega) hjN
  rwa [hroot] at this

/-- **Modularity for the figure-eight knot**: the conclusion of the theorem of Bettin and
Drappeau. -/
theorem exists_modularity (hK : K.IsotopicB Knot.figureEight.toSphere)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement) (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    ∃ (V : ℂ) (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧
      V = Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) ∧
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α 0 ≠ 0) ∧
      ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                Complex.exp (V / ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x) := by
  set Vol := (Hyperbolic.volume ↥K.complement).toReal with hVol
  choose ψ hψ0 hψ using fun α : ℚ =>
    exists_value_expansion α.pos (Int.gcdA α.num α.den)
  set w : ℂ := (1 / Complex.I) ^ (3 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (one_div_ne_zero Complex.I_ne_zero)
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine ⟨Complex.I * Vol, 0, fun α i => (ψ α i : ℂ) / (w * (2 * π * Complex.I) ^ i),
    isChernSimonsInvariant_zero hK oU, by simp, by simp, fun α => by simp [hw0, (hψ0 α).ne'],
    fun γ hγ D m _ => ?_⟩
  have hdetγ := γ.det_coe
  rw [Matrix.det_fin_two] at hdetγ
  generalize hcz : γ 1 0 = cz at hγ hdetγ ⊢
  generalize γ 0 0 = a at hdetγ ⊢
  generalize γ 0 1 = b at hdetγ ⊢
  generalize γ 1 1 = e at hdetγ ⊢
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, cz = c := ⟨cz.toNat, (Int.toNat_of_nonneg hγ.le).symm⟩
  have hc : 0 < c := by exact_mod_cast hγ
  set α : ℚ := (a : ℚ) / (((c : ℤ) : ℚ)) with hα
  have hcop : Nat.Coprime a.natAbs (c : ℤ).natAbs :=
    Int.isCoprime_iff_nat_coprime.1 ⟨e, -b, by linear_combination hdetγ⟩
  have hnum : α.num = a := Rat.num_div_eq_of_coprime hγ hcop
  have hden : α.den = c := Int.natCast_inj.1 (Rat.den_div_eq_of_coprime hγ hcop)
  have hmod : e ≡ Int.gcdA α.num α.den [ZMOD α.den] := by
    have hg := Int.gcd_eq_gcd_ab α.num α.den
    rw [show Int.gcd α.num α.den = 1 from by rw [Int.gcd_def, Int.natAbs_natCast]; exact α.reduced]
      at hg
    rw [hnum, hden] at hg ⊢
    refine Int.modEq_iff_dvd.2 ⟨-(b * Int.gcdA a c + e * Int.gcdB a c), ?_⟩
    push_cast at hg
    linear_combination -e * hg - Int.gcdA a c * hdetγ
  obtain ⟨C, X, hX⟩ := hψ α a b e (by rw [hden]; linear_combination hdetγ) hmod D m
  rw [hden] at hX
  -- the quotient of the two values and its error
  set F : ℚ → ℂ := fun x =>
    J x * (2 * π / (2 * π * Complex.I / (((c : ℤ) : ℂ) * x + e))) ^ (3 / 2 : ℂ) *
      Complex.exp (Complex.I * Vol / (((c : ℤ) : ℂ) * (2 * π * Complex.I / (((c : ℤ) : ℂ) * x + e))))
    with hF
  set S : ℚ → ℂ := fun x => ∑ k ∈ Finset.range m, (ψ α k : ℂ) / (w * (2 * π * Complex.I) ^ k) *
    (2 * π * Complex.I / (((c : ℤ) : ℂ) * x + e)) ^ k with hS
  refine ⟨fun x => J (((a : ℚ) * x + b) / (((c : ℤ) : ℚ) * x + e)) / F x - S x, ?_, ?_⟩
  all_goals
    have key : ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}, F x ≠ 0 ∧
        ‖J (((a : ℚ) * x + b) / (((c : ℤ) : ℚ) * x + e)) / F x - S x‖ ≤
          |C| / ‖w‖ / (2 * π) ^ m * ‖(2 * π * Complex.I / (((c : ℤ) : ℂ) * x + e)) ^ m‖ := by
      filter_upwards [mem_inf_of_left (eventually_ge_atTop (⌈X⌉ : ℚ)),
        mem_inf_of_right (mem_principal_self _)] with x hx hxD
      have hXx : X ≤ (x : ℝ) :=
        (Int.le_ceil X).trans (by exact_mod_cast hx)
      obtain ⟨hM0, hx0, hy0, hb⟩ := hX x hXx hxD
      set M : ℝ := (c : ℝ) * x + e with hM
      have hMC : ((c : ℤ) : ℂ) * x + e = (M : ℂ) := by rw [hM]; push_cast; ring
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM0.ne'
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
      set V₀ := value x.den (movedRoot x) with hV₀
      have hV0 : 0 < V₀ := one_pos.trans_le (one_le_value x.pos _)
      have hpow : (2 * π / (2 * π * Complex.I / (M : ℂ))) ^ (3 / 2 : ℂ) =
          ((M * √M : ℝ) : ℂ) * w := by
        rw [show 2 * (π : ℂ) / (2 * π * Complex.I / M) = ((M : ℝ) : ℂ) * (1 / Complex.I) by
          field_simp, ofReal_mul_cpow hM0 (one_div_ne_zero Complex.I_ne_zero), hw,
          show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hM0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hM0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hexp : Complex.exp (Complex.I * Vol / (((c : ℤ) : ℂ) * (2 * π * Complex.I / M))) =
          ((Real.exp (M / c * rate) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        rw [hVol, volume_toReal hK]
        push_cast
        field_simp
      have hFx : F x = ((V₀ * growth c M : ℝ) : ℂ) * w := by
        simp only [hF]
        rw [hMC, hpow, hexp, hJ x, eval₂_ofLink_eq_value hK hx0, ← hV₀, growth]
        push_cast
        ring
      have hg : 0 < growth c M := by rw [growth]; positivity
      refine ⟨by rw [hFx]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hV0 hg).ne') hw0, ?_⟩
      set R := value (((a : ℚ) * x + b) / ((c : ℚ) * x + e)).den
        (movedRoot (((a : ℚ) * x + b) / ((c : ℚ) * x + e))) / (V₀ * growth c M) with hR
      have hSx : S x = ((∑ k ∈ Finset.range m, ψ α k * M⁻¹ ^ k : ℝ) : ℂ) / w := by
        simp only [hS]
        rw [Complex.ofReal_sum, Finset.sum_div, hMC]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [div_pow, inv_pow]
        field_simp
      have hnum' : J (((a : ℚ) * x + b) / (((c : ℤ) : ℚ) * x + e)) / F x = (R : ℂ) / w := by
        rw [Int.cast_natCast, hJ, eval₂_ofLink_eq_value hK hy0, hFx, hR]
        push_cast
        field_simp
      rw [hnum', hSx, ← sub_div, ← Complex.ofReal_sub, norm_div, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, norm_div, hMC, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hM0,
        show ‖(2 * π * Complex.I : ℂ)‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
      calc |R - ∑ k ∈ Finset.range m, ψ α k * M⁻¹ ^ k| / ‖w‖ ≤ |C| * M⁻¹ ^ m / ‖w‖ :=
            div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
              (by positivity))) (norm_nonneg _)
        _ = _ := by rw [div_pow, inv_pow]; field_simp
  · exact IsBigO.of_bound _ (key.mono fun x hx => hx.2)
  · filter_upwards [key] with x hx
    show _ = F x * (S x + (_ - S x))
    rw [add_sub_cancel, mul_div_cancel₀ _ hx.1]

end VolumeConjecture.ModularityAux.FigureEight

end
