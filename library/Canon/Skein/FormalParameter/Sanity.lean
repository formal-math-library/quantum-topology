/-
Tests for the formal Kauffman parameter `-exp(iħ/4)`.
-/
import Canon.Skein.FormalParameter
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.RingTheory.PowerSeries.ConstantCoeffTensor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace Skein

namespace formalParameter

open PowerSeries TensorProduct
open scoped Manifold ContDiff

/-- The coefficient of `ħ^n` in `-exp(iħ/4)` is `-(i/4)^n / n!`. -/
theorem coeff_val (n : ℕ) :
    coeff n (formalParameter : PowerSeries ℂ) = -((Complex.I / 4) ^ n / (n.factorial : ℂ)) := by
  simp [formalParameter, coeff_rescale, div_eq_mul_inv]

/-- At `ħ = 0` the parameter is the classical value `A = -1`. -/
theorem constantCoeff_val : constantCoeff (formalParameter : PowerSeries ℂ) = -1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_val]
  simp

/-- The linear term is `-(i/4) ħ`. -/
theorem coeff_one_val : coeff 1 (formalParameter : PowerSeries ℂ) = -(Complex.I / 4) := by
  simp [coeff_val]

/-- The quadratic term is `ħ² / 32`. -/
theorem coeff_two_val : coeff 2 (formalParameter : PowerSeries ℂ) = 1 / 32 := by
  rw [coeff_val]
  norm_num [Nat.factorial, div_pow]

/-- The inverse of the parameter is `-exp(-iħ/4)`. -/
theorem inv_val :
    ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
      = -rescale (-(Complex.I / 4)) (exp ℂ) := rfl

/-- The square of the parameter is `exp(iħ/2)`: the sign disappears. -/
theorem sq_val :
    (formalParameter : PowerSeries ℂ) ^ 2 = rescale (Complex.I / 2) (exp ℂ) := by
  have h : (formalParameter : PowerSeries ℂ) = -rescale (Complex.I / 4) (exp ℂ) := rfl
  rw [h, neg_sq, sq, exp_mul_exp_eq_exp_add]
  congr 2
  ring

/-- The fourth power of the parameter is `exp(iħ)`. -/
theorem pow_four_val :
    (formalParameter : PowerSeries ℂ) ^ 4 = rescale Complex.I (exp ℂ) := by
  have h : (formalParameter : PowerSeries ℂ) ^ 4 = ((formalParameter : PowerSeries ℂ) ^ 2) ^ 2 := by
    ring
  rw [h, sq_val, sq, exp_mul_exp_eq_exp_add]
  congr 2
  ring

/-- The value `-A² - A⁻²` of a trivial loop is `-(exp(iħ/2) + exp(-iħ/2))`, the formal series
`-2 cos(ħ/2)`. -/
theorem loop_value :
    -(formalParameter : PowerSeries ℂ) ^ 2
        - ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2
      = -(rescale (Complex.I / 2) (exp ℂ) + rescale (-(Complex.I / 2)) (exp ℂ)) := by
  rw [sq_val, inv_val, neg_sq, sq (rescale _ _), exp_mul_exp_eq_exp_add]
  have : -(Complex.I / 4) + -(Complex.I / 4) = -(Complex.I / 2) := by ring
  rw [this]
  ring

/-- The loop value `-A² - A⁻²` starts as `-2 + ħ²/4`: it deforms the classical value `-2`. -/
theorem loop_value_coeffs :
    constantCoeff (-(formalParameter : PowerSeries ℂ) ^ 2
        - ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) = -2 ∧
    coeff 1 (-(formalParameter : PowerSeries ℂ) ^ 2
        - ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) = 0 ∧
    coeff 2 (-(formalParameter : PowerSeries ℂ) ^ 2
        - ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) = 1 / 4 := by
  rw [loop_value, ← coeff_zero_eq_constantCoeff_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_neg, map_add, coeff_rescale, coeff_exp]
    norm_num
  · simp only [map_neg, map_add, coeff_rescale, coeff_exp]
    norm_num
  · simp only [map_neg, map_add, coeff_rescale, coeff_exp]
    norm_num [Nat.factorial, div_pow]

/-- Conjugating the coefficients of the parameter gives its inverse, as for a complex number of
modulus one. -/
theorem map_conj_val :
    PowerSeries.map (starRingEnd ℂ) (formalParameter : PowerSeries ℂ)
      = ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  rw [inv_val]
  ext n
  rw [coeff_map, coeff_val, map_neg, map_neg, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv, map_ofNat]

/-- Powers of the parameter: `A^n = (-1)^n exp(n iħ/4)`. -/
theorem pow_val (n : ℕ) :
    (formalParameter : PowerSeries ℂ) ^ n
      = (-1) ^ n * rescale ((n : ℂ) * (Complex.I / 4)) (exp ℂ) := by
  have h : (formalParameter : PowerSeries ℂ) = -1 * rescale (Complex.I / 4) (exp ℂ) := by
    simp [formalParameter]
  rw [h, mul_pow, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]

/-- Integer powers of the parameter: `A^n = (-1)^n exp(n iħ/4)` for every integer `n`. -/
theorem zpow_val (n : ℤ) :
    ((formalParameter ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
      = C ((-1 : ℂ) ^ n) * rescale ((n : ℂ) * (Complex.I / 4)) (exp ℂ) := by
  have hnat : ∀ m : ℕ, (formalParameter : PowerSeries ℂ) ^ m
      = C ((-1 : ℂ) ^ m) * rescale ((m : ℂ) * (Complex.I / 4)) (exp ℂ) := by
    intro m
    rw [pow_val]
    simp
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hnat]
    simp
  | negSucc m =>
    rw [zpow_negSucc]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Units.val_pow_eq_pow_val, hnat]
    have h1 : ((-1 : ℂ) ^ Int.negSucc m) = (-1 : ℂ) ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]
      norm_num
    rw [h1, mul_mul_mul_comm, ← map_mul, exp_mul_exp_eq_exp_add]
    have h2 : ((m + 1 : ℕ) : ℂ) * (Complex.I / 4) +
        ((Int.negSucc m : ℤ) : ℂ) * (Complex.I / 4) = 0 := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [h2, ← mul_pow]
    simp

/-- The parameter is generic: no positive power of it equals one, so it is not a root of unity. -/
theorem pow_ne_one (n : ℕ) (hn : 0 < n) : formalParameter ^ n ≠ 1 := by
  intro h
  have h1 : (formalParameter : PowerSeries ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have h2 := congrArg (coeff 1) h1
  have h3 : ((-1 : PowerSeries ℂ)) ^ n = C ((-1 : ℂ) ^ n) := by simp
  rw [pow_val, h3, coeff_C_mul, coeff_rescale, coeff_exp, coeff_one] at h2
  have h4 : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [h4, h5, Complex.I_ne_zero] at h2

/-- The parameter is a genuine deformation: it is not the constant series `-1`. -/
theorem val_ne_neg_one : (formalParameter : PowerSeries ℂ) ≠ -1 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [coeff_one_val] at h1
  simp [coeff_one, Complex.I_ne_zero] at h1

/-- The integer powers of the parameter are linearly independent over `ℂ`: a finite linear
combination `∑ cₙ Aⁿ` of powers of `A = -exp(iħ/4)` vanishes in `ℂ[[ħ]]` only if every `cₙ`
vanishes.  Hence the parameter satisfies no polynomial relation. -/
theorem linearIndependent_zpow :
    LinearIndependent ℂ
      (fun n : ℤ => ((formalParameter ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by
  have hchar : LinearIndependent ℂ (fun n : ℤ =>
      ((powersHom ℂ ((n : ℂ) * (Complex.I / 4)) : Multiplicative ℕ →* ℂ) :
        Multiplicative ℕ → ℂ)) := by
    refine (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ ?_
    intro a b hab
    have h1 : (a : ℂ) * (Complex.I / 4) = (b : ℂ) * (Complex.I / 4) :=
      (powersHom ℂ).injective hab
    have h2 : (Complex.I / 4 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    exact_mod_cast mul_right_cancel₀ h2 h1
  rw [linearIndependent_iff']
  intro s c hc n hn
  have key := linearIndependent_iff'.1 hchar s (fun n => c n * (-1 : ℂ) ^ n) ?_ n hn
  · have h1 : ((-1 : ℂ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.1 key).resolve_right h1
  · funext k
    have h := congrArg (coeff (Multiplicative.toAdd k)) hc
    simp only [zpow_val, map_sum, coeff_smul, coeff_C_mul, coeff_rescale, coeff_exp, map_zero,
      smul_eq_mul] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, powersHom_apply, Pi.zero_apply]
    have hk : ((Multiplicative.toAdd k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ∑ x ∈ s, c x * (-1 : ℂ) ^ x * ((x : ℂ) * (Complex.I / 4)) ^ Multiplicative.toAdd k
        = ((Multiplicative.toAdd k).factorial : ℂ) *
          ∑ x ∈ s, c x * ((-1 : ℂ) ^ x * (((x : ℂ) * (Complex.I / 4)) ^ Multiplicative.toAdd k *
            (algebraMap ℚ ℂ) (1 / ((Multiplicative.toAdd k).factorial : ℚ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [one_div, map_inv₀, map_natCast]
      field_simp
    rw [h3, h, mul_zero]

/-- **The parameter is transcendental.**  The ring homomorphism `ℤ[A, A⁻¹] → ℂ[[ħ]]` that sends
the variable `A` of the Laurent polynomials to `-exp(iħ/4)` is injective: the coefficient ring
of the Kauffman bracket embeds in `ℂ[[ħ]]`. -/
theorem eval₂_injective :
    Function.Injective
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ)) formalParameter) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hsum : p = ∑ n ∈ p.coeff.support,
      LaurentPolynomial.C (p.coeff n) * LaurentPolynomial.T n := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [LaurentPolynomial.single_eq_C_mul_T]
  rw [hsum, map_sum] at hp
  have h0 : ∑ n ∈ p.coeff.support, ((p.coeff n : ℤ) : ℂ) •
      ((formalParameter ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 0 := by
    rw [← hp]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [LaurentPolynomial.eval₂_C_mul_T, eq_intCast (Int.castRingHom (PowerSeries ℂ)),
      ← map_intCast (C (R := ℂ)), ← smul_eq_C_mul]
  have h1 := linearIndependent_iff'.1 linearIndependent_zpow p.coeff.support
    (fun n => ((p.coeff n : ℤ) : ℂ)) h0
  ext n
  by_cases hn : n ∈ p.coeff.support
  · exact_mod_cast h1 n hn
  · simpa using hn

/-- Substituting a complex number `x` for `ħ` in the parameter gives a convergent series with sum
`-exp(ix/4)`. -/
theorem hasSum_eval (x : ℂ) :
    HasSum (fun n : ℕ => coeff n (formalParameter : PowerSeries ℂ) * x ^ n)
      (-Complex.exp (Complex.I * x / 4)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * x / 4)).neg
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 : (fun n : ℕ => coeff n (formalParameter : PowerSeries ℂ) * x ^ n)
      = fun n : ℕ => -((Complex.I * x / 4) ^ n / (n.factorial : ℂ)) := by
    funext n
    rw [coeff_val]
    ring
  rw [h2]
  exact h

/-- At `ħ = 2π/k` the parameter takes the value `-exp(iπ/(2k))`, the root of unity `ζ_k` at which
the skein module is specialised at level `k`. -/
theorem hasSum_eval_level (k : ℕ) :
    HasSum (fun n : ℕ => coeff n (formalParameter : PowerSeries ℂ) * (2 * Real.pi / k : ℂ) ^ n)
      (-Complex.exp (Real.pi * Complex.I / (2 * k))) := by
  have h := hasSum_eval (2 * Real.pi / k : ℂ)
  convert h using 3
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
    ring

/-- The value of the parameter at `ħ = 2π/k` is a primitive `4k`-th root of unity: the series
obtained by substituting `2π/k` for `ħ` converges to a primitive `4k`-th root of unity. -/
theorem isPrimitiveRoot_eval_level (k : ℕ) (hk : 0 < k) :
    ∃ ζ : ℂ, HasSum (fun n : ℕ => coeff n (formalParameter : PowerSeries ℂ) *
        (2 * Real.pi / k : ℂ) ^ n) ζ ∧ IsPrimitiveRoot ζ (4 * k) := by
  refine ⟨_, hasSum_eval_level k, ?_⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcop : (2 * k + 1).Coprime (4 * k) := by
    have h1 : (2 * k + 1).Coprime 2 := by simp
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h1 h1) (by simp)
  have h := Complex.isPrimitiveRoot_exp_of_coprime (2 * k + 1) (4 * k) (by positivity) hcop
  convert h using 1
  have : (2 * Real.pi * Complex.I * (((2 * k + 1 : ℕ) : ℂ) / ((4 * k : ℕ) : ℂ)))
      = Real.pi * Complex.I / (2 * k) + Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Setting `ħ = 0` sends the parameter to the classical parameter `A = -1`, as units. -/
theorem map_constantCoeff :
    Units.map (constantCoeff : PowerSeries ℂ →+* ℂ).toMonoidHom formalParameter = -1 := by
  ext
  simp [constantCoeff_val]

/-- At `ħ = 0` the skein module over `ℂ[[ħ]]` at the formal parameter becomes the skein module
over `ℂ` at `A = -1`: its base change along the constant coefficient map is the skein module at
`-1`, by an isomorphism sending `c ⊗ [L]` to `c • [L]` for every framed link `L`. -/
theorem exists_specialisation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) :
    letI : Algebra (PowerSeries ℂ) ℂ := (constantCoeff : PowerSeries ℂ →+* ℂ).toAlgebra
    ∃ e : ℂ ⊗[PowerSeries ℂ] SkeinModule o (PowerSeries ℂ) formalParameter ≃ₗ[ℂ]
        SkeinModule o ℂ (-1),
      ∀ (c : ℂ) (L : FramedLink I M),
        e (c ⊗ₜ[PowerSeries ℂ] SkeinModule.mk o (PowerSeries ℂ) formalParameter L)
          = c • SkeinModule.mk o ℂ (-1) L := by
  let _ : Algebra (PowerSeries ℂ) ℂ := (constantCoeff : PowerSeries ℂ →+* ℂ).toAlgebra
  have aux : ∀ B : ℂˣ,
      Units.map (algebraMap (PowerSeries ℂ) ℂ : PowerSeries ℂ →* ℂ) formalParameter = B →
      ∃ e : ℂ ⊗[PowerSeries ℂ] SkeinModule o (PowerSeries ℂ) formalParameter ≃ₗ[ℂ]
        SkeinModule o ℂ B,
      ∀ (c : ℂ) (L : FramedLink I M),
        e (c ⊗ₜ[PowerSeries ℂ] SkeinModule.mk o (PowerSeries ℂ) formalParameter L)
          = c • SkeinModule.mk o ℂ B L := by
    rintro B rfl
    exact ⟨SkeinModule.baseChangeEquiv o (PowerSeries ℂ) formalParameter ℂ,
      SkeinModule.baseChangeEquiv_tmul_mk o (PowerSeries ℂ) formalParameter ℂ⟩
  exact aux (-1) map_constantCoeff

/-- **Classical limit.** Setting `ħ = 0` maps the skein module over `ℂ[[ħ]]` at the formal
parameter onto the skein module over `ℂ` at `A = -1`: there is a map, linear along the constant
coefficient `ℂ[[ħ]] → ℂ`, which sends the class of every framed link to its class, is surjective,
and whose kernel consists exactly of the multiples of `ħ`. -/
theorem exists_classicalLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) :
    ∃ σ : SkeinModule o (PowerSeries ℂ) formalParameter
        →ₛₗ[(constantCoeff : PowerSeries ℂ →+* ℂ)] SkeinModule o ℂ (-1),
      (∀ L : FramedLink I M, σ (SkeinModule.mk o (PowerSeries ℂ) formalParameter L)
        = SkeinModule.mk o ℂ (-1) L) ∧
      Function.Surjective σ ∧
      ∀ x, σ x = 0 ↔ ∃ y, x = (X : PowerSeries ℂ) • y := by
  let _ : Algebra (PowerSeries ℂ) ℂ := (constantCoeff : PowerSeries ℂ →+* ℂ).toAlgebra
  obtain ⟨e, he⟩ := exists_specialisation o
  have hsmul : ∀ (r : PowerSeries ℂ) (c : ℂ), r • c = constantCoeff r * c := fun r c => rfl
  let σ : SkeinModule o (PowerSeries ℂ) formalParameter
      →ₛₗ[(constantCoeff : PowerSeries ℂ →+* ℂ)] SkeinModule o ℂ (-1) :=
    { toFun := fun x => e ((1 : ℂ) ⊗ₜ[PowerSeries ℂ] x)
      map_add' := fun x y => by rw [tmul_add, map_add]
      map_smul' := fun r x => by
        rw [← TensorProduct.smul_tmul, hsmul, mul_one, ← map_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one] }
  have hσ : ∀ x, σ x = e ((1 : ℂ) ⊗ₜ[PowerSeries ℂ] x) := fun x => rfl
  have hmk : ∀ L : FramedLink I M, σ (SkeinModule.mk o (PowerSeries ℂ) formalParameter L)
      = SkeinModule.mk o ℂ (-1) L := fun L => by rw [hσ, he, one_smul]
  refine ⟨σ, hmk, ?_, ?_⟩
  · intro z
    refine SkeinModule.induction_on o ℂ (-1) (p := fun z => ∃ x, σ x = z) z ?_ ?_ ?_
    · exact fun L => ⟨_, hmk L⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add σ x y⟩
    · rintro c _ ⟨x, rfl⟩
      refine ⟨(C c : PowerSeries ℂ) • x, ?_⟩
      rw [map_smulₛₗ, constantCoeff_C]
  · intro x
    rw [hσ, e.map_eq_zero_iff]
    exact one_tmul_eq_zero_iff x

/-- The relation removing a trivial component, at the formal parameter: a framed link `L'` which
is the union of `L` and a trivial framed knot has the class `-(exp(iħ/2) + exp(-iħ/2)) [L]`, that
is `-2 cos(ħ/2) [L]`, in the skein module over `ℂ[[ħ]]`. -/
theorem mk_trivialUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    SkeinModule.mk o (PowerSeries ℂ) formalParameter L'
      = -((rescale (Complex.I / 2) (exp ℂ) + rescale (-(Complex.I / 2)) (exp ℂ))
          • SkeinModule.mk o (PowerSeries ℂ) formalParameter L) := by
  rw [SkeinModule.mk_trivialUnion o (PowerSeries ℂ) formalParameter h, ← neg_smul, ← neg_smul,
    ← loop_value]
  congr 1
  ring

/-- The skein relation at the formal parameter: for a skein triple `(L₊, L₀, L∞)`,
`[L₊] = -exp(iħ/4) [L₀] - exp(-iħ/4) [L∞]` in the skein module over `ℂ[[ħ]]`. -/
theorem mk_skeinTriple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModule.mk o (PowerSeries ℂ) formalParameter Lp
      = -(rescale (Complex.I / 4) (exp ℂ) • SkeinModule.mk o (PowerSeries ℂ) formalParameter L0)
        - rescale (-(Complex.I / 4)) (exp ℂ)
          • SkeinModule.mk o (PowerSeries ℂ) formalParameter Li := by
  have hA : (formalParameter : PowerSeries ℂ) = -rescale (Complex.I / 4) (exp ℂ) := rfl
  rw [SkeinModule.mk_skeinTriple o (PowerSeries ℂ) formalParameter h, inv_val, hA, neg_smul,
    neg_smul, sub_eq_add_neg]

end formalParameter

end Skein
