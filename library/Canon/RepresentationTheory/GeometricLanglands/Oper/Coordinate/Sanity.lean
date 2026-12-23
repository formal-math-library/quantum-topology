import Canon.RepresentationTheory.GeometricLanglands.Oper.Coordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry

namespace OperCoordinateSanity

/-- The operator `a ∂² + w ∂ + z` of order `≤ 2`. -/
def ord2 {R : Type*} [CommRing R] (a w z : R) : CoordDiffOperator R 2 where
  coeff i := if i = 0 then z else if i = 1 then w else if i = 2 then a else 0
  coeff_eq_zero i hi := by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Model (rt-def-principal-symbol): Frenkel's second order operator `v₂ ∂ₜ² + v₁ ∂ₜ + v₀` on the
disc `ℚ⟦t⟧` with `∂ = d/dt`, at the concrete coefficients `v₂ = 1 + t`, `v₁ = t`, `v₀ = 1`
(frenkel-langlands-loop-groups, §3.5.7, p. 97). -/
def discOperatorTwo : CoordDiffOperator ℚ⟦X⟧ 2 := ord2 (1 + PowerSeries.X) PowerSeries.X 1

/-- Test (rt-def-principal-symbol): the principal symbol of `(1 + t) ∂ₜ² + t ∂ₜ + 1` is `1 + t`,
which is nonzero, so the model has order exactly `2`. -/
theorem principalSymbol_discOperatorTwo :
    discOperatorTwo.principalSymbol = 1 + PowerSeries.X ∧ discOperatorTwo.principalSymbol ≠ 0 := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp [discOperatorTwo, ord2, CoordDiffOperator.principalSymbol] at this

/-- `[P, r] m = P (r m) - r P m` on a ring acting on itself. -/
theorem smulCommutator_apply' {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (r : R) (P : R →ₗ[k] R) (m : R) :
    LinearMap.smulCommutator r P m = P (r * m) - r * P m := by
  simp only [LinearMap.smulCommutator, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]

/-- `P f = v₀ f + v₁ ∂f + v₂ ∂²f` for `P` of order `≤ 2`. -/
theorem toLinearMap_two_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (P : CoordDiffOperator R 2) (d : Derivation k R R) (f : R) :
    P.toLinearMap d f = P.coeff 0 * f + P.coeff 1 * d f + P.coeff 2 * d (d f) := by
  simp only [CoordDiffOperator.toLinearMap, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, pow_zero, pow_one, sq,
    Module.End.one_apply, Derivation.coeFn_coe]

/-- Characterisation (rt-def-principal-symbol): for an operator of order `≤ 2` on the disc,
`[[P, t], t] 1 = 2 σ(P)`. -/
theorem smulCommutator_smulCommutator_one (P : CoordDiffOperator ℚ⟦X⟧ 2) :
    LinearMap.smulCommutator (PowerSeries.X : ℚ⟦X⟧) (LinearMap.smulCommutator
      (PowerSeries.X : ℚ⟦X⟧) (P.toLinearMap (PowerSeries.derivative ℚ))) 1 =
        2 * P.principalSymbol := by
  rw [show P.principalSymbol = P.coeff 2 from rfl]
  simp only [smulCommutator_apply', toLinearMap_two_apply, mul_one, Derivation.leibniz,
    smul_eq_mul, PowerSeries.derivative_X, Derivation.map_one_eq_zero, map_add, map_zero]
  ring

/-- Degenerate (rt-def-principal-symbol): an operator of order `0` is multiplication by its
principal symbol. -/
theorem principalSymbol_order_zero {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (P : CoordDiffOperator R 0) (d : Derivation k R R) : P.principalSymbol = P.toLinearMap d 1 := by
  simp [CoordDiffOperator.toLinearMap, CoordDiffOperator.principalSymbol]

/-- Characterisation (rt-def-subprincipal-symbol): for an operator of order `≤ 2` on the disc,
`[P, t] 1` is the subprincipal symbol. -/
theorem smulCommutator_one (P : CoordDiffOperator ℚ⟦X⟧ 2) :
    LinearMap.smulCommutator (PowerSeries.X : ℚ⟦X⟧) (P.toLinearMap (PowerSeries.derivative ℚ)) 1 =
      P.subprincipalSymbol := by
  rw [show P.subprincipalSymbol = P.coeff 1 from rfl]
  simp only [smulCommutator_apply', toLinearMap_two_apply, mul_one, PowerSeries.derivative_X,
    Derivation.map_one_eq_zero, map_zero]
  ring

/-- Degenerate (rt-def-subprincipal-symbol): an operator of order `0` has subprincipal symbol `0`
(there is no `∂⁻¹` term). -/
theorem subprincipalSymbol_order_zero {R : Type*} [CommRing R] (P : CoordDiffOperator R 0) :
    P.subprincipalSymbol = 0 := rfl

/-- Characterisation (rt-def-subprincipal-symbol): for `∂ + v` of order `1`, the subprincipal
symbol is `v = (∂ + v) 1`. -/
theorem subprincipalSymbol_order_one {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (P : CoordDiffOperator R 1) (d : Derivation k R R) :
    P.subprincipalSymbol = P.toLinearMap d 1 := by
  simp [CoordDiffOperator.toLinearMap, CoordDiffOperator.subprincipalSymbol, Finset.sum_range_succ]

/-- Degenerate (rt-def-oper-10): there is exactly one `sl₁`-oper, `∂`. -/
theorem subsingleton_coordSlOper_one (R : Type*) [CommRing R] : Subsingleton (CoordSlOper R 1) := by
  constructor
  rintro ⟨⟨p, hp⟩, hp1, hp0⟩ ⟨⟨q, hq⟩, hq1, hq0⟩
  change p 1 = 1 at hp1
  change p 0 = 0 at hp0
  change q 1 = 1 at hq1
  change q 0 = 0 at hq0
  apply Subtype.ext
  change CoordDiffOperator.mk p hp = CoordDiffOperator.mk q hq
  congr 1
  funext i
  rcases i with _ | _ | i
  · rw [hp0, hq0]
  · rw [hp1, hq1]
  · rw [hp (i + 2) (by omega), hq (i + 2) (by omega)]

/-- Characterisation (rt-def-oper-10): the `sl₂`-opers are the projective connections `∂² - v`,
one for each `v`. -/
theorem exists_coordSlOper_two {R : Type*} [CommRing R] (v : R) :
    ∃ P : CoordSlOper R 2, P.1.coeff 0 = -v ∧ P.1.coeff 1 = 0 :=
  ⟨⟨ord2 1 0 (-v), by simp [CoordDiffOperator.principalSymbol, ord2],
    by simp [CoordDiffOperator.subprincipalSymbol, ord2]⟩, by simp [ord2], by simp [ord2]⟩

/-- Test (rt-not-projective-connections-differentials-bounded-pole-order-orig): `t^{-m} dtᵐ`
has a pole of order `≤ m`. -/
theorem single_neg_mem (m : ℕ) :
    HahnSeries.single (-(m : ℤ)) (1 : ℚ) ∈ boundedPoleDifferentials ℚ m := by
  rw [mem_boundedPoleDifferentials]
  intro i hi
  rw [HahnSeries.coeff_single_of_ne (by omega)]

/-- Non-instance (rt-not-projective-connections-differentials-bounded-pole-order-orig):
`t^{-m-1} dtᵐ` does not have a pole of order `≤ m`. -/
theorem single_neg_succ_not_mem (m : ℕ) :
    HahnSeries.single (-(m : ℤ) - 1) (1 : ℚ) ∉ boundedPoleDifferentials ℚ m := by
  rw [mem_boundedPoleDifferentials]
  intro h
  have := h (-(m : ℤ) - 1) (by omega)
  rw [HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

/-- Test (rt-not-projective-connections-differentials-bounded-pole-order-orig): `∂² - t⁻²` lies
in `Proj_2`. -/
theorem exists_projConnPoleLE_two :
    ∃ P : ProjConnPoleLE ℚ 2, P.1.1.coeff 0 = -HahnSeries.single (-2) 1 := by
  obtain ⟨P, hP, -⟩ := exists_coordSlOper_two (HahnSeries.single (-2 : ℤ) (1 : ℚ))
  refine ⟨⟨P, ?_⟩, hP⟩
  rw [hP, mem_boundedPoleDifferentials]
  intro i hi
  rw [HahnSeries.coeff_neg, HahnSeries.coeff_single_of_ne (by omega), neg_zero]

/-- Non-instance (rt-not-projective-connections-differentials-bounded-pole-order-orig): `∂² - t⁻³`
is not in `Proj_2`. -/
theorem not_exists_projConnPoleLE_three :
    ¬ ∃ P : ProjConnPoleLE ℚ 2, P.1.1.coeff 0 = -HahnSeries.single (-3) 1 := by
  rintro ⟨P, hP⟩
  have := (mem_boundedPoleDifferentials.mp P.2) (-3) (by norm_num)
  rw [hP, HahnSeries.coeff_neg, HahnSeries.coeff_single_same] at this
  norm_num at this

/-- The `PGL₂`-oper `∂ + f + q e` (Sturm–Liouville `∂² - q`). -/
def canonicalForm {A : Type*} [CommRing A] (q : A) : SlTwoOperForm A where
  form := !![0, q; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- The `PGL₂`-oper `∂ + u f`, `u` a unit. -/
def scaledF {A : Type*} [CommRing A] (u : A) (hu : IsUnit u) : SlTwoOperForm A where
  form := !![0, 0; u, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simpa using hu

section Chart

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (c : CurveCoordinate k A)

/-- Helper (Drinfeld–Sokolov, `2` invertible): every `𝔰𝔩₂`-oper is `B_ad`-gauge equivalent to
some `∂ + f + q e`. -/
theorem exists_adGauge_canonicalForm (h2 : IsUnit (2 : A)) (F : SlTwoOperForm A) :
    ∃ q : A, Nonempty (SlTwoOperForm.AdGauge c F (canonicalForm q)) := by
  obtain ⟨M, htr, hu⟩ := F
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
  have he := Ring.mul_inverse_cancel _ hu
  have h2' := Ring.mul_inverse_cancel _ h2
  refine ⟨M 1 0 * M 0 1 + (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2) *
      M 1 1 - c.deriv (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2) +
      c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2 *
        (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2),
    ⟨⟨!![M 1 0, M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2; 0, 1], rfl, ?_,
      -(c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2), ?_⟩⟩⟩
  · simpa [Matrix.det_fin_two] using hu
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul] <;>
      simp [canonicalForm]
    all_goals first
      | ring1
      | linear_combination (-(M 1 0)) * htr' - (c.deriv (M 1 0) * 2 * Ring.inverse 2) * he -
          c.deriv (M 1 0) * h2'

/-- Helper (`2` invertible): `∂ + f + q e ≅ ∂ + f + q' e` under `B_ad`-gauge forces `q = q'`. -/
theorem canonicalForm_eq_of_adGauge (h2 : IsUnit (2 : A)) {q q' : A}
    (g : SlTwoOperForm.AdGauge c (canonicalForm q) (canonicalForm q')) : q = q' := by
  obtain ⟨m, h10, hdet, s, hconj⟩ := g
  have e : ∀ i j, ((canonicalForm q').form * m) i j =
      (m * (canonicalForm q).form - m.map c.deriv - s • m) i j := fun i j => by rw [hconj]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, h10] at e00 e01 e10 e11
  have hb : m 0 1 = 0 := by
    rw [e10] at e00
    have : (2 : A) * m 0 1 = 2 * 0 := by linear_combination e11 - e00
    exact h2.mul_left_cancel this
  rw [hb] at e01
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have hu : IsUnit (m 1 1) := isUnit_of_mul_isUnit_right hdet
  refine (hu.mul_right_cancel ?_).symm
  simp at e01
  linear_combination e01 + q * e10

/-- Test (rt-con-space-op-g-g-opers-standard-disc-gauge-equivalence-quotient): the
`H`-normalisation: `∂ + r f` and `∂ + f` are the same point of `Op_G`, `G = PGL₂`, for a constant
unit `r` (false for `SL₂`-gauge, where `r` must be a square). -/
theorem mk_scaledF_eq (r : kˣ) :
    (Quotient.mk (SlTwoOperForm.adGaugeSetoid c)
      (scaledF (algebraMap k A r) (r.isUnit.map _)) : PGLTwoOpers c) =
      Quotient.mk (SlTwoOperForm.adGaugeSetoid c) (scaledF 1 isUnit_one) := by
  refine Quotient.sound ⟨⟨!![algebraMap k A r, 0; 0, 1], rfl, ?_, 0, ?_⟩⟩
  · simpa [Matrix.det_fin_two] using r.isUnit.map (algebraMap k A)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, scaledF, Derivation.map_algebraMap]

/-- Non-instance (rt-con-space-op-g-g-opers-standard-disc-gauge-equivalence-quotient): `∂ + f`
and `∂ + f + e` are different points of `Op_G` (`2` invertible, `A ≠ 0`). -/
theorem mk_canonicalForm_zero_ne_one [Nontrivial A] (h2 : IsUnit (2 : A)) :
    (Quotient.mk (SlTwoOperForm.adGaugeSetoid c) (canonicalForm 0) : PGLTwoOpers c) ≠
      Quotient.mk (SlTwoOperForm.adGaugeSetoid c) (canonicalForm 1) := by
  intro h
  obtain ⟨g⟩ := Quotient.exact h
  exact zero_ne_one (canonicalForm_eq_of_adGauge c h2 g)

end Chart

/-- Test (rt-not-notation-op-reg-g-honest-opers-disc): `Op^reg_{𝔰𝔩₂} ≅ ℚ⟦t⟧`, every point is
`∂ + f + v(t) e` (`∂² - v`) for exactly one `v`. -/
theorem regOpers_existsUnique (x : RegOpers ℚ) :
    ∃! q : ℚ⟦X⟧, x = Quotient.mk _ (canonicalForm q) := by
  have h2 : IsUnit (2 : ℚ⟦X⟧) := by
    have := (Ne.isUnit (two_ne_zero : (2 : ℚ) ≠ 0)).map (PowerSeries.C : ℚ →+* ℚ⟦X⟧)
    rwa [map_ofNat] at this
  induction x using Quotient.inductionOn with
  | h F =>
    obtain ⟨q, ⟨g⟩⟩ := exists_adGauge_canonicalForm (discCoordinate ℚ) h2 F
    refine ⟨q, Quotient.sound ⟨g⟩, fun q' hq' => ?_⟩
    obtain ⟨g'⟩ := Quotient.exact hq'
    exact (canonicalForm_eq_of_adGauge (discCoordinate ℚ) h2 (g.symm.comp g')).symm

/-- Non-instance (rt-not-notation-op-reg-g-honest-opers-disc): `Op^reg_{𝔰𝔩₂}` over `ℚ` is not a
single point: `∂ + f` and `∂ + f + e` are different opers on the disc. -/
theorem exists_regOpers_ne : ∃ x y : RegOpers ℚ, x ≠ y := by
  have h2 : IsUnit (2 : ℚ⟦X⟧) := by
    have := (Ne.isUnit (two_ne_zero : (2 : ℚ) ≠ 0)).map (PowerSeries.C : ℚ →+* ℚ⟦X⟧)
    rwa [map_ofNat] at this
  exact ⟨_, _, mk_canonicalForm_zero_ne_one (discCoordinate ℚ) h2⟩

/-- Degenerate (rt-def-oper-condition-origin): the `0`-oper condition is the oper condition on
`D` (`M₁₀` a unit). -/
theorem isLambdaOper_zero_iff {k : Type*} [CommRing k] (M : Matrix (Fin 2) (Fin 2) k⟦X⟧) :
    IsLambdaOper 0 M ↔ IsUnit (M 1 0) := by
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ⟨M 1 0, h, by simp⟩⟩
  rw [h, pow_zero, one_mul]
  exact hv

/-- Test (rt-def-oper-condition-origin): `∂ + tᵐ f` satisfies the condition for `m` and not for
`m + 1` (vanishing to order exactly `m`). -/
theorem isLambdaOper_X_pow (m : ℕ) :
    IsLambdaOper m !![0, 0; (PowerSeries.X : ℚ⟦X⟧) ^ m, 0] ∧
      ¬ IsLambdaOper (m + 1) !![0, 0; (PowerSeries.X : ℚ⟦X⟧) ^ m, 0] := by
  refine ⟨⟨1, isUnit_one, by simp⟩, fun ⟨v, _, h⟩ => ?_⟩
  have := congrArg (PowerSeries.coeff m) h
  simp [PowerSeries.coeff_X_pow_mul'] at this

/-- Non-instance (rt-def-oper-condition-origin): a connection with `𝔤/𝔟`-component `0` satisfies
no λ-oper condition. -/
theorem not_isLambdaOper_zero (m : ℕ) : ¬ IsLambdaOper m (0 : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) := by
  rintro ⟨v, hv, h⟩
  have h' : (PowerSeries.X : ℚ⟦X⟧) ^ m = 0 := by
    simpa [hv.mul_left_eq_zero] using h.symm
  have := congrArg (PowerSeries.coeff m) h'
  simp at this

/-- `d/dt (a tⁿ) = n a tⁿ⁻¹` in `ℚ⸨t⸩`. -/
theorem derivative_single (n : ℤ) (a : ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single n a) =
      HahnSeries.single (n - 1) ((n : ℚ) * a) := by
  ext i
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : i = n - 1
  · subst h
    simp
  · rw [if_neg (by omega), if_neg h, smul_zero]

/-- `(r tᵇ) x` has `n`-th coefficient `r x_{n-b}`. -/
theorem coeff_single_mul' {k : Type*} [CommRing k] (b n : ℤ) (r : k) (x : k⸨X⸩) :
    (HahnSeries.single b r * x).coeff n = r * x.coeff (n - b) := by
  rw [show n = (n - b) + b by ring, HahnSeries.coeff_single_mul_add, add_sub_cancel_right]

/-- The `n`-th coefficient of `d/dt x` is `(n + 1) x_{n+1}`. -/
theorem coeff_derivative {k : Type*} [CommRing k] (x : k⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative k x).coeff n = ((n + 1 : ℤ) : k) * x.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

/-- `d/dt` on `k⸨t⸩` extends `d/dt` on `k⟦t⟧`. -/
theorem derivative_ofPowerSeries {k : Type*} [CommRing k] (p : k⟦X⟧) :
    LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k p) =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
  ext n
  rw [coeff_derivative]
  rcases lt_or_ge n 0 with hn | hn
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos hn]
    split_ifs with h
    · rw [mul_zero]
    · rw [show n = -1 by omega]; simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `d/dt (tᵃ x) = a tᵃ⁻¹ x + tᵃ d/dt x`. -/
theorem derivative_single_mul {k : Type*} [CommRing k] (a : ℤ) (x : k⸨X⸩) :
    LaurentSeries.derivative k (HahnSeries.single a 1 * x) =
      HahnSeries.single (a - 1) (a : k) * x +
        HahnSeries.single a 1 * LaurentSeries.derivative k x := by
  ext n
  rw [HahnSeries.coeff_add, coeff_derivative, coeff_single_mul', coeff_single_mul',
    coeff_single_mul', coeff_derivative, show n + 1 - a = n - (a - 1) by ring,
    show n - a + 1 = n - (a - 1) by ring]
  push_cast
  ring

/-- The Leibniz rule for `d/dt` on `k⸨t⸩`. -/
theorem derivative_mul {k : Type*} [CommRing k] (f h : k⸨X⸩) :
    LaurentSeries.derivative k (f * h) =
      LaurentSeries.derivative k f * h + f * LaurentSeries.derivative k h := by
  have hS (a : ℤ) : HahnSeries.single (a - 1) (a : k) =
      HahnSeries.C (a : k) * HahnSeries.single (-1) 1 * HahnSeries.single a 1 := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one,
      mul_one]
    congr 2
    ring
  have hab (a b : ℤ) : HahnSeries.single (a + b) (1 : k) =
      HahnSeries.single a 1 * HahnSeries.single b 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  rw [← LaurentSeries.single_order_mul_powerSeriesPart f,
    ← LaurentSeries.single_order_mul_powerSeriesPart h]
  have e : HahnSeries.single f.order (1 : k) * HahnSeries.ofPowerSeries ℤ k f.powerSeriesPart *
      (HahnSeries.single h.order 1 * HahnSeries.ofPowerSeries ℤ k h.powerSeriesPart) =
      HahnSeries.single (f.order + h.order) 1 *
        HahnSeries.ofPowerSeries ℤ k (f.powerSeriesPart * h.powerSeriesPart) := by
    rw [map_mul, hab]
    ring
  rw [e, derivative_single_mul, derivative_single_mul, derivative_single_mul,
    derivative_ofPowerSeries, derivative_ofPowerSeries, derivative_ofPowerSeries,
    Derivation.leibniz, hS, hS, hS, hab]
  simp only [smul_eq_mul, map_add, map_mul, Int.cast_add]
  ring

/-- `f ∈ tᵃ ℚ⟦t⟧`, i.e. the coefficients of `f` below `a` vanish. -/
def VanishBelow (a : ℤ) (f : ℚ⸨X⸩) : Prop := ∀ i < a, f.coeff i = 0

namespace VanishBelow

variable {a b : ℤ} {f g : ℚ⸨X⸩}

theorem mono (hab : b ≤ a) (hf : VanishBelow a f) : VanishBelow b f :=
  fun i hi => hf i (by omega)

theorem add (hf : VanishBelow a f) (hg : VanishBelow a g) : VanishBelow a (f + g) :=
  fun i hi => by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]

theorem neg (hf : VanishBelow a f) : VanishBelow a (-f) :=
  fun i hi => by rw [HahnSeries.coeff_neg, hf i hi, neg_zero]

theorem sub (hf : VanishBelow a f) (hg : VanishBelow a g) : VanishBelow a (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem order_self (f : ℚ⸨X⸩) : VanishBelow f.order f :=
  fun _ hi => HahnSeries.coeff_eq_zero_of_lt_order hi

theorem le_order (hf : VanishBelow a f) (h0 : f ≠ 0) : a ≤ f.order := by
  by_contra hlt
  exact (mt HahnSeries.coeff_order_eq_zero.mp h0) (hf _ (by omega))

theorem mul (hf : VanishBelow a f) (hg : VanishBelow b g) : VanishBelow (a + b) (f * g) := by
  intro i hi
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul, HahnSeries.coeff_zero]
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero, HahnSeries.coeff_zero]
  have h1 := hf.le_order hf0
  have h2 := hg.le_order hg0
  exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [HahnSeries.order_mul hf0 hg0]; omega)

theorem derivative (hf : VanishBelow a f) :
    VanishBelow (a - 1) (LaurentSeries.derivative ℚ f) :=
  fun i hi => by rw [coeff_derivative, hf (i + 1) (by omega), mul_zero]

theorem ofPowerSeries (p : ℚ⟦X⟧) : VanishBelow 0 (HahnSeries.ofPowerSeries ℤ ℚ p) :=
  fun i hi => by rw [PowerSeries.coeff_coe, if_pos hi]

/-- `x d ∈ t^{ord d + c} ℚ⟦t⟧` forces `x ∈ t^c ℚ⟦t⟧`. -/
theorem of_mul_right {x d : ℚ⸨X⸩} {c : ℤ} (hd : d ≠ 0) (h : VanishBelow (d.order + c) (x * d)) :
    VanishBelow c x := by
  intro i hi
  by_contra hx0
  have hx : x ≠ 0 := fun h0 => hx0 (by rw [h0, HahnSeries.coeff_zero])
  have hle := HahnSeries.order_le_of_coeff_ne_zero hx0
  have hne := mt HahnSeries.coeff_order_eq_zero.mp (mul_ne_zero hx hd)
  rw [HahnSeries.order_mul hx hd] at hne
  exact hne (h _ (by omega))

theorem of_two_mul {x : ℚ⸨X⸩} (h : VanishBelow a (2 * x)) : VanishBelow a x := by
  intro i hi
  have := h i hi
  rw [show (2 : ℚ⸨X⸩) = HahnSeries.C (2 : ℚ) from (map_ofNat HahnSeries.C 2).symm,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- A nonzero pair has a common lowest index. -/
theorem exists_pair {x y : ℚ⸨X⸩} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ a, VanishBelow a x ∧ VanishBelow a y ∧ (x.coeff a ≠ 0 ∨ y.coeff a ≠ 0) := by
  by_cases hx : x = 0
  · have hy := h.resolve_left (not_not.mpr hx)
    exact ⟨y.order, fun i _ => by rw [hx, HahnSeries.coeff_zero], order_self y,
      Or.inr (mt HahnSeries.coeff_order_eq_zero.mp hy)⟩
  by_cases hy : y = 0
  · exact ⟨x.order, order_self x, fun i _ => by rw [hy, HahnSeries.coeff_zero],
      Or.inl (mt HahnSeries.coeff_order_eq_zero.mp hx)⟩
  rcases le_total x.order y.order with hle | hle
  · exact ⟨x.order, order_self x, (order_self y).mono hle,
      Or.inl (mt HahnSeries.coeff_order_eq_zero.mp hx)⟩
  · exact ⟨y.order, (order_self x).mono hle, order_self y,
      Or.inr (mt HahnSeries.coeff_order_eq_zero.mp hy)⟩

end VanishBelow

/-- Characterisation (rt-def-oper-13): an oper regular on `D` has no monodromy. -/
theorem isMonodromyFree_of_regular (N : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) (F : SlTwoOperForm ℚ⸨X⸩)
    (hF : F.form = N.map (HahnSeries.ofPowerSeries ℤ ℚ)) : F.IsMonodromyFree := by
  refine ⟨1, 0, N, by simp, ?_⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ⸨X⸩).map (LaurentSeries.derivative ℚ) = 0 := by
    ext i j : 1
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · rw [← HahnSeries.single_zero_one, derivative_single]
      simp
    · exact map_zero (LaurentSeries.derivative ℚ : ℚ⸨X⸩ →ₗ[ℚ] ℚ⸨X⸩)
  rw [h1, hF, Matrix.mul_one, Matrix.one_mul, zero_smul, sub_zero, sub_zero]

/-- The oper `∂ + diag(t⁻¹, -t⁻¹) + f` on `D°`, singular at the origin. -/
def singularForm : SlTwoOperForm ℚ⸨X⸩ where
  form := !![HahnSeries.single (-1) 1, 0; 1, -HahnSeries.single (-1) 1]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- Test (rt-def-oper-13): `∂ + diag(t⁻¹, -t⁻¹) + f`, singular at `0`, has no monodromy: the
gauge `g = [[t, 0], [-1, t⁻¹]]` (inverse of the fundamental matrix) takes it to `∂`. -/
theorem singularForm_isMonodromyFree : singularForm.IsMonodromyFree := by
  refine ⟨!![HahnSeries.single 1 1, 0; -1, HahnSeries.single (-1) 1], 0, 0, ?_, ?_⟩
  · simp [Matrix.det_fin_two, HahnSeries.single_mul_single]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, singularForm, HahnSeries.single_mul_single,
        ← HahnSeries.single_zero_one]

/-- Test (rt-def-oper-13): the singular oper `∂ + diag(t⁻¹, -t⁻¹) + f` is a point of
`Op^loc_X` (opers with singularities but without monodromy). -/
theorem exists_singular_monodromyFreeOpers : ∃ F : MonodromyFreeOpers ℚ,
    F = Quotient.mk _ ⟨singularForm, singularForm_isMonodromyFree⟩ :=
  ⟨_, rfl⟩

/-- Non-instance (rt-def-oper-13): the irregular oper `∂ + f + t⁻³ e` (`∂² - t⁻³`) has monodromy:
no gauge transformation `g ∈ GL₂(ℚ⸨t⸩)` modulo scalars takes it to a connection regular on `D`. -/
theorem not_isMonodromyFree_irregular :
    ¬ (canonicalForm (HahnSeries.single (-3) 1 : ℚ⸨X⸩)).IsMonodromyFree := by
  rintro ⟨g, s, N, hu, h⟩
  set D := LaurentSeries.derivative ℚ (V := ℚ)
  set n := N.map (HahnSeries.ofPowerSeries ℤ ℚ)
  have hn (i j : Fin 2) : VanishBelow 0 (n i j) := VanishBelow.ofPowerSeries _
  have e (i j : Fin 2) : (n * g) i j =
      (g * (canonicalForm (HahnSeries.single (-3) 1 : ℚ⸨X⸩)).form - g.map D - s • g) i j := by
    rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, canonicalForm, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    mul_zero, mul_one, zero_add, add_zero] at e00 e01 e10 e11
  have hd0 : g.det ≠ 0 := hu.ne_zero
  have hdet : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  have hDd : D g.det = D (g 0 0) * g 1 1 + g 0 0 * D (g 1 1) -
      (D (g 0 1) * g 1 0 + g 0 1 * D (g 1 0)) := by
    rw [hdet, map_sub, derivative_mul, derivative_mul]
  have htr : 2 * s * g.det = -D g.det - (n 0 0 + n 1 1) * g.det := by
    rw [hDd, hdet]
    linear_combination e00 * g 1 1 - e01 * g 1 0 - e10 * g 0 1 + e11 * g 0 0
  have hs : VanishBelow (-1) s := by
    refine VanishBelow.of_two_mul (VanishBelow.of_mul_right hd0 ?_)
    rw [show g.det.order + -1 = g.det.order - 1 by ring, htr]
    exact ((VanishBelow.order_self g.det).derivative.neg).sub
      (((hn 0 0).add (hn 1 1)).mul (VanishBelow.order_self g.det) |>.mono (by omega))
  have hxy : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hd0 (by rw [hdet, hc.1, hc.2, zero_mul, mul_zero, sub_zero])
  obtain ⟨a, hx, hy, hxa⟩ := VanishBelow.exists_pair hxy
  have col (u z : ℚ⸨X⸩) (hz : VanishBelow a z) (i : Fin 2)
      (hu : u = n i 0 * g 0 0 + n i 1 * g 1 0 + D z + s * z) : VanishBelow (a - 1) u := by
    rw [hu]
    refine ((((hn i 0).mul hx).add ((hn i 1).mul hy)).mono (by omega)).add ?_ |>.add ?_
    · exact hz.derivative
    · exact (hs.mul hz).mono (by omega)
  have h01 := col (g 0 1) (g 0 0) hx 0 (by linear_combination -e00)
  have h11 := col (g 1 1) (g 1 0) hy 1 (by linear_combination -e10)
  have col2 (u z : ℚ⸨X⸩) (hz : VanishBelow (a - 1) z) (i : Fin 2)
      (hu : u * HahnSeries.single (-3) 1 = n i 0 * g 0 1 + n i 1 * g 1 1 + D z + s * z) :
      u.coeff a = 0 := by
    have hv2 : VanishBelow (a - 2) (u * HahnSeries.single (-3) 1) := by
      rw [hu]
      refine ((((hn i 0).mul h01).add ((hn i 1).mul h11)).mono (by omega)).add ?_ |>.add ?_
      · exact hz.derivative.mono (by omega)
      · exact (hs.mul hz).mono (by omega)
    have := hv2 (a - 3) (by omega)
    rwa [mul_comm, coeff_single_mul', one_mul, show a - 3 - -3 = a by ring] at this
  have hx0 := col2 (g 0 0) (g 0 1) h01 0 (by linear_combination -e01)
  have hy0 := col2 (g 1 0) (g 1 1) h11 1 (by linear_combination -e11)
  rcases hxa with hxa | hxa
  exacts [hxa hx0, hxa hy0]

/-- `∂ + f + q e ≅ ∂ + f + q' e` under `B_ad(ℚ⸨t⸩)`-gauge forces `q = q'`. -/
theorem canonicalForm_eq_of_laurentGauge {q q' : ℚ⸨X⸩}
    (h : SlTwoOperForm.laurentGaugeSetoid ℚ (canonicalForm q) (canonicalForm q')) : q = q' := by
  obtain ⟨m, s, h10, hdet, hconj⟩ := h
  have e : ∀ i j, ((canonicalForm q').form * m) i j =
      (m * (canonicalForm q).form - m.map (LaurentSeries.derivative ℚ) - s • m) i j :=
    fun i j => by rw [hconj]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, h10] at e00 e01 e10 e11
  have hb : m 0 1 = 0 := by
    rw [e10] at e00
    have h2 : (2 : ℚ⸨X⸩) ≠ 0 := by
      rw [← map_ofNat HahnSeries.C 2]
      exact HahnSeries.C_ne_zero two_ne_zero
    have : (2 : ℚ⸨X⸩) * m 0 1 = 2 * 0 := by linear_combination e11 - e00
    exact mul_left_cancel₀ h2 this
  rw [hb] at e01
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have hu : IsUnit (m 1 1) := isUnit_of_mul_isUnit_right hdet
  refine (hu.mul_right_cancel ?_).symm
  simp at e01
  linear_combination e01 + q * e10

/-- `∂ + f + q e` with `q ∈ ℚ⟦t⟧` is regular on `D`, so has no monodromy. -/
theorem canonicalForm_isMonodromyFree (q : ℚ⟦X⟧) :
    (canonicalForm (HahnSeries.ofPowerSeries ℤ ℚ q)).IsMonodromyFree :=
  isMonodromyFree_of_regular !![0, q; 1, 0] _ (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [canonicalForm])

/-- Non-instance (rt-def-oper-13): `∂ + f` and `∂ + f + e` are different points of `Op^loc_X`
(gauge classes, not forms, are compared). -/
theorem mk_monodromyFree_zero_ne_one :
    (Quotient.mk ((SlTwoOperForm.laurentGaugeSetoid ℚ).comap Subtype.val)
      ⟨_, canonicalForm_isMonodromyFree 0⟩ : MonodromyFreeOpers ℚ) ≠
      Quotient.mk _ ⟨_, canonicalForm_isMonodromyFree 1⟩ := by
  intro h
  have h' := Quotient.exact h
  have := canonicalForm_eq_of_laurentGauge h'
  rw [map_zero, map_one] at this
  exact zero_ne_one this

/-- Test (rt-def-oper-13): the singular `∂ + diag(t⁻¹, -t⁻¹) + f` and `∂ + f` are the same point
of `Op^loc_X`: `g = [[1, -t⁻¹], [0, 1]] ∈ B(ℚ⸨t⸩)` gauges one to the other. -/
theorem mk_singularForm_eq :
    (Quotient.mk ((SlTwoOperForm.laurentGaugeSetoid ℚ).comap Subtype.val)
      ⟨singularForm, singularForm_isMonodromyFree⟩ : MonodromyFreeOpers ℚ) =
      Quotient.mk _ ⟨_, canonicalForm_isMonodromyFree 0⟩ := by
  refine Quotient.sound ⟨!![1, -HahnSeries.single (-1) 1; 0, 1], 0, rfl, by simp, ?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, singularForm, canonicalForm, HahnSeries.single_mul_single,
      ← HahnSeries.single_zero_one]

/-- Degenerate (rt-def-scheme-c-g-g-invariant-functionals-g): for abelian `𝔤` every polynomial
function is invariant. -/
theorem invariantPolynomials_eq_top_of_abelian {k L ι : Type*} [Field k] [CharZero k] [LieRing L]
    [LieAlgebra k L] [Fintype ι] (b : Module.Basis ι k L) (h : ∀ x y : L, ⁅x, y⁆ = 0) :
    LieAlgebra.invariantPolynomials b = ⊤ := by
  refine eq_top_iff.mpr fun f _ => LieAlgebra.mem_invariantPolynomials.mpr fun x => ?_
  have : LieAlgebra.adDerivationPoly b x = 0 :=
    MvPolynomial.derivation_ext fun j => by
      simp [LieAlgebra.adDerivationPoly, MvPolynomial.mkDerivation_X, h]
  rw [this]
  rfl

/-- Characterisation (rt-def-scheme-c-g-g-invariant-functionals-g): the coordinate function `ξⱼ`
is in `(Fun 𝔤)^G` iff it vanishes on `[𝔤, 𝔤]` (a function on `𝔤`, not on `𝔤*`: the transposed
action would test `ξᵢ⁅x, bⱼ⁆` instead). -/
theorem X_mem_invariantPolynomials_iff {k L ι : Type*} [Field k] [CharZero k] [LieRing L]
    [LieAlgebra k L] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) (j : ι) :
    MvPolynomial.X j ∈ LieAlgebra.invariantPolynomials b ↔ ∀ (x : L) i, b.coord j ⁅x, b i⁆ = 0 := by
  rw [LieAlgebra.mem_invariantPolynomials]
  simp only [LieAlgebra.adDerivationPoly, MvPolynomial.mkDerivation_X]
  constructor
  · intro h x i
    simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i (1 : k))) (h x)
  · intro h x
    simp [h]

end OperCoordinateSanity
