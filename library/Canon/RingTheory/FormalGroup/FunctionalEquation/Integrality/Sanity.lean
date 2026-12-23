import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

open Finset

namespace FunctionalEquationData

/-- Example (2.1.5) at `p = 2` (the data of `θ₁`): `ℤ ⊂ ℚ`, `σ = id`, `q = 2`, `𝔞 = 2ℤ`,
`s₁ = 1/2`, `sᵢ = 0` otherwise, are functional-equation ingredients. -/
theorem exists_int_rat_two : ∃ D : FunctionalEquationData ℤ ℚ,
    D.σ = RingHom.id ℚ ∧ D.q = 2 ∧ D.𝔞 = Ideal.span {2} ∧ D.s 1 = 1 / 2 := by
  refine ⟨{
    injective := Int.cast_injective
    σ := RingHom.id ℚ
    p := 2
    p_prime := Nat.prime_two
    q := 2
    exists_q_eq := ⟨1, one_pos, rfl⟩
    𝔞 := Ideal.span {2}
    s := fun i ↦ if i = 1 then 1 / 2 else 0
    frobenius := fun a ↦ ⟨a - a ^ 2, Ideal.mem_span_singleton.2 (by
        have h := even_iff_two_dvd.1 (Int.even_mul_pred_self a)
        have e : a - a ^ 2 = -(a * (a - 1)) := by ring
        rw [e]
        exact dvd_neg.2 h), by
        simp only [algebraMap_int_eq, eq_intCast, RingHom.id_apply, Int.cast_add, Int.cast_sub,
          Int.cast_pow]
        ring⟩
    p_mem := Ideal.subset_span (by simp)
    s_mul_mem := fun i a ha ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
      split_ifs
      · refine RingHom.mem_range.2 ⟨k, ?_⟩
        simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_ofNat]
        ring
      · exact RingHom.mem_range.2 ⟨0, by simp⟩
    σ_mul_mem := fun _ _ h ↦ h }, rfl, rfl, rfl, by simp⟩

/-- Non-instance for the Frobenius condition (2.1.2): over `A = K = 𝔽₂[X]` with `σ = id` and
`𝔞 = 0` there are no functional-equation data, since `X ≢ X^q`. -/
theorem not_exists_polynomial_id :
    ¬ ∃ D : FunctionalEquationData (Polynomial (ZMod 2)) (Polynomial (ZMod 2)),
      D.σ = RingHom.id _ ∧ D.𝔞 = ⊥ := by
  rintro ⟨D, hσ, h𝔞⟩
  obtain ⟨b, hb, h⟩ := D.frobenius Polynomial.X
  obtain ⟨r, hr, hq⟩ := D.exists_q_eq
  have hq1 : 1 < D.q := hq ▸ one_lt_pow₀ D.p_prime.one_lt hr.ne'
  rw [h𝔞, Ideal.mem_bot] at hb
  simp only [hσ, hb, add_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  have h1 := congrArg (Polynomial.coeff · 1) h
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_X_pow, hq1.ne, if_false] at h1
  exact absurd h1 (by decide)

/-- Non-instance for (2.1.4) `sᵢ 𝔞 ⊂ A`: over `ℤ ⊂ ℚ` with `𝔞 = 2ℤ`, `s₁ = 1/4` is impossible. -/
theorem not_exists_int_rat_quarter :
    ¬ ∃ D : FunctionalEquationData ℤ ℚ, D.𝔞 = Ideal.span {2} ∧ D.s 1 = 1 / 4 := by
  rintro ⟨D, h𝔞, hs⟩
  have h2 : (2 : ℤ) ∈ D.𝔞 := by rw [h𝔞]; exact Ideal.mem_span_singleton_self 2
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (D.s_mul_mem 1 2 h2)
  rw [hs] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_ofNat] at hc
  have h' : ((2 * c : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h'' : 2 * c = 1 := by exact_mod_cast h'
  omega

end FunctionalEquationData

namespace PowerSeries

/-- If all `sᵢ = 0` then `f_g(X) = g(X)` (for `g` without constant term). -/
theorem functionalEquationSeries_zero {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (σ : K →+* K) (q : ℕ) (hq : 1 < q) (g : PowerSeries A) (hg : constantCoeff g = 0) :
    functionalEquationSeries σ q hq 0 g = map (algebraMap A K) g := by
  ext n
  rw [functionalEquationSeries, coeff_mk, coeff_map]
  cases n with
  | zero => simp [functionalEquationSeries.go, hg]
  | succ n => simp [functionalEquationSeries.go]

/-- Degenerate case: `f_g(X)` has no constant term, whatever the constant term of `g`. -/
theorem constantCoeff_functionalEquationSeries {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → K) (g : PowerSeries A) :
    constantCoeff (functionalEquationSeries σ q hq s g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, functionalEquationSeries, coeff_mk,
    functionalEquationSeries.go]

end PowerSeries

namespace MvPowerSeries

/-- Agreement: congruence modulo `(0, degree m)` is Hazewinkel's congruence modulo degree `m`. -/
theorem modEqIdealDegree_bot_iff {τ A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (m : ℕ) (G H : MvPowerSeries τ K) :
    ModEqIdealDegree (⊥ : Ideal A) m G H ↔ ModEqDegree m G H := by
  simp only [ModEqIdealDegree, ModEqDegree, Ideal.mem_bot, exists_eq_left, map_zero, map_sub]
  exact forall₂_congr fun _ _ ↦ eq_comm.trans sub_eq_zero

/-- Non-instance: over `ℤ ⊂ ℚ`, `1 ≢ 0 mod (2ℤ, degree 1)`: the coefficients must lie in the
ideal of `A`, not merely in `K` or in `A`. -/
theorem not_modEqIdealDegree_one :
    ¬ ModEqIdealDegree (Ideal.span {(2 : ℤ)}) 1 (1 : MvPowerSeries (Fin 1) ℚ) 0 := by
  intro h
  obtain ⟨a, ha, h1⟩ := h 0 (by simp)
  simp only [sub_zero, coeff_zero_one, algebraMap_int_eq, eq_intCast, Int.cast_eq_one] at h1
  rw [h1, Ideal.mem_span_singleton] at ha
  omega

/-- If all `sᵢ = 0` then the `n`-dimensional `f_g(X)` is `g(X)` (for `g` without
constant terms). -/
theorem functionalEquationSeries_zero {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {n : ℕ} (σ : K →+* K) (q : ℕ) (hq : 1 < q) (g : Fin n → MvPowerSeries (Fin n) A)
    (hg : ∀ j, constantCoeff (g j) = 0) :
    functionalEquationSeries σ q hq 0 g = fun j ↦ map (algebraMap A K) (g j) := by
  funext j
  ext m
  rw [coeff_map]
  show functionalEquationSeries σ q hq 0 g j m = _
  simp only [functionalEquationSeries]
  rcases h : m.degree with _ | N
  · obtain rfl := (Finsupp.degree_eq_zero_iff m).1 h
    simp [functionalEquationSeries.go, hg]
  · simp [functionalEquationSeries.go]

/-- The matrices act on column vectors (`sᵢ · σ^i_* f_g`): for `n = 2`, `q = 2`, `σ = id`,
`s₁ = [[0, 1], [0, 0]]`, `g = (X₁, X₂)`, the coefficient of `X₂²` in `f_g` is `(1, 0)`
(it is `s₁ (0, 1)ᵀ`; the row-vector convention would give `(0, 0)`). -/
theorem functionalEquationSeries_matrix :
    coeff (Finsupp.single 1 2) (functionalEquationSeries (RingHom.id ℚ) 2 one_lt_two
      (fun i ↦ if (i : ℕ) = 1 then !![0, 1; 0, 0] else 0)
      (fun j ↦ (X j : MvPowerSeries (Fin 2) ℚ)) 0) = 1 ∧
    coeff (Finsupp.single 1 2) (functionalEquationSeries (RingHom.id ℚ) 2 one_lt_two
      (fun i ↦ if (i : ℕ) = 1 then !![0, 1; 0, 0] else 0)
      (fun j ↦ (X j : MvPowerSeries (Fin 2) ℚ)) 1) = 0 := by
  have a0 : Nat.succPNat 0 = 1 := rfl
  simp only [functionalEquationSeries, coeff_apply, Finsupp.degree_single]
  simp [functionalEquationSeries.go, Finset.sum_range_succ, Fin.forall_fin_two,
    Finsupp.single_apply, Finsupp.mapRange_single, coeff_X, dotProduct,
    Finsupp.single_eq_single_iff, a0]

end MvPowerSeries

namespace FormalGroup

/-- `f_S` at `p = 2`: the coefficient of `X³` is `S₃` (`3` is not a power of `2`, so `d₃ = b₃`). -/
theorem coeff_three_hazewinkelLogS :
    PowerSeries.coeff 3 (hazewinkelLogS 2) = MvPolynomial.X ⟨3, by norm_num⟩ := by
  have h3 : ¬ ∃ a ≤ 3, 2 ^ a = 3 := by
    rintro ⟨a, ha, h⟩
    interval_cases a <;> norm_num at h
  simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, h3]

/-- `f_S` at `p = 2`: the coefficient of `X⁴` is `S₂³/4 + S₄/2`
(`d₄ = s₁ σ(d₂) + s₂ σ²(d₁)` with `d₂ = S₂/2`, `σ(S₂) = S₂²`, `s₂ = S₄/2`). -/
theorem coeff_four_hazewinkelLogS :
    PowerSeries.coeff 4 (hazewinkelLogS 2) =
      MvPolynomial.C (1 / 4) * MvPolynomial.X ⟨2, le_rfl⟩ ^ 3 +
        MvPolynomial.C (1 / 2) * MvPolynomial.X ⟨4, by norm_num⟩ := by
  rw [show (MvPolynomial.C (1 / 4) : MvPolynomial {n : ℕ // 2 ≤ n} ℚ) =
    MvPolynomial.C (1 / 2) * MvPolynomial.C (1 / 2) by rw [← map_mul]; norm_num]
  have h2 : ∃ a ≤ 2, 2 ^ a = 2 := ⟨1, by norm_num, rfl⟩
  have h4 : ∃ a ≤ 4, 2 ^ a = 4 := ⟨2, by norm_num, rfl⟩
  simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, h2, h4,
    MvPolynomial.expand_X]
  ring

/-- `f_S` at `p = 2`: the coefficient of `X⁸` is
`S₂⁷/8 + S₂ S₄²/4 + S₂⁴ S₄/4 + S₈/2`; the middle term `s₂ σ²(d₂) = (S₄/2)(S₂⁴/2)` needs `σ²`,
not `σ`. -/
theorem coeff_eight_hazewinkelLogS :
    PowerSeries.coeff 8 (hazewinkelLogS 2) =
      MvPolynomial.C (1 / 2) ^ 3 * MvPolynomial.X ⟨2, le_rfl⟩ ^ 7 +
        MvPolynomial.C (1 / 2) ^ 2 * MvPolynomial.X ⟨2, le_rfl⟩ *
          MvPolynomial.X ⟨4, by norm_num⟩ ^ 2 +
        MvPolynomial.C (1 / 2) ^ 2 * MvPolynomial.X ⟨2, le_rfl⟩ ^ 4 *
          MvPolynomial.X ⟨4, by norm_num⟩ +
        MvPolynomial.C (1 / 2) * MvPolynomial.X ⟨8, by norm_num⟩ := by
  have h2 : ∃ a ≤ 2, 2 ^ a = 2 := ⟨1, by norm_num, rfl⟩
  have h4 : ∃ a ≤ 4, 2 ^ a = 4 := ⟨2, by norm_num, rfl⟩
  have h8 : ∃ a ≤ 8, 2 ^ a = 8 := ⟨3, by norm_num, rfl⟩
  simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, h2, h4, h8,
    MvPolynomial.expand_X]
  ring

/-- `f_{θ₁}` at `p = 2`: `f(X) = X + X²/2 + X⁴/4 + ⋯`, so the coefficients of `X²`, `X³`, `X⁴` are
`1/2`, `0`, `1/4` (not `1`, `0`, `1`: `s₁ = p⁻¹`). -/
theorem coeff_hazewinkelLogTheta_one :
    PowerSeries.coeff 2 (hazewinkelLogTheta 2 1) = 1 / 2 ∧
      PowerSeries.coeff 3 (hazewinkelLogTheta 2 1) = 0 ∧
      PowerSeries.coeff 4 (hazewinkelLogTheta 2 1) = 1 / 4 := by
  have a0 : Nat.succPNat 0 = 1 := rfl
  have a1 : Nat.succPNat 1 ≠ 1 := by decide
  simp [hazewinkelLogTheta, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, PowerSeries.coeff_X,
    a0, a1]
  norm_num

/-- `f_{θ₂}` at `p = 2`: `f(X) = X + X⁴/2 + ⋯`, so the coefficient of `X²` is `0` and of `X⁴` is
`1/2`: only `s₂` is nonzero. -/
theorem coeff_hazewinkelLogTheta_two :
    PowerSeries.coeff 2 (hazewinkelLogTheta 2 2) = 0 ∧
      PowerSeries.coeff 4 (hazewinkelLogTheta 2 2) = 1 / 2 := by
  have b0 : Nat.succPNat 0 ≠ 2 := by decide
  have b1 : Nat.succPNat 1 = 2 := rfl
  simp [hazewinkelLogTheta, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, PowerSeries.coeff_X,
    b0, b1]

open Finsupp in
/-- The antidiagonal of the multi-index of `XY`. -/
theorem antidiagonal_XY :
    Finset.antidiagonal (single 0 1 + single 1 1 : Fin 2 →₀ ℕ) =
      {(0, single 0 1 + single 1 1), (single 0 1, single 1 1), (single 1 1, single 0 1),
        (single 0 1 + single 1 1, 0)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  simp
  omega

open Finsupp in
/-- The `XY` coefficient of `G²` for `G` without constant term is `2 G_X G_Y`. -/
theorem coeff_XY_sq {K : Type*} [CommRing K] (G : MvPowerSeries (Fin 2) K)
    (hG : MvPowerSeries.constantCoeff G = 0) :
    MvPowerSeries.coeff (single 0 1 + single 1 1) (G ^ 2) =
      2 * MvPowerSeries.coeff (single 0 1) G * MvPowerSeries.coeff (single 1 1) G := by
  rw [pow_two, MvPowerSeries.coeff_mul, antidiagonal_XY]
  rw [Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_pair (by simp [Finsupp.ext_iff, Fin.forall_fin_two])]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
  ring

open Finsupp in
/-- The `XY` coefficient of `f(G)` for `G(X, Y)` without constant term is
`f₁ G_{XY} + 2 f₂ G_X G_Y`. -/
theorem coeff_XY_subst {K : Type*} [CommRing K] (f : PowerSeries K)
    (G : MvPowerSeries (Fin 2) K) (hG : MvPowerSeries.constantCoeff G = 0) :
    MvPowerSeries.coeff (single 0 1 + single 1 1) (f.subst G) =
      PowerSeries.coeff 1 f * MvPowerSeries.coeff (single 0 1 + single 1 1) G +
        PowerSeries.coeff 2 f *
          (2 * MvPowerSeries.coeff (single 0 1) G * MvPowerSeries.coeff (single 1 1) G) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset (s := {1, 2}), Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2),
    pow_one, coeff_XY_sq G hG, smul_eq_mul, smul_eq_mul]
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  by_contra hne
  apply hd
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 0 := by omega
    simp [MvPowerSeries.coeff_one, Finsupp.ext_iff, Fin.forall_fin_two]
  · rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hG)
    have : (single 0 1 + single 1 1 : Fin 2 →₀ ℕ).degree = 2 := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    rw [this]
    exact_mod_cast h

open Finsupp in
/-- `f(X)` and `f(Y)` have no `XY` term. -/
theorem coeff_XY_subst_X {K : Type*} [CommRing K] (f : PowerSeries K) (i : Fin 2) :
    MvPowerSeries.coeff (single 0 1 + single 1 1)
      (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)) = 0 := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
  fin_cases i <;> simp [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply]

open Finsupp in
/-- If `f(F(X, Y)) = f(X) + f(Y)` over `K` for a law `F` over `A` (mapped along
`φ : A → K`), then the degree-2 part reads `f₁ φ(F_{XY}) + 2 f₂ = 0`. -/
theorem coeff_XY_of_subst_eq {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (F : FormalGroup A) (f : PowerSeries K)
    (hf : f.subst (F.map φ).toPowerSeries = f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) +
      f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) :
    PowerSeries.coeff 1 f * φ (MvPowerSeries.coeff (single 0 1 + single 1 1) F.toPowerSeries) +
      2 * PowerSeries.coeff 2 f = 0 := by
  have hs := congrArg (MvPowerSeries.coeff (single 0 1 + single 1 1)) hf
  rw [map_add, coeff_XY_subst_X, coeff_XY_subst_X, _root_.add_zero,
    coeff_XY_subst _ _ (FormalGroup.zero_constantCoeff _), _root_.FormalGroup.lin_coeff_X,
    _root_.FormalGroup.lin_coeff_Y, _root_.FormalGroup.map_toPowerSeries,
    MvPowerSeries.coeff_map] at hs
  linear_combination hs

/-- `f_S` has linear coefficient `1`. -/
theorem coeff_one_hazewinkelLogS (p : ℕ) [Fact p.Prime] :
    PowerSeries.coeff 1 (hazewinkelLogS p) = 1 := by
  simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, (Fact.out : p.Prime).ne_one]

/-- `f_{θ_n}` has linear coefficient `1`. -/
theorem coeff_one_hazewinkelLogTheta (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    PowerSeries.coeff 1 (hazewinkelLogTheta p n) = 1 := by
  simp [hazewinkelLogTheta, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, PowerSeries.coeff_X, (Fact.out : p.Prime).ne_one]

namespace FGL

/-- `F_S` is the law over `ℤ[S]` with logarithm `f_S` over `ℚ[S]`, once one exists. -/
theorem hazewinkelS_spec (p : ℕ) [Fact p.Prime]
    (h : ∃ F : FGL (MvPolynomial {n : ℕ // 2 ≤ n} ℤ), (hazewinkelLogS p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogS p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogS p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    (hazewinkelLogS p).subst
        ((hazewinkelS p).toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogS p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogS p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) :=
  Classical.epsilon_spec h

/-- `F_{θ_n}` is the law over `ℤ` with logarithm `f_{θ_n}` over `ℚ`, once one exists. -/
theorem hazewinkelTheta_spec (p : ℕ) [Fact p.Prime] (n : ℕ+)
    (h : ∃ F : FGL ℤ, (hazewinkelLogTheta p n).subst
        (F.toFormalGroup.map (Int.castRingHom ℚ)).toPowerSeries =
      (hazewinkelLogTheta p n).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) +
        (hazewinkelLogTheta p n).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) :
    (hazewinkelLogTheta p n).subst
        ((hazewinkelTheta p n).toFormalGroup.map (Int.castRingHom ℚ)).toPowerSeries =
      (hazewinkelLogTheta p n).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) +
        (hazewinkelLogTheta p n).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) :=
  Classical.epsilon_spec h

/-- (3.1.8) at `p = 2`, given that a law with logarithm `f_S` exists: the `XY` coefficient of
`F_S` is `-S₂`, i.e. `F_S ≡ X + Y + S₂ v(2)⁻¹ B₂ = X + Y - S₂ XY` in degree 2 (`v(2) = 2`). -/
theorem coeff_XY_hazewinkelS_two
    (h : ∃ F : FGL (MvPolynomial {n : ℕ // 2 ≤ n} ℤ), (hazewinkelLogS 2).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogS 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogS 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (hazewinkelS 2).toFormalGroup.toPowerSeries = -MvPolynomial.X ⟨2, le_rfl⟩ := by
  have h2 : ∃ a ≤ 2, 2 ^ a = 2 := ⟨1, by norm_num, rfl⟩
  have hc : (MvPolynomial.C (1 / 2) : MvPolynomial {n : ℕ // 2 ≤ n} ℚ) * 2 = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
  have hs := coeff_XY_of_subst_eq _ _ _ (hazewinkelS_spec 2 h)
  rw [coeff_one_hazewinkelLogS, show PowerSeries.coeff 2 (hazewinkelLogS 2) =
      MvPolynomial.C (1 / 2) * MvPolynomial.X ⟨2, le_rfl⟩ by
    simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, h2]] at hs
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_neg, MvPolynomial.map_X]
  linear_combination hs - MvPolynomial.X ⟨2, le_rfl⟩ * hc

/-- (3.1.8) at `p = 3`, given that a law with logarithm `f_S` exists: the `XY` coefficient of
`F_S` is `-2 S₂`, i.e. `F_S ≡ X + Y + S₂ B₂ = X + Y - 2 S₂ XY` in degree 2 (`v(2) = 1`). -/
theorem coeff_XY_hazewinkelS_three
    (h : ∃ F : FGL (MvPolynomial {n : ℕ // 2 ≤ n} ℤ), (hazewinkelLogS 3).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogS 3).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogS 3).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (hazewinkelS 3).toFormalGroup.toPowerSeries = -2 * MvPolynomial.X ⟨2, le_rfl⟩ := by
  have h2 : ¬ ∃ a ≤ 2, 3 ^ a = 2 := by
    rintro ⟨a, ha, h⟩
    interval_cases a <;> norm_num at h
  have hs := coeff_XY_of_subst_eq _ _ _ (hazewinkelS_spec 3 h)
  rw [coeff_one_hazewinkelLogS, show PowerSeries.coeff 2 (hazewinkelLogS 3) =
      MvPolynomial.X ⟨2, le_rfl⟩ by
    simp [hazewinkelLogS, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, h2]] at hs
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_mul, map_neg, map_ofNat, MvPolynomial.map_X]
  linear_combination hs

/-- `F_{θ₁}` at `p = 2`, given that a law with logarithm `f_{θ₁}` exists: the `XY` coefficient is
`-1` (`f = X + X²/2 + ⋯`, so `F ≡ X + Y - XY` in degree 2). -/
theorem coeff_XY_hazewinkelTheta_two_one
    (h : ∃ F : FGL ℤ, (hazewinkelLogTheta 2 1).subst
        (F.toFormalGroup.map (Int.castRingHom ℚ)).toPowerSeries =
      (hazewinkelLogTheta 2 1).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) +
        (hazewinkelLogTheta 2 1).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (hazewinkelTheta 2 1).toFormalGroup.toPowerSeries = -1 := by
  have hs := coeff_XY_of_subst_eq _ _ _ (hazewinkelTheta_spec 2 1 h)
  rw [coeff_one_hazewinkelLogTheta, coeff_hazewinkelLogTheta_one.1] at hs
  exact_mod_cast (by linear_combination hs :
    ((MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (hazewinkelTheta 2 1).toFormalGroup.toPowerSeries : ℤ) : ℚ) = -1)

/-- `F_{θ₂}` at `p = 2`, given that a law with logarithm `f_{θ₂}` exists: the `XY` coefficient is
`0` (`f = X + X⁴/2 + ⋯` has no `X²` term), which separates `F_{θ₂}` from `F_{θ₁}`. -/
theorem coeff_XY_hazewinkelTheta_two_two
    (h : ∃ F : FGL ℤ, (hazewinkelLogTheta 2 2).subst
        (F.toFormalGroup.map (Int.castRingHom ℚ)).toPowerSeries =
      (hazewinkelLogTheta 2 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) +
        (hazewinkelLogTheta 2 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (hazewinkelTheta 2 2).toFormalGroup.toPowerSeries = 0 := by
  have hs := coeff_XY_of_subst_eq _ _ _ (hazewinkelTheta_spec 2 2 h)
  rw [coeff_one_hazewinkelLogTheta, coeff_hazewinkelLogTheta_two.1] at hs
  exact_mod_cast (by linear_combination hs :
    ((MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (hazewinkelTheta 2 2).toFormalGroup.toPowerSeries : ℤ) : ℚ) = 0)

end FGL

end FormalGroup

namespace FunctionalEquationData

/-- The functional-equation data of `f_{θ_n}(X) = X + p⁻¹ f_{θ_n}(X^{p^n})`: `ℤ ⊂ ℚ`, `σ = id`,
`q = p`, `𝔞 = pℤ`, `sₙ = p⁻¹`, `sᵢ = 0` for `i ≠ n`. The Frobenius condition (2.1.2) is Fermat's
little theorem `a ^ p ≡ a mod p`.
See more: Hazewinkel, Formal Groups and Applications, §2.1 (Example 2.1.5) and §3.2.
Catalogue: ht-def-functional-equation-ingredients. -/
def thetaDataFamily_prepWitness (p : ℕ) (hp : p.Prime) (n : ℕ+) :
    FunctionalEquationData ℤ ℚ where
  injective := Int.cast_injective
  σ := RingHom.id ℚ
  p := p
  p_prime := hp
  q := p
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  𝔞 := Ideal.span {(p : ℤ)}
  s := fun i ↦ if i = n then (p : ℚ)⁻¹ else 0
  frobenius := fun a ↦ ⟨a - a ^ p,
    Ideal.mem_span_singleton.2 (Int.ModEq.pow_prime_eq_self hp a).dvd, by
      simp only [algebraMap_int_eq, eq_intCast, RingHom.id_apply, Int.cast_add, Int.cast_sub,
        Int.cast_pow]
      ring⟩
  p_mem := Ideal.subset_span (by simp)
  s_mul_mem := fun i a ha ↦ by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    split_ifs
    · refine RingHom.mem_range.2 ⟨k, ?_⟩
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_natCast]
      field_simp
    · exact RingHom.mem_range.2 ⟨0, by simp⟩
  σ_mul_mem := fun _ _ h ↦ h

/-- Inhabitant: the data of `f_{θ_2}` at the prime `3`: `ℤ ⊂ ℚ`, `σ = id`, `q = 3`, `𝔞 = 3ℤ`,
`s₂ = 1/3`, `sᵢ = 0` for `i ≠ 2`.
See more: Hazewinkel, Formal Groups and Applications, §2.1 (Example 2.1.5) and §3.2.
Catalogue: ht-def-functional-equation-ingredients. -/
def thetaData32_prepWitness : FunctionalEquationData ℤ ℚ :=
  thetaDataFamily_prepWitness 3 Nat.prime_three 2

/-- The inhabitant is not degenerate: `q = 3`, `𝔞 = 3ℤ ≠ ℤ`, `s₂ = 1/3 ∉ ℤ`, `s₁ = 0`.
Catalogue: ht-def-functional-equation-ingredients. -/
theorem thetaData32_prepWitness_spec : thetaData32_prepWitness.q = 3 ∧
    thetaData32_prepWitness.𝔞 = Ideal.span {3} ∧ thetaData32_prepWitness.𝔞 ≠ ⊤ ∧
    thetaData32_prepWitness.s 2 = 1 / 3 ∧ thetaData32_prepWitness.s 1 = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · change Ideal.span {((3 : ℕ) : ℤ)} ≠ ⊤
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega
  · simp [thetaData32_prepWitness, thetaDataFamily_prepWitness]
  · simp [thetaData32_prepWitness, thetaDataFamily_prepWitness]

end FunctionalEquationData

namespace MvPowerSeries

/-- The substitution `X ↦ X^{q^i}` is entrywise, so `sᵢ σ^i(d_{m/q^i})` enters `d_m` only when
`q^i` divides EVERY exponent of `m`: for `n = 2`, `q = 2`, `σ = id`, all `sᵢ = 1`,
`g = (X₁, X₂)`, the coefficient of `X₁² X₂` in the first entry of `f_g` is `0` (the reading
⸢some exponent divisible⸣ would give `s₁ σ(d_{X₁})₁ = 1`).
Catalogue: ht-con-functional-equation-lemma-construction. -/
theorem functionalEquationSeries_entrywise_dvd :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1) (functionalEquationSeries (RingHom.id ℚ) 2
      one_lt_two (fun _ ↦ 1) (fun j ↦ (X j : MvPowerSeries (Fin 2) ℚ)) 0) = 0 := by
  have hd : (Finsupp.single 0 2 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).degree = 3 := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  simp only [functionalEquationSeries, coeff_apply, hd]
  simp [functionalEquationSeries.go, Fin.forall_fin_two, Finsupp.single_apply, coeff_X,
    Finsupp.ext_iff]

end MvPowerSeries

namespace PowerSeries

/-- Agreement for the Frobenius twist `g^{(i)}(X) = σ^i_* g(X)`: for `σ` of Frobenius type
`b(W₁, W₂, …) ↦ b(W₁^p, W₂^p, …)` on `R[W]`, `PowerSeries.map (σ ^ i) g` is the series whose
coefficients are those of `g` with every `W_j` replaced by `W_j^{p^i}`.
Catalogue: ht-not-frobenius-twist-notation-g-i-x-for-a-frobenius-type-ring-hom. -/
theorem map_frobenius_pow_agreement {ι R : Type*} [CommRing R] (p i : ℕ)
    (g : PowerSeries (MvPolynomial ι R)) :
    map ((MvPolynomial.expand p).toRingHom ^ i) g =
      mk fun n ↦ MvPolynomial.bind₁ (fun j ↦ MvPolynomial.X j ^ p ^ i) (coeff n g) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, coeff_mk]
  change _ = MvPolynomial.expand (p ^ i) (coeff n g)
  generalize coeff n g = c
  induction i generalizing c with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih, pow_succ,
      MvPolynomial.expand_mul]
    rfl

end PowerSeries

