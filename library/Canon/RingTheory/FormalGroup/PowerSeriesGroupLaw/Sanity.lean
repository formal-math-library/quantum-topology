/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/FormalGroup/Basic.lean
  Copyright (c) 2026 Wenrong Zou. Authors: Wenrong Zou
-/
import Canon.RingTheory.FormalGroup.PowerSeriesGroupLaw
import Canon.RingTheory.FormalGroup.OneDimensional.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace FormalGroup.PowerSeriesGroupLawSanity

open FormalGroup MvPowerSeries

/-- `1 ∈ ℤ[[X]]` is the sequence with `a₀ = 1` and `aᵢ = 0` for `i > 0`. -/
theorem powerSeries_coeff_one_int (n : ℕ) :
    PowerSeries.coeff n (1 : PowerSeries ℤ) = if n = 0 then 1 else 0 :=
  PowerSeries.coeff_one n

section MaximalIdeal

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B]

/-- For `F(X, Y) = X + Y`, `(m_B, +_F)` is `m_B` under ordinary addition. -/
theorem maximalIdealPoint_additive_add [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
    [Fact (IsAdic (IsLocalRing.maximalIdeal B))]
    (x y : (𝔾ₐ : FormalGroup A).MaximalIdealPoint B) : (x + y).val = x.val + y.val := by
  have e : ((𝔾ₐ : FormalGroup A).map (algebraMap A B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) B) :
        MvPowerSeries (Fin 2) B) := by simp
  change FormalGroup.evalAdd _ x.val y.val = _
  rw [FormalGroup.evalAdd, e, MvPowerSeries.eval₂_coe]
  simp

/-- With a law other than `X + Y`: for `F(X, Y) = X + Y + XY` (`𝔾ₘ`), `x +_F y = x + y + xy`
on `(m_B, +_F)`. -/
theorem maximalIdealPoint_multiplicative_add [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
    [Fact (IsAdic (IsLocalRing.maximalIdeal B))]
    (x y : (𝔾ₘ : FormalGroup A).MaximalIdealPoint B) :
    (x + y).val = x.val + y.val + x.val * y.val :=
  FormalGroup.Sanity.evalAdd_multiplicative x.val y.val

omit [Algebra A B] in
/-- Non-instance: `1 ∈ B` is not a point of `(m_B, +_F)`: the carrier is the maximal ideal, not
all of `B`. -/
theorem maximalIdealPoint_val_ne_one (F : FormalGroup A) (x : F.MaximalIdealPoint B) :
    x.val ≠ 1 := fun h ↦
  (IsLocalRing.mem_maximalIdeal _).mp x.mem (by rw [h]; exact isUnit_one)

/-- Degenerate case: over a field `k` the maximal ideal is `0`, so every point of `(m_k, +_F)` is
`0`. -/
theorem maximalIdealPoint_field_val_eq_zero {k : Type*} [Field k] [Algebra A k]
    (F : FormalGroup A) (x : F.MaximalIdealPoint k) : x.val = 0 := by
  by_contra h
  exact (IsLocalRing.mem_maximalIdeal _).mp x.mem (isUnit_iff_ne_zero.mpr h)

/-- Characterisation, easiest instance: along an injective local homomorphism (e.g. `𝒪[K] → 𝒪[L]`)
the map `(m_B, +_F) → (m_C, +_F)` is injective (`(m_K, +_F) ↪ (m_L, +_F)`). -/
theorem maximalIdealPoint_map_injective {C : Type*} [CommRing C] [IsLocalRing C] [Algebra A C]
    (F : FormalGroup A) (φ : B →ₐ[A] C) [IsLocalHom φ] (hφ : Function.Injective φ) :
    Function.Injective (MaximalIdealPoint.map F φ) := fun _ _ h ↦
  FormalGroup.IdealPoint.ext (hφ (congrArg FormalGroup.IdealPoint.val h))

end MaximalIdeal

section Logarithm

variable {R : Type*} [CommRing R]

/-- The formal group law `X + Y + cXY` over `R` (for `c = 1` it is `𝔾ₘ`). -/
@[simps]
def scaledMul (c : R) : FormalGroup R where
  toPowerSeries := X 0 + X 1 + C c * X 0 * X 1
  zero_constantCoeff := by simp
  lin_coeff_X := by
    simp [X, mul_assoc, monomial_mul_monomial, coeff_C_mul, coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  lin_coeff_Y := by
    simp [X, mul_assoc, monomial_mul_monomial, coeff_C_mul, coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  assoc := by
    obtain aux₁ := HasSubst.cons_subst_zero_left
      (f := X 0 + X 1 + C c * X 0 * X 1) (0 : Fin 3) 1 2 (by simp)
    obtain aux₂ := HasSubst.cons_subst_zero_right
      (f := X 0 + X 1 + C c * X 0 * X 1) (0 : Fin 3) 1 2 (by simp)
    simp_rw [subst_add aux₁, subst_mul aux₁, subst_X aux₁, subst_C, subst_add aux₂,
      subst_mul aux₂, subst_X aux₂]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, subst_add HasSubst.X_X, Fin.isValue,
      subst_X HasSubst.X_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      subst_mul HasSubst.X_X, subst_C]
    ring

instance (c : R) : (scaledMul c).IsComm where
  comm := by
    simp only [scaledMul_toPowerSeries, subst_add HasSubst.X_X, subst_mul HasSubst.X_X,
      subst_X HasSubst.X_X, subst_C, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-- Agreement: `X` is a logarithm of the additive law `X + Y`, over any `A`-algebra `K`. -/
theorem isLogarithm_X_additive {A : Type*} [CommRing A] (K : Type*) [CommRing K]
    [Algebra A K] : IsLogarithm ((𝔾ₐ : FormalGroup A).map (algebraMap A K)) PowerSeries.X := by
  refine ⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, ?_⟩
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      ((𝔾ₐ : FormalGroup A).map (algebraMap A K)).zero_constantCoeff),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0), PowerSeries.subst_X (PowerSeries.HasSubst.X 1)]
  simp

/-- Non-instance: `0` is not a logarithm of `X + Y` (the normalisation `log(T) = T + ⋯`). -/
theorem not_isLogarithm_zero :
    ¬ IsLogarithm ((𝔾ₐ : FormalGroup ℚ).map (algebraMap ℚ ℚ)) 0 := fun h ↦ by
  simpa using h.2.1

/-- Test, easiest instance (`a = 2`, `[2]_F(T) = F(T, T)`): every logarithm `ℓ` of `F` over an
`A`-algebra `K` (in particular over a `ℚ`-algebra) satisfies `ℓ(F(T, T)) = 2ℓ(T)`. -/
theorem isLogarithm_subst_X_X {A : Type*} [CommRing A] (K : Type*) [CommRing K] [Algebra A K]
    (F : FormalGroup A) (ℓ : PowerSeries K) (h : IsLogarithm (F.map (algebraMap A K)) ℓ) :
    ℓ.subst ((F.map (algebraMap A K)).toPowerSeries.subst ![PowerSeries.X, PowerSeries.X]) =
      2 * ℓ := by
  obtain ⟨-, -, hfe⟩ := h
  have hX : constantCoeff (PowerSeries.X : PowerSeries K) = 0 := PowerSeries.constantCoeff_X
  have hb : HasSubst (![PowerSeries.X, PowerSeries.X] : Fin 2 → PowerSeries K) :=
    hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s <;> simp [hX]
  have hF : PowerSeries.HasSubst (F.map (algebraMap A K)).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero (F.map _).zero_constantCoeff
  have e := congrArg (subst (![PowerSeries.X, PowerSeries.X] : Fin 2 → PowerSeries K)) hfe
  rw [subst_add hb, PowerSeries.subst_def, PowerSeries.subst_def, PowerSeries.subst_def,
    subst_comp_subst_apply hF.const hb, subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hb,
    subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hb] at e
  simp only [subst_X hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
  rw [← PowerSeries.subst_def, ← PowerSeries.subst_def, PowerSeries.X_subst] at e
  rw [e, two_mul]

open DualNumber

/-- `X + Y + 2εXY` over the dual numbers `ℚ[ε]`. -/
abbrev dualLaw : FormalGroup (DualNumber ℚ) := scaledMul (2 * ε)

/-- Test (the additive conjugation): over `ℚ[ε]`, `ℓ = X - εX²` satisfies
`ℓ(X + Y + 2εXY) = ℓ(X) + ℓ(Y)`, so it is a logarithm of `X + Y + 2εXY`. -/
theorem isLogarithm_dualLaw :
    IsLogarithm (dualLaw.map (algebraMap _ (DualNumber ℚ)))
      (PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) := by
  have hε : (C ε : MvPowerSeries (Fin 2) (DualNumber ℚ)) * C ε = 0 := by
    rw [← map_mul, eps_mul_eps, map_zero]
  have h2 : (C (2 * ε) : MvPowerSeries (Fin 2) (DualNumber ℚ)) = 2 * C ε := by
    rw [map_mul, map_ofNat]
  have hF : PowerSeries.HasSubst (dualLaw.map (algebraMap _ (DualNumber ℚ))).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero (dualLaw.map _).zero_constantCoeff
  refine ⟨by simp, by simp [PowerSeries.coeff_X_pow], ?_⟩
  rw [PowerSeries.subst_sub hF, PowerSeries.subst_mul hF, PowerSeries.subst_pow hF,
    PowerSeries.subst_X hF, PowerSeries.subst_C,
    PowerSeries.subst_sub (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_mul (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_C,
    PowerSeries.subst_sub (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_mul (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_pow (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_C]
  simp only [map_toPowerSeries, Algebra.algebraMap_self, map_id, RingHom.id_apply,
    scaledMul_toPowerSeries, h2]
  linear_combination (-4 * (X 0 + X 1) * X 0 * X 1 - 4 * C ε * X 0 ^ 2 * X 1 ^ 2) * hε

/-- Non-instance: `X` is not a logarithm of `X + Y + 2εXY` (a law other than `X + Y`). -/
theorem not_isLogarithm_X_dualLaw :
    ¬ IsLogarithm (dualLaw.map (algebraMap _ (DualNumber ℚ))) PowerSeries.X := by
  rintro ⟨-, -, h⟩
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (dualLaw.map (algebraMap _ (DualNumber ℚ))).zero_constantCoeff),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0), PowerSeries.subst_X (PowerSeries.HasSubst.X 1)]
    at h
  simp only [map_toPowerSeries, Algebra.algebraMap_self, map_id, RingHom.id_apply,
    scaledMul_toPowerSeries, add_eq_left] at h
  have h1 := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  rw [mul_assoc, coeff_C_mul, X_def, X_def, monomial_mul_monomial, coeff_monomial_same,
    map_zero, mul_one] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2
  have h3 : TrivSqZeroExt.fst (2 : DualNumber ℚ) = 2 := by
    simpa using TrivSqZeroExt.fst_natCast (R := ℚ) (M := ℚ) 2
  exact two_ne_zero (h3.symm.trans h2)

/-- Characterisation, easiest instance: the chosen logarithm of `X + Y + 2εXY` over `ℚ[ε]` is a
logarithm of it (one exists, `X - εX²`). -/
theorem isLogarithm_logarithmOver_dualLaw :
    IsLogarithm (dualLaw.map (algebraMap _ (DualNumber ℚ)))
      (FGL.logarithmOver (DualNumber ℚ) (⟨dualLaw⟩ : FGL (DualNumber ℚ))) :=
  Classical.epsilon_spec ⟨_, isLogarithm_dualLaw⟩

/-- Characterisation, easiest instance: the chosen logarithm of `X + Y + 2εXY` over `ℚ[ε]` is a
logarithm of it, hence is not `X` (it depends on the law). -/
theorem logarithmOver_dualLaw_ne_X :
    FGL.logarithmOver (DualNumber ℚ) (⟨dualLaw⟩ : FGL (DualNumber ℚ)) ≠ PowerSeries.X := by
  intro h
  have hl : IsLogarithm (dualLaw.map (algebraMap _ (DualNumber ℚ)))
      (FGL.logarithmOver (DualNumber ℚ) (⟨dualLaw⟩ : FGL (DualNumber ℚ))) :=
    Classical.epsilon_spec ⟨_, isLogarithm_dualLaw⟩
  rw [h] at hl
  exact not_isLogarithm_X_dualLaw hl

end Logarithm

end FormalGroup.PowerSeriesGroupLawSanity
