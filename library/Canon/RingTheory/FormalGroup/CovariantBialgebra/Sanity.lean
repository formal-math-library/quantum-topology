import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.HasseDeriv

noncomputable section

open MvPowerSeries TensorProduct

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Characterisation: `μ(Xᵢ) = Fᵢ(X, Y)` for every formal group law `F`.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
theorem contraComul_X (F : MvFormalGroup A n) (i : Fin n) : F.contraComul (X i) = F.toFun i :=
  substAlgHom_X _ i

/-- Degenerate case: the counit kills every `Xᵢ` and is the identity on constants.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
theorem contraCounit_X_C (i : Fin n) (a : A) :
    contraCounit (X i : MvPowerSeries (Fin n) A) = 0 ∧
      contraCounit (C a : MvPowerSeries (Fin n) A) = a := by
  simp [contraCounit]

/-- The additive law evaluates as `G_a(a, b) = a + b`. -/
theorem subst₂_additive {τ : Type*} (a b : Fin n → MvPowerSeries τ A) :
    subst₂ (additive A n).toFun a b = a + b := by
  funext i
  have e : (additive A n).toFun i = ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) :
      MvPolynomial (Fin 2 × Fin n) A) : MvPowerSeries (Fin 2 × Fin n) A) := by
    show X (0, i) + X (1, i) = _
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp

/-- The formal inverse of `G_a^n` is `-X`. -/
theorem additive_inverse : (additive A n).inverse = -X := by
  have hX : (additive A n).IsInverse (-X) := by
    unfold MvFormalGroup.IsInverse
    exact ⟨fun i ↦ by simp, by rw [subst₂_additive]; exact add_neg_cancel _⟩
  obtain ⟨-, h2⟩ := Classical.epsilon_spec (p := (additive A n).IsInverse) ⟨_, hX⟩
  rw [subst₂_additive] at h2
  exact (neg_eq_of_add_eq_zero_right h2).symm

/-- The coinverse of `R(G_a^n)` is `Xᵢ ↦ -Xᵢ`.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
theorem contraAntipode_additive_X (i : Fin n) : (additive A n).contraAntipode (X i) = -X i := by
  have h := subst_X (R := A) (hasSubst_of_constantCoeff_zero
    (a := (-X : Fin n → MvPowerSeries (Fin n) A)) fun j ↦ by simp) i
  rw [contraAntipode, additive_inverse]
  exact h

/-- Characterisation: `Z_d` is the functional dual to `X^d`, `⟨Z_d, f⟩ = coeff_d f`.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem pairing_dualMonomial {F : MvFormalGroup A n} (d : Fin n →₀ ℕ)
    (f : MvPowerSeries (Fin n) A) :
    CovariantBialgebra.pairing (CovariantBialgebra.dualMonomial (F := F) d) f = coeff d f := by
  show (Finsupp.linearCombination A (fun d ↦ coeff d) :
    ((Fin n →₀ ℕ) →₀ A) →ₗ[A] MvPowerSeries (Fin n) A →ₗ[A] A) (Finsupp.single d 1) f = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `U(G_a)` is the divided power algebra, `Z₁ · Z₁ = 2 Z₂` (its `Z₂`-coefficient is `2`).
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem additive_dualMonomial_mul :
    (show (Fin 1 →₀ ℕ) →₀ ℤ from
      (CovariantBialgebra.dualMonomial (F := additive ℤ 1) (Finsupp.single 0 1) *
        CovariantBialgebra.dualMonomial (Finsupp.single 0 1))) (Finsupp.single 0 2) = 2 := by
  have hm : (Finsupp.equivFunOnFinite.symm fun p : Fin 2 × Fin 1 ↦
      ![Finsupp.single (0 : Fin 1) 1, Finsupp.single 0 1] p.1 p.2) =
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1 := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  show (Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) 1) (1 : ℤ)) fun d a ↦
      Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) 1) (1 : ℤ)) fun e b ↦
        ((a * b) • coeffSubstDual (additive ℤ 1).toFun _
          (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2) : (Fin 1 →₀ ℕ) →₀ ℤ))
      (Finsupp.single 0 2) = 2
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp),
    one_mul, one_smul, coeffSubstDual, Finsupp.ofSupportFinite_coe]
  show coeff _ ((Finsupp.single (0 : Fin 1) 2).prod fun i e ↦ (additive ℤ 1).toFun i ^ e) = 2
  rw [hm, Finsupp.prod_single_index (h := fun i e ↦ (additive ℤ 1).toFun i ^ e) (pow_zero _)]
  have e : (additive ℤ 1).toFun 0 ^ 2 = X (0, 0) ^ 2 + X (1, 0) ^ 2 +
      (X (0, 0) * X (1, 0) + X (0, 0) * X (1, 0)) := by
    show (X (0, 0) + X (1, 0)) ^ 2 = _
    ring
  have hXX : (X (0, 0) * X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) ℤ) =
      monomial (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have h0 : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1 ≠
      Finsupp.single (0, 0) 2 := fun h ↦ by simpa using congrArg (· (0, 0)) h
  have h1 : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1 ≠
      Finsupp.single (1, 0) 2 := fun h ↦ by simpa using congrArg (· (1, 0)) h
  rw [e, map_add, map_add, map_add, coeff_X_pow, coeff_X_pow, if_neg h0, if_neg h1, hXX,
    coeff_monomial_same]
  norm_num

/-- Characterisation: `Z_{eᵢ}` (dual to `Xᵢ`) is primitive,
`Δ Z_{eᵢ} = Z_{eᵢ} ⊗ Z_0 + Z_0 ⊗ Z_{eᵢ}`.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem comul_dualMonomial_single {F : MvFormalGroup A n} (i : Fin n) :
    CoalgebraStruct.comul (R := A)
        (CovariantBialgebra.dualMonomial (F := F) (Finsupp.single i 1)) =
      CovariantBialgebra.dualMonomial (Finsupp.single i 1) ⊗ₜ CovariantBialgebra.dualMonomial 0 +
      CovariantBialgebra.dualMonomial 0 ⊗ₜ
        CovariantBialgebra.dualMonomial (Finsupp.single i 1) := by
  have hA : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  show (Finsupp.linearCombination A _ : ((Fin n →₀ ℕ) →₀ A) →ₗ[A] _) (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.antidiagonal_single, Finset.sum_map, hA,
    Finset.sum_pair (by decide)]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Finsupp.single_zero]
  exact add_comm _ _

/-- The antipode of `U(G_a)` (dual of `Xᵢ ↦ -Xᵢ`) sends `Z₁` to `-Z₁`.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem antipode_additive_dualMonomial_single :
    CovariantBialgebra.antipode
        (CovariantBialgebra.dualMonomial (F := additive ℤ 1) (Finsupp.single 0 1)) =
      -CovariantBialgebra.dualMonomial (Finsupp.single 0 1) := by
  have h : ∀ i, constantCoeff ((additive ℤ 1).inverse i) = 0 := fun i ↦ by
    rw [additive_inverse, Pi.neg_apply, map_neg, constantCoeff_X, neg_zero]
  have e : (CovariantBialgebra.antipode : (additive ℤ 1).CovariantBialgebra →ₗ[ℤ] _) =
      Finsupp.linearCombination ℤ (coeffSubstDual (additive ℤ 1).inverse h) := dif_pos h
  refine (LinearMap.congr_fun e _).trans ?_
  show (Finsupp.linearCombination ℤ (coeffSubstDual (additive ℤ 1).inverse h) :
      ((Fin 1 →₀ ℕ) →₀ ℤ) →ₗ[ℤ] (Fin 1 →₀ ℕ) →₀ ℤ)
      (Finsupp.single (Finsupp.single 0 1) 1) = -Finsupp.single (Finsupp.single 0 1) 1
  rw [Finsupp.linearCombination_single, one_smul]
  ext k
  obtain ⟨m, rfl⟩ : ∃ m, Finsupp.single 0 m = k := ⟨k 0, (Finsupp.unique_single k).symm⟩
  rw [coeffSubstDual, Finsupp.ofSupportFinite_coe, additive_inverse,
    Finsupp.prod_single_index (by rw [pow_zero]), Pi.neg_apply, neg_pow,
    show (-1 : MvPowerSeries (Fin 1) ℤ) ^ m = C ((-1) ^ m) by rw [map_pow, map_neg, map_one],
    coeff_C_mul, coeff_X_pow, Finsupp.neg_apply, Finsupp.single_apply]
  split_ifs with hm
  · obtain rfl := (Finsupp.single_injective 0 hm).symm
    rw [pow_one, mul_one]
  · rw [mul_zero, neg_zero]

/-- Degenerate case: in dimension `0`, `U(F) = A`: every `u` is `ε(u) · 1`.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem covariantBialgebra_dim_zero {F : MvFormalGroup A 0} (u : F.CovariantBialgebra) :
    u = CoalgebraStruct.counit (R := A) u • (1 : F.CovariantBialgebra) :=
  (Finsupp.unique_single (u : (Fin 0 →₀ ℕ) →₀ A)).trans (Finsupp.smul_single_one _ _).symm

/-- Characterisation: `φ₀ = Z_0 = 1`, the unit of `U(F)` (the condition `γ(0) = 0`).
Catalogue: ht-def-curve-in-a-formal-group-law-2. -/
theorem Curve.covariantCoeff_zero {F : MvFormalGroup A n} (γ : F.Curve) :
    γ.covariantCoeff 0 = (CovariantBialgebra.dualMonomial 0 : F.CovariantBialgebra) := by
  show (_ : (Fin n →₀ ℕ) →₀ A) = _
  ext k
  simp only [Curve.covariantCoeff, coeffSubstDual, CovariantBialgebra.dualMonomial,
    Finsupp.ofSupportFinite_coe, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  by_cases hk : k = 0
  · subst hk
    simp
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hk
    rw [Finsupp.single_apply, if_neg (Ne.symm hk), Finsupp.prod, map_prod]
    have h0 : MvPowerSeries.constantCoeff (γ.toFun i : MvPowerSeries Unit A) = 0 :=
      γ.constantCoeff_eq_zero i
    exact Finset.prod_eq_zero hi (by rw [map_pow, h0, zero_pow (Finsupp.mem_support_iff.mp hi)])

/-- Characterisation: `⟨φ₁, Xⱼ⟩` is the linear coefficient of `γⱼ(t)`.
Catalogue: ht-def-curve-in-a-formal-group-law-2. -/
theorem Curve.covariantCoeff_one_single {F : MvFormalGroup A n} (γ : F.Curve) (j : Fin n) :
    (show (Fin n →₀ ℕ) →₀ A from γ.covariantCoeff 1) (Finsupp.single j 1) =
      PowerSeries.coeff 1 (γ.toFun j) := by
  show coeff (Finsupp.single () 1) ((Finsupp.single j 1).prod fun i e ↦ γ.toFun i ^ e) = _
  rw [Finsupp.prod_single_index (h := fun i e ↦ γ.toFun i ^ e) (pow_zero _), pow_one]
  rfl

end MvFormalGroup

section DPS

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The Hasse derivatives `D⁽ᵏ⁾` on `R[X]` form a divided power sequence.
Catalogue: ht-def-divided-power-sequence. -/
theorem hasseDeriv_dividedPowerSequence (R : Type*) [CommRing R] :
    ∃ D : DividedPowerSequence R (Polynomial R), ∀ k, D.toFun k = Polynomial.hasseDeriv k :=
  ⟨⟨Polynomial.hasseDeriv, Polynomial.hasseDeriv_zero, fun k f g ↦ Polynomial.hasseDeriv_mul k f g⟩,
    fun _ ↦ rfl⟩

/-- Characterisation: `∂₁` of a divided power sequence is a derivation.
Catalogue: ht-def-divided-power-sequence. -/
theorem DividedPowerSequence.toFun_one_mul (D : DividedPowerSequence A B) (x y : B) :
    D.toFun 1 (x * y) = x * D.toFun 1 y + D.toFun 1 x * y := by
  have hA : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  rw [D.map_mul, hA, Finset.sum_pair (by decide), D.toFun_zero, LinearMap.id_apply,
    LinearMap.id_apply]

/-- Non-instance: on a nonzero algebra, `∂₀` of a divided power sequence is never `0`.
Catalogue: ht-def-divided-power-sequence. -/
theorem DividedPowerSequence.toFun_zero_ne_zero [Nontrivial B] (D : DividedPowerSequence A B) :
    D.toFun 0 ≠ 0 := fun h ↦ by
  simpa using congrArg (fun f : B →ₗ[A] B ↦ f 1) (D.toFun_zero.symm.trans h)

/-- Degenerate case: the identity `1 = id` of `End_A(B)⟦t⟧` lies in `H_A(B)`.
Catalogue: ht-con-the-group-h-a-b-of-divided-power-sequences-exponential-of-a. -/
theorem DividedPowerSequence.one_mem_seriesSet :
    (1 : PowerSeries (Module.End A B)) ∈ DividedPowerSequence.seriesSet A B := by
  refine ⟨⟨fun k ↦ if k = 0 then LinearMap.id else 0, by simp, fun k x y ↦ ?_⟩, ?_⟩
  · rcases k with _ | k
    · simp
    · rw [if_neg k.succ_ne_zero, LinearMap.zero_apply, eq_comm]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 0
      · rw [if_neg (show p.2 ≠ 0 by omega), LinearMap.zero_apply, mul_zero]
      · rw [if_neg h1, LinearMap.zero_apply, zero_mul]
  · ext k : 1
    rw [DividedPowerSequence.toPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs <;> rfl

/-- Test (Taylor): for `∂₁ = d/dX` on `ℚ[X]`, the `t²`-coefficient of `exp(∂₁t)` sends `X²` to
the constant `(2!)⁻¹ · 2 = 1`, the `t²`-coefficient of `(X + t)²`.
Catalogue: ht-con-the-group-h-a-b-of-divided-power-sequences-exponential-of-a. -/
theorem expSeries_derivative_X_sq :
    (PowerSeries.coeff 2
      (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)).expSeries
      (Polynomial.X ^ 2)).eval 0 = 1 := by
  rw [Derivation.expSeries, PowerSeries.coeff_mk, LinearMap.smul_apply, sq, Module.End.mul_apply]
  norm_num [Polynomial.derivative_X_sq, Polynomial.derivative_C_mul_X, Polynomial.eval_smul]

end DPS

namespace NSymm

variable {R : Type*} [CommRing R]

/-- Characterisation: `Z₁` is primitive, `Δ Z₁ = Z₁ ⊗ 1 + 1 ⊗ Z₁`.
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
theorem comul_Z_one : comul (Z 1 : NSymm R) = Z 1 ⊗ₜ 1 + 1 ⊗ₜ Z 1 := by
  have h0 : (Z 0 : NSymm R) = 1 := dif_neg (lt_irrefl 0)
  conv_lhs => rw [show (Z 1 : NSymm R) = FreeAlgebra.ι R ⟨1, one_pos⟩ from dif_pos one_pos]
  show FreeAlgebra.lift R (fun k : ℕ+ ↦ ∑ p ∈ Finset.antidiagonal (k : ℕ),
    (Z p.1 : NSymm R) ⊗ₜ[R] (Z p.2 : NSymm R)) (FreeAlgebra.ι R ⟨1, one_pos⟩) = _
  erw [FreeAlgebra.lift_ι_apply]
  show ∑ p ∈ Finset.antidiagonal 1, (Z p.1 : NSymm R) ⊗ₜ[R] (Z p.2 : NSymm R) = _
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, h0]
  abel

/-- `Δ Z₂ = Z₂ ⊗ 1 + Z₁ ⊗ Z₁ + 1 ⊗ Z₂` (not primitive).
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
theorem comul_Z_two : comul (Z 2 : NSymm R) = Z 2 ⊗ₜ 1 + Z 1 ⊗ₜ Z 1 + 1 ⊗ₜ Z 2 := by
  have h0 : (Z 0 : NSymm R) = 1 := dif_neg (lt_irrefl 0)
  conv_lhs => rw [show (Z 2 : NSymm R) = FreeAlgebra.ι R ⟨2, two_pos⟩ from dif_pos two_pos]
  show FreeAlgebra.lift R (fun k : ℕ+ ↦ ∑ p ∈ Finset.antidiagonal (k : ℕ),
    (Z p.1 : NSymm R) ⊗ₜ[R] (Z p.2 : NSymm R)) (FreeAlgebra.ι R ⟨2, two_pos⟩) = _
  erw [FreeAlgebra.lift_ι_apply]
  show ∑ p ∈ Finset.antidiagonal 2, (Z p.1 : NSymm R) ⊗ₜ[R] (Z p.2 : NSymm R) = _
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, h0]
  abel

/-- Degenerate case: the counit kills `Z₁`.
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
theorem counit_Z_one : counit (Z 1 : NSymm R) = 0 := by
  rw [show (Z 1 : NSymm R) = FreeAlgebra.ι R ⟨1, one_pos⟩ from dif_pos one_pos]
  show FreeAlgebra.lift R (fun _ : ℕ+ ↦ (0 : R)) (FreeAlgebra.ι R ⟨1, one_pos⟩) = 0
  erw [FreeAlgebra.lift_ι_apply]

end NSymm

namespace DividedPowerSequence

/-- The Hasse (divided) derivatives `∂ₖ = (k!)⁻¹ dᵏ/dXᵏ`, `∂ₖ Xᵐ = (m choose k) Xᵐ⁻ᵏ`, on `ℤ[X]`:
a divided power sequence over `ℤ` (`∂₀ = id`, `∂ₖ(fg) = Σ_{i+j=k} ∂ᵢf ∂ⱼg`), the one of the
derivation `∂₁ = d/dX`. Non-degenerate: `∂₁ X = 1`.
Catalogue: ht-def-divided-power-sequence. -/
def hasseDeriv_prepWitness : DividedPowerSequence ℤ (Polynomial ℤ) where
  toFun := Polynomial.hasseDeriv
  toFun_zero := Polynomial.hasseDeriv_zero
  map_mul k f g := Polynomial.hasseDeriv_mul k f g

/-- Non-degeneracy of `hasseDeriv_prepWitness`: `∂₁ X = 1`, so it is not concentrated in degree
`0`.
Catalogue: ht-def-divided-power-sequence. -/
theorem hasseDeriv_prepWitness_one_X :
    hasseDeriv_prepWitness.toFun 1 Polynomial.X = 1 := by
  simp [hasseDeriv_prepWitness, Polynomial.hasseDeriv_one]

end DividedPowerSequence

namespace MvFormalGroup

/-- Test (normalisation): in `U(G_a)` over `ℤ`, `Z₂` (dual to `X²`) has `Z₂`-coordinate `1`.
Catches the basis normalised dual to the divided monomials `X^d/d!` (`Z_d = d! · 1_d`), which
agrees on `Z₀`, `Z₁` but gives `2! = 2` here (and would make `U(G_a)` look polynomial).
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
theorem additive_dualMonomial_apply_two :
    (show (Fin 1 →₀ ℕ) →₀ ℤ from
      CovariantBialgebra.dualMonomial (F := additive ℤ 1) (Finsupp.single 0 2))
        (Finsupp.single 0 2) = 1 :=
  Finsupp.single_eq_same

end MvFormalGroup
