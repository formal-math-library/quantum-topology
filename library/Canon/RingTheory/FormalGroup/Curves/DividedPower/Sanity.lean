import Canon.RingTheory.FormalGroup.Curves.DividedPower

noncomputable section

open MvPowerSeries MvPowerSeries.WithPiTopology TensorProduct

namespace MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Splitting an exponent into its `X`- and `Y`-parts and reassembling it is the
identity. -/
theorem prodExp_split (m : Fin 2 × Fin n →₀ ℕ) :
    prodExp (Finsupp.equivFunOnFinite.symm fun i ↦ m (0, i))
      (Finsupp.equivFunOnFinite.symm fun i ↦ m (1, i)) = m := by
  ext ⟨i, j⟩
  fin_cases i <;>
    simp only [prodExp, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

/-- `X^d Y^e = 1` only for `d = e = 0`. -/
theorem prodExp_eq_zero (d e : Fin n →₀ ℕ) : prodExp d e = 0 ↔ d = 0 ∧ e = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hd, he⟩ ↦ ?_⟩
  · ext i
    simpa only [Finsupp.coe_zero, Pi.zero_apply, prodExp, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero] using
      congrArg (· (0, i)) h
  · ext i
    simpa only [Finsupp.coe_zero, Pi.zero_apply, prodExp, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using congrArg (· (1, i)) h
  · subst hd he; ext ⟨i, j⟩
    fin_cases i <;>
      simp only [prodExp, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Finsupp.coe_zero, Pi.zero_apply]

/-- `1 ⊗̂ id = id`. -/
theorem completedLTensor_id (f : MvPowerSeries (Fin 2 × Fin n) A) :
    completedLTensor LinearMap.id f = f := by
  ext m
  exact congrArg (fun e ↦ coeff e f) (prodExp_split m)

/-- The coefficient of `X^0` in `1 ∈ A⟦X, Y⟧` is `1 ∈ A⟦Y⟧`, that of `X^d`, `d ≠ 0`, is
`0`. -/
theorem coeffLeft_one (d : Fin n →₀ ℕ) :
    coeffLeft d (1 : MvPowerSeries (Fin 2 × Fin n) A) = if d = 0 then 1 else 0 := by
  ext e
  change coeff (prodExp d e) (1 : MvPowerSeries (Fin 2 × Fin n) A) = _
  classical
  split_ifs with hd <;>
    simp only [coeff_one, prodExp_eq_zero, hd, true_and, false_and, ↓reduceIte, coeff_zero]

end MvPowerSeries

namespace MvFormalGroup

variable {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A] {n : ℕ}

/-- The identity of `R(F)` is left invariant, for every formal group law `F` (it is `ρ(1)`). -/
theorem isLeftInvariant_id (F : MvFormalGroup A n) :
    F.IsLeftInvariant (ContinuousLinearMap.id A _) := fun f ↦ by
  rw [ContinuousLinearMap.coe_id, completedLTensor_id]
  rfl

/-- Multiplication by `X` on `A⟦X⟧`, a continuous `A`-linear endomorphism. -/
def mulX {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R :=
  ⟨LinearMap.mulLeft R (X 0), by exact continuous_const.mul continuous_id⟩

/-- `1 ⊗̂ σ` acts on the second factor: for `σ = X·` on `A⟦X⟧`, `(1 ⊗̂ σ)(1) = Y`, so the
coefficient of `Y` is `1` and that of `X` is `0`. -/
theorem completedLTensor_mulX_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    coeff (Finsupp.single (1, 0) 1) (completedLTensor
        (mulX : MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R).toLinearMap 1) = 1 ∧
      coeff (Finsupp.single (0, 0) 1) (completedLTensor
        (mulX : MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R).toLinearMap 1) = 0 := by
  have h1 : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 ↦
      (Finsupp.single ((1 : Fin 2), (0 : Fin 1)) 1) (0, i)) = 0 := Finsupp.ext fun i ↦ by
    fin_cases i
    simp only [Fin.isValue, ne_eq, Prod.mk.injEq, zero_ne_one, false_and, not_false_eq_true,
      Finsupp.single_eq_of_ne, Fin.zero_eta, Finsupp.equivFunOnFinite_symm_apply_apply,
      Finsupp.coe_zero, Pi.zero_apply]
  have h2 : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 ↦
      (Finsupp.single ((1 : Fin 2), (0 : Fin 1)) 1) (1, i)) = Finsupp.single 0 1 :=
    Finsupp.ext fun i ↦ by
      fin_cases i
      simp only [Fin.isValue, Fin.zero_eta, Finsupp.equivFunOnFinite_symm_apply_apply,
        Finsupp.single_eq_same]
  have h3 : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 ↦
      (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1) (0, i)) = Finsupp.single 0 1 :=
    Finsupp.ext fun i ↦ by
      fin_cases i
      simp only [Fin.isValue, Fin.zero_eta, Finsupp.equivFunOnFinite_symm_apply_apply,
        Finsupp.single_eq_same]
  have hX (g : MvPowerSeries (Fin 1) R) :
      (mulX : MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R).toLinearMap g = X 0 * g := rfl
  have coeff_completedLTensor (m : Fin 2 × Fin 1 →₀ ℕ) :
      coeff m (completedLTensor
        (mulX : MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R).toLinearMap 1) =
      coeff (Finsupp.equivFunOnFinite.symm fun i ↦ m (1, i))
        ((mulX : MvPowerSeries (Fin 1) R →L[R] MvPowerSeries (Fin 1) R).toLinearMap
          (coeffLeft (Finsupp.equivFunOnFinite.symm fun i ↦ m (0, i)) 1)) := rfl
  constructor
  · rw [coeff_completedLTensor, h1, h2, coeffLeft_one, if_pos rfl, hX, mul_one, coeff_X,
      if_pos rfl]
  · rw [coeff_completedLTensor, h3, coeffLeft_one,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), map_zero, map_zero]

/-- Multiplication by `X` is not a left invariant endomorphism of `R(G_a) = ℤ⟦X⟧`:
`μ(X · 1) = X + Y` but `(1 ⊗ X·)(μ 1) = Y`. -/
theorem not_isLeftInvariant_mulX : ¬ (additive ℤ 1).IsLeftInvariant mulX := by
  intro h
  have hμ : (additive ℤ 1).contraComul (X 0) = X (0, 0) + X (1, 0) := by
    rw [contraComul, substAlgHom_apply, subst_X]
    · rfl
    · exact hasSubst_of_constantCoeff_zero fun i ↦ by
        simp only [additive, Fin.isValue, map_add, constantCoeff_X, add_zero]
  have hX : (mulX : MvPowerSeries (Fin 1) ℤ →L[ℤ] MvPowerSeries (Fin 1) ℤ) 1 = X 0 := mul_one _
  have e1 : coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1)
      ((additive ℤ 1).contraComul ((mulX : MvPowerSeries (Fin 1) ℤ →L[ℤ] _) 1)) = 1 := by
    rw [hX, hμ]
    simp only [Fin.isValue, map_add, coeff_X, ↓reduceIte, Finsupp.single_eq_single_iff,
      Prod.mk.injEq, zero_ne_one, and_true, one_ne_zero, and_self, or_self, add_zero]
  have e2 : coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1)
      (completedLTensor (mulX : MvPowerSeries (Fin 1) ℤ →L[ℤ] _).toLinearMap
        ((additive ℤ 1).contraComul 1)) = 0 := by
    rw [map_one]
    exact completedLTensor_mulX_one.2
  exact one_ne_zero (e1.symm.trans ((congrArg (coeff _) (h 1)).trans e2))

end MvFormalGroup

namespace MvPowerSeries

/-- At level `0` a semiderivation is exactly a `k`-linear map with the Leibniz rule for all `x`. -/
theorem isSemiderivation_zero_iff {ι k : Type*} [CommRing k] (p : ℕ)
    (D : MvPowerSeries ι k →ₗ[k] MvPowerSeries ι k) :
    IsSemiderivation p 0 D ↔ ∀ x y, D (x * y) = D x * y + x * D y :=
  ⟨fun h x y ↦ h x y fun _ _ _ ↦ by simp only [pow_zero, isUnit_one, IsUnit.dvd],
    fun h x y _ ↦ h x y⟩

variable {k : Type*} [CommRing k]

/-- `Σ aₘ Xᵐ ↦ Σ_{m even} a_{m+1} Xᵐ` on `k⟦X⟧`: with `k⟦X⟧ = k⟦X²⟧ ⊕ X k⟦X²⟧`,
`s₀ + X s₁ ↦ s₁`. -/
def oddShift : PowerSeries k →ₗ[k] PowerSeries k where
  toFun f := PowerSeries.mk fun m ↦ if Even m then PowerSeries.coeff (m + 1) f else 0
  map_add' f g := by
    ext m
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp only [add_zero]
  map_smul' c f := by
    ext m
    simp only [PowerSeries.coeff_mk, map_smul, RingHom.id_apply]
    split_ifs <;> simp only [smul_eq_mul, mul_zero]

/-- The coefficients of `oddShift f`. -/
theorem coeff_oddShift (m : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff m (oddShift f) = if Even m then PowerSeries.coeff (m + 1) f else 0 :=
  PowerSeries.coeff_mk m fun m ↦ if Even m then PowerSeries.coeff (m + 1) f else 0

/-- `oddShift` is a semiderivation of level `1` for `p = 2`. -/
theorem isSemiderivation_oddShift : IsSemiderivation 2 1 (oddShift (k := k)) := by
  intro x y hx
  have hodd : ∀ j, ¬ Even j → PowerSeries.coeff j x = 0 := by
    intro j hj
    by_contra h
    have := hx (Finsupp.single () j) h ()
    simp only [pow_one, Finsupp.single_eq_same] at this
    exact hj (even_iff_two_dvd.mpr this)
  have hDx : oddShift x = 0 := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [coeff_oddShift, map_zero]
    split_ifs with hm
    · exact hodd _ (by rw [Nat.even_add_one]; exact not_not.mpr hm)
    · rfl
  rw [hDx, zero_mul, zero_add]
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_oddShift, PowerSeries.coeff_mul m x (oddShift y)]
  split_ifs with hm
  · rw [PowerSeries.coeff_mul (m + 1) x y, Finset.Nat.antidiagonal_succ', Finset.sum_cons,
      Finset.sum_map, hodd (m + 1) (by rw [Nat.even_add_one]; exact not_not.mpr hm), zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    simp only [Function.Embedding.coe_prodMap, Prod.map, Function.Embedding.refl_apply,
      Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    rw [coeff_oddShift]
    split_ifs with h2
    · rfl
    · have h1 : ¬ Even p.1 := fun h1 ↦ h2 ((Nat.even_add.mp (hp ▸ hm)).mp h1)
      rw [hodd _ h1, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_oddShift]
    split_ifs with h2
    · have h1 : ¬ Even p.1 := fun h1 ↦ hm (hp ▸ Nat.even_add.mpr (iff_of_true h1 h2))
      rw [hodd _ h1, zero_mul]
    · rw [mul_zero]

/-- `oddShift` is not a derivation:
`oddShift (X · X) = 0 ≠ 2X = oddShift X · X + X · oddShift X`, so the restriction to
`x ∈ ℤ⟦X²⟧` in the definition is not vacuous. -/
theorem oddShift_X_mul_X :
    oddShift (PowerSeries.X * PowerSeries.X : PowerSeries ℤ) ≠
      oddShift PowerSeries.X * PowerSeries.X + PowerSeries.X * oddShift PowerSeries.X := by
  have h1 : oddShift (PowerSeries.X : PowerSeries ℤ) = 1 := by
    refine PowerSeries.ext fun m ↦ ?_
    rcases m with _ | m
    · simp only [coeff_oddShift, Even.zero, ↓reduceIte, zero_add, PowerSeries.coeff_X,
        PowerSeries.coeff_one]
    · rw [coeff_oddShift, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
      split_ifs
      · rw [PowerSeries.coeff_X, if_neg (by omega)]
      · rfl
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  rw [coeff_oddShift, if_neg Nat.not_even_one, h1] at this
  norm_num [PowerSeries.coeff_X] at this

/-- The identity of `k⟦X⟧`, `k ≠ 0`, is a semiderivation at no level: `id(1 · 1) = 1 ≠ 1 + 1`. -/
theorem not_isSemiderivation_id [Nontrivial k] (p r : ℕ) :
    ¬ IsSemiderivation p r (LinearMap.id : PowerSeries k →ₗ[k] PowerSeries k) := by
  intro h
  have h1 := h 1 1 fun m hm i ↦ by
    classical
    rw [coeff_one] at hm
    split_ifs at hm with h0
    · simp only [h0, Finsupp.coe_zero, Pi.zero_apply, dvd_zero]
    · exact absurd rfl hm
  have := congrArg (PowerSeries.coeff 0) h1
  simp only [LinearMap.id_apply, mul_one, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
    map_one, left_eq_add] at this
  exact one_ne_zero this

end MvPowerSeries

namespace UniversalEnvelopingAlgebra.DualAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A L : Type*} [CommRing A] [LieRing L] [LieAlgebra A L]

/-- The product of `R_g` is dual to the primitive diagonal: `(f g)(x) = f(x) g(1) + f(1) g(x)`
for `x ∈ g`. -/
theorem mul_apply_ι (f g : DualAlgebra A L) (x : L) :
    (f * g) (ι A x) = f (ι A x) * g 1 + f 1 * g (ι A x) := by
  simp only [LinearMap.convMul_apply, CoalgebraStruct.comul, comulAlgHom, primitiveLieHom,
    LinearMap.coe_coe, lift_ι_apply, LieHom.coe_mk, map_add, map_tmul, LinearMap.mul'_apply]

/-- The unit of `R_g` is the augmentation: zero on `g`, one on `1`. -/
theorem one_apply_ι_and_one (x : L) :
    (1 : DualAlgebra A L) (ι A x) = 0 ∧ (1 : DualAlgebra A L) 1 = 1 := by
  simp only [LinearMap.convOne_apply, Algebra.algebraMap_self, CoalgebraStruct.counit,
    counitAlgHom, LinearMap.coe_coe, lift_ι_apply, LieHom.coe_zero, Pi.zero_apply,
    RingHom.id_apply, map_one, and_self]

/-- The comultiplication of `R_g` is dual to the (noncommutative) product of `Ug`:
`μ f (x ⊗ y) - μ f (y ⊗ x) = f [x, y]`. -/
theorem comul_sub_comul (f : DualAlgebra A L) (x y : L) :
    comul A L f (ι A x ⊗ₜ ι A y) - comul A L f (ι A y ⊗ₜ ι A x) = f (ι A ⁅x, y⁆) := by
  simp only [comul]
  rw [LieHom.map_lie, Ring.lie_def, map_sub]
  rfl

/-- The counit of `R_g` is dual to the unit of `Ug`: it is multiplicative and unital,
`ε(f g) = ε(f) ε(g)` and `ε(1) = 1`. -/
theorem counit_mul_and_one (f g : DualAlgebra A L) :
    counit A L (f * g) = counit A L f * counit A L g ∧ counit A L 1 = 1 := by
  refine ⟨?_, ?_⟩
  · change (f * g) 1 = f 1 * g 1
    rw [LinearMap.convMul_apply]
    change LinearMap.mul' A A (TensorProduct.map f.ofConv g.ofConv (comulAlgHom A L 1)) = _
    rw [map_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply]
  · change (1 : DualAlgebra A L) 1 = 1
    simp only [LinearMap.convOne_apply, Algebra.algebraMap_self, CoalgebraStruct.counit,
      counitAlgHom, LinearMap.coe_coe, map_one]

end UniversalEnvelopingAlgebra.DualAlgebra
