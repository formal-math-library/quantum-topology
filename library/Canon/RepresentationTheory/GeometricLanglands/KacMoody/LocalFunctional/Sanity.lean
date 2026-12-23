import Canon.RepresentationTheory.GeometricLanglands.KacMoody.LocalFunctional

open scoped TensorProduct

namespace LieAlgebra.FormalLoopAlgebra.LocalFunctionalSanity

open LieAlgebra.FormalLoopAlgebra

variable {k : Type*} [CommRing k] {L : Type*} [AddCommGroup L] [Module k L]

/-- Test (formula (3.3-4)): `J^X_n(tᵐ ⊗ ξ) = Res ξ(X) t^{m+n} dt`, which is `ξ(X)` when
`m + n = -1` and `0` otherwise.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem modeFunctional_single (X : L) (ξ : Module.Dual k L) (n m : ℤ) :
    modeFunctional k X n (HahnSeries.single m (1 : k) ⊗ₜ ξ) = if n + m = -1 then ξ X else 0 := by
  simp only [modeFunctional, dualPairing, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, dualTensorHom_apply,
    LinearMap.mulLeft_apply, mul_smul_comm, HahnSeries.single_mul_single, mul_one,
    LaurentSeries.residue, HahnSeries.coeff.linearMap_apply]
  by_cases h : n + m = -1
  · simp only [Int.reduceNeg, h, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
      smul_eq_mul, mul_one, ↓reduceIte]
  · simp only [Int.reduceNeg, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, ne_eq, Ne.symm h,
      not_false_eq_true, HahnSeries.coeff_single_of_ne, smul_eq_mul, mul_zero, h, ↓reduceIte]

/-- Characterisation (the source's vanishing): on `f ⊗ ξ` with `f ∈ t^{-N} k[[t]]`, `J^X_n` vanishes
for every `n ≥ N`.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem modeFunctional_eq_zero (X : L) (ξ : Module.Dual k L) (f : LaurentSeries k) (N n : ℤ)
    (hf : ∀ m < -N, f.coeff m = 0) (hn : N ≤ n) :
    modeFunctional k X n (f ⊗ₜ ξ) = 0 := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := f) (a := -1 - n) (b := n)
  rw [sub_add_cancel, one_mul, hf _ (by omega)] at h
  simp only [modeFunctional, dualPairing, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, dualTensorHom_apply,
    LinearMap.mulLeft_apply, map_smul]
  change ξ X • (HahnSeries.single n (1 : k) * f).coeff (-1) = 0
  rw [h, smul_zero]

/-- Characterisation: the generating series `J^X(z)` evaluated at `φ` is the Laurent series
`⟨φ(z), X⟩`: its coefficient of `z^m` is the coefficient of `t^m` in `⟨φ(t), X⟩`.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem currentFunctional_apply (X : L) (φ : LaurentSeries k ⊗[k] Module.Dual k L) :
    (fun m => currentFunctional k X m φ : MvFormalDistribution k Unit) =
      MvFormalDistribution.ofLaurentSeries k (dualPairing k φ X) := by
  funext m
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := dualPairing k φ X) (a := m ())
    (b := -m () - 1)
  rw [show m () + (-m () - 1) = -1 by ring, one_mul] at h
  exact h

/-- Degenerate case, the constant polynomial: `1_n(φ) = Res tⁿ dt`, which is `1` for `n = -1` and
`0` otherwise, at every point `φ`.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem polynomialMode_one (n : ℤ) (φ : LaurentSeries k ⊗[k] Module.Dual k L) :
    polynomialMode k 1 n φ = if n = -1 then 1 else 0 := by
  simp only [polynomialMode, polynomialSeries, map_one, mul_one, LaurentSeries.residue,
    HahnSeries.coeff.linearMap_apply]
  by_cases h : n = -1
  · simp only [Int.reduceNeg, h, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_single_same, ↓reduceIte]
  · simp only [Int.reduceNeg, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      HahnSeries.coeff.addMonoidHom_apply, ne_eq, Ne.symm h, not_false_eq_true,
      HahnSeries.coeff_single_of_ne, h, ↓reduceIte]

/-- Agreement: for a linear `P = X ∈ 𝔤 ⊂ Sym 𝔤`, `P_n = J^X_n`.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem polynomialMode_ι (X : L) (n : ℤ) (φ : LaurentSeries k ⊗[k] Module.Dual k L) :
    polynomialMode k (SymmetricAlgebra.ι k L X) n φ = modeFunctional k X n φ := by
  simp only [polynomialMode, polynomialSeries, SymmetricAlgebra.lift_ι_apply, modeFunctional,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, LinearMap.mulLeft_apply]

/-- Test, a quadratic `P = XY`: at `φ = t⁻¹ ⊗ ξ`, `P(φ(t)) = ξ(X) ξ(Y) t⁻²`, so
`P_1(φ) = ξ(X) ξ(Y)`.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
theorem polynomialMode_mul (X Y : L) (ξ : Module.Dual k L) :
    polynomialMode k (SymmetricAlgebra.ι k L X * SymmetricAlgebra.ι k L Y) 1
      (HahnSeries.single (-1) (1 : k) ⊗ₜ ξ) = ξ X * ξ Y := by
  simp only [polynomialMode, polynomialSeries, map_mul, SymmetricAlgebra.lift_ι_apply, dualPairing,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    dualTensorHom_apply, mul_smul_comm, LaurentSeries.residue,
    HahnSeries.coeff.linearMap_apply]
  norm_num [mul_comm]

end LieAlgebra.FormalLoopAlgebra.LocalFunctionalSanity
