import Canon.RingTheory.Derivation.Bimodule
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Canon.RingTheory.Hochschild.Homology

universe u v w

open TensorProduct Polynomial

namespace BimoduleDerivationSanity

section Poly

attribute [local instance] TensorProduct.Algebra.module

/-- The `ℚ`-action on the bimodule `ℚ[X]` is the restricted one. -/
local instance polyBimodule_isScalarTower : IsScalarTower ℚ (ℚ[X] ⊗[ℚ] ℚ[X]ᵐᵒᵖ) ℚ[X] :=
  ⟨fun r x m => by
    change TensorProduct.Algebra.moduleAux (r • x) m = r • TensorProduct.Algebra.moduleAux x m
    rw [map_smul, LinearMap.smul_apply]⟩

/-- `d/dX : ℚ[X] → ℚ[X]` is a derivation into the bimodule `ℚ[X]`. -/
theorem bimoduleDerivation_polynomial_derivative :
    ∃ d : BimoduleDerivation ℚ ℚ[X] ℚ[X], ∀ p, d p = derivative p :=
  ⟨⟨derivative, fun a b => by
    show derivative (a * b) = _
    simp only [derivative_mul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      TensorProduct.Algebra.smul_def, one_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, one_mul]
    ring⟩, fun _ => rfl⟩

end Poly

section Bimodule

variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module (A ⊗[R] Aᵐᵒᵖ) M] [Module R M]
  [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M]

/-- The zero map is a derivation. -/
theorem bimoduleDerivation_zero_apply (a : A) : (0 : BimoduleDerivation R A M) a = 0 :=
  rfl

/-- Characterisation: `Der_R(A, M)` is an `R`-module under pointwise operations. -/
theorem bimoduleDerivation_smul_add_apply (r : R) (d₁ d₂ : BimoduleDerivation R A M) (a : A) :
    (r • (d₁ + d₂)) a = r • d₁ a + r • d₂ a := by
  rw [smul_add]
  rfl

/-- Characterisation (Hochschild 1-cocycles): every inner map `a ↦ a m - m a` is a derivation. -/
theorem bimoduleDerivation_inner (m : M) :
    ∃ d : BimoduleDerivation R A M,
      ∀ a, d a =
        (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m - ((1 : A) ⊗ₜ[R] MulOpposite.op a) • m :=
  ⟨{ toFun := fun a =>
       (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m - ((1 : A) ⊗ₜ[R] MulOpposite.op a) • m
     map_add' := fun a b => by
       simp only [add_tmul, add_smul, MulOpposite.op_add, tmul_add]; abel
     map_smul' := fun r a => by
       simp only [MulOpposite.op_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
         smul_assoc, smul_sub, RingHom.id_apply]
     leibniz' := fun a b => by
       simp only [MulOpposite.op_mul, smul_sub, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
         mul_one, one_mul, sub_add_sub_cancel] }, fun _ => rfl⟩

/-- Degenerate case: every derivation kills `1`. -/
theorem bimoduleDerivation_map_one (d : BimoduleDerivation R A M) : d 1 = 0 := by
  have h := d.leibniz' 1 1
  simp only [mul_one, MulOpposite.op_one, ← Algebra.TensorProduct.one_def, one_smul] at h
  have h' : d.toLinearMap 1 = 0 := by
    simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, left_eq_add] using h
  exact h'

end Bimodule

section Poly

attribute [local instance] TensorProduct.Algebra.module polyBimodule_isScalarTower

/-- Characterisation (a derivation of `ℚ[X]` is determined by `d X`): a derivation killing `X`
is zero. -/
theorem bimoduleDerivation_polynomial_eq_zero (d : BimoduleDerivation ℚ ℚ[X] ℚ[X])
    (hX : d X = 0) (p : ℚ[X]) : d p = 0 := by
  have hpow : ∀ n : ℕ, d (X ^ n) = 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact bimoduleDerivation_map_one d
    | succ n ih =>
      rw [pow_succ]
      exact (d.leibniz' _ _).trans (by
        rw [show d.toFun X = 0 from hX, show d.toFun (X ^ n) = 0 from ih, smul_zero, smul_zero,
          add_zero])
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n a => ?_)
  · rw [show d (p + q) = d p + d q from map_add d.toLinearMap p q, hp, hq, add_zero]
  · rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul,
      show d (a • X ^ n) = a • d (X ^ n) from map_smul d.toLinearMap a (X ^ n), hpow, smul_zero]

end Poly

/-- For the trivial algebra `A = R`, `I_{R/R} = 0`. -/
theorem noncommKaehler_self_eq_bot (R : Type u) [CommRing R] :
    Algebra.noncommKaehler R R = ⊥ := by
  have key : ∀ x : R ⊗[R] Rᵐᵒᵖ,
      x = TensorProduct.Algebra.moduleAux x (1 : R) ⊗ₜ[R] (1 : Rᵐᵒᵖ) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, zero_tmul]
    | tmul a b =>
      obtain ⟨c, rfl⟩ := MulOpposite.op_surjective b
      have hc : MulOpposite.op c = c • (1 : Rᵐᵒᵖ) := MulOpposite.unop_injective (by simp)
      rw [TensorProduct.Algebra.moduleAux_apply, op_smul_eq_mul, one_mul, smul_eq_mul, hc,
        ← TensorProduct.smul_tmul, smul_eq_mul, mul_comm c a]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, add_tmul, ← hx, ← hy]
  refine eq_bot_iff.2 fun x hx => ?_
  have h0 : TensorProduct.Algebra.moduleAux x (1 : R) = 0 := by
    simp only [Algebra.noncommKaehler, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hx
    exact hx
  rw [Submodule.mem_bot, key x, h0, zero_tmul]

/-- The functional `a ⊗ bᵒᵖ ↦ a.1 * b.2` on `(ℚ × ℚ) ⊗ (ℚ × ℚ)ᵐᵒᵖ`. -/
noncomputable def prodFunctional : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)ᵐᵒᵖ →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.snd ℚ ℚ ℚ ∘ₗ (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap))

/-- Non-degeneracy: the universal derivation of `ℚ × ℚ` does not vanish on the idempotent
`(1, 0)`. -/
theorem noncommKaehlerD_prod_ne_zero : Algebra.noncommKaehlerD ℚ (ℚ × ℚ) (1, 0) ≠ 0 := by
  intro h
  have h' := congrArg (fun x : Algebra.noncommKaehler ℚ (ℚ × ℚ) => prodFunctional (x : _)) h
  change prodFunctional ((1 : ℚ × ℚ) ⊗ₜ MulOpposite.op ((1, 0) : ℚ × ℚ) -
    ((1, 0) : ℚ × ℚ) ⊗ₜ (1 : (ℚ × ℚ)ᵐᵒᵖ)) = prodFunctional 0 at h'
  simp only [prodFunctional, map_sub, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
    Prod.fst_one, LinearMap.coe_comp, LinearMap.coe_snd, LinearEquiv.coe_coe,
    MulOpposite.coe_opLinearEquiv_symm, Function.comp_apply, MulOpposite.unop_op,
    LinearMap.mul_apply_apply, MulOpposite.unop_one, Prod.snd_one, mul_one, zero_sub,
    map_zero, neg_eq_zero, one_ne_zero] at h'

/-- Characterisation (the sign of `d`, the source's `d(r) = p(1 ⊗ r ⊗ 1)`): `d a = 1 ⊗ aᵒᵖ - a ⊗ 1`,
seen through `x ⊗ yᵒᵖ ↦ x.1 * y.2` at the idempotent `(0, 1)`, where it takes the value `1`. -/
theorem noncommKaehlerD_prod_apply :
    prodFunctional (Algebra.noncommKaehlerD ℚ (ℚ × ℚ) (0, 1) : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)ᵐᵒᵖ) = 1 := by
  change prodFunctional ((1 : ℚ × ℚ) ⊗ₜ MulOpposite.op ((0, 1) : ℚ × ℚ) -
    ((0, 1) : ℚ × ℚ) ⊗ₜ (1 : (ℚ × ℚ)ᵐᵒᵖ)) = 1
  simp only [prodFunctional, map_sub, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
    Prod.fst_one, LinearMap.coe_comp, LinearMap.coe_snd, LinearEquiv.coe_coe,
    MulOpposite.coe_opLinearEquiv_symm, Function.comp_apply, MulOpposite.unop_op,
    LinearMap.mul_apply_apply, mul_one, map_zero, MulOpposite.unop_one, Prod.snd_one,
    LinearMap.zero_apply, sub_zero]

/-- Non-instance: the unit of `Aᵉ` is not a differential (`I_{A/R}` is a proper left ideal). -/
theorem one_not_mem_noncommKaehler (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] [Nontrivial A] : (1 : A ⊗[R] Aᵐᵒᵖ) ∉ Algebra.noncommKaehler R A := by
  simp only [Algebra.noncommKaehler, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul,
    one_ne_zero, not_false_eq_true]

noncomputable section PrepWitness

attribute [local instance] TensorProduct.Algebra.module polyBimodule_isScalarTower

/-- The formal derivative `d/dX : ℚ[X] → ℚ[X]` as a `ℚ`-linear derivation into the diagonal
`ℚ[X]`-bimodule `ℚ[X]` (`(a ⊗ bᵒᵖ) • m = a m b`), i.e. the example `A = k[x]`, `M = A`,
`d = d/dx`; the Leibniz rule is `Polynomial.derivative_mul`. Non-degenerate: `d X = 1`.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
def ddX_prepWitness : BimoduleDerivation ℚ ℚ[X] ℚ[X] where
  toLinearMap := derivative
  leibniz' a b := by
    show derivative (a * b) = _
    simp only [derivative_mul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      TensorProduct.Algebra.smul_def, one_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, one_mul]
    ring

/-- Non-degeneracy of the inhabitant: `ddX_prepWitness X = 1`.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
theorem ddX_prepWitness_X : ddX_prepWitness X = 1 :=
  derivative_X

/-- Non-degeneracy of the inhabitant: it is not the zero derivation.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
theorem ddX_prepWitness_ne_zero : ddX_prepWitness ≠ 0 := by
  intro h
  have h1 := ddX_prepWitness_X
  rw [h] at h1
  exact zero_ne_one h1

end PrepWitness

/-- Characterisation (the definition's `λm = mλ`): a derivation is `R`-linear through the bimodule
action, `d (r • a) = (r ⊗ 1) • d a`, at the structure's own `IsScalarTower` argument `hM`.
Catches dropping that standing hypothesis from `BimoduleDerivation` (the statement no longer
elaborates when the structure stops taking it).
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
theorem bimoduleDerivation_map_smul_eq_tmul_smul {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module (A ⊗[R] Aᵐᵒᵖ) M]
    [Module R M] [hM : IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M]
    (d : @BimoduleDerivation R A M _ _ _ _ _ _ hM) (r : R) (a : A) :
    d (r • a) = (algebraMap R A r ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • d a := by
  rw [map_smul, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul]

/-- Agreement with the source's standard complex (EKMM, (1.5)): the Hochschild boundaries on
elementary tensors are `x ⊗ a ↦ x a - a x` and `x ⊗ a ⊗ c ↦ x a ⊗ c - x ⊗ a c + c x ⊗ a`.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
theorem hochschildBoundary_agreement (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] :
    (∀ x a : A, Algebra.hochschildBoundaryOne R A (x ⊗ₜ a) = x * a - a * x) ∧
    ∀ x a c : A, Algebra.hochschildBoundaryTwo R A (x ⊗ₜ a ⊗ₜ c) =
      (x * a) ⊗ₜ c - x ⊗ₜ (a * c) + (c * x) ⊗ₜ a :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Agreement with the source's `α` (EKMM, (1.5)): `α a` is the class in `HH₁` of the 1-cycle
`1 ⊗ a` of the standard complex.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
theorem hochschildAlpha_agreement (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] (a : A) :
    ∃ h : (1 : A) ⊗ₜ[R] a ∈ LinearMap.ker (Algebra.hochschildBoundaryOne R A),
      Algebra.hochschildAlpha R A a =
        (Submodule.Quotient.mk ⟨(1 : A) ⊗ₜ[R] a, h⟩ : Algebra.standardHochschildH1 R A) :=
  ⟨_, rfl⟩

/-- Agreement with the source (EKMM §IX.1): `selfBimodule R A` is `A` as a module over
`Aᵉ = A ⊗ Aᵐᵒᵖ` by `(a ⊗ bᵒᵖ) • c = a c b`, the coefficients deleted from the notation in
`HH(A) = HH(A; A)`.
Catalogue: ht-def-hochschild-homology. -/
theorem selfBimodule_agreement (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    (a b c : A) :
    ((a ⊗ₜ[R] MulOpposite.op b) • (show Algebra.selfBimodule R A from c) : A) = a * c * b :=
  (mul_assoc a c b).symm

end BimoduleDerivationSanity
