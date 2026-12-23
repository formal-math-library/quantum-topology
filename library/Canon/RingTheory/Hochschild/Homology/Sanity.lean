import Canon.RingTheory.Hochschild.Homology
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic

/-!
# Tests of low-degree Hochschild homology

Commutators vanish exactly as expected, the boundary squares to zero, and the map `a ↦ 1 ⊗ a`
is a derivation that does not vanish on a polynomial variable.
-/

universe u

namespace Algebra.HochschildHomologySanity

open _root_.TensorProduct Polynomial

section Hochschild

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- Characterisation (the dictionary of the bimodule action): on the diagonal bimodule,
`(a ⊗ bᵒᵖ) • x = a x b`, with no sign. -/
theorem selfBimodule_smul_tmul (a b x : A) :
    ((a ⊗ₜ[R] MulOpposite.op b) • (show Algebra.selfBimodule R A from x) : A) = a * x * b :=
  (mul_assoc a x b).symm

end Hochschild

/-- Value (commutative case): the commutators `a x - x a` of a commutative algebra vanish. -/
theorem hochschildCommutators_eq_bot_of_comm (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] :
    Algebra.hochschildCommutators R A (Algebra.selfBimodule R A) = ⊥ := by
  have key : ∀ a n : A,
      a * (n * MulOpposite.unop 1) - 1 * (n * MulOpposite.unop (MulOpposite.op a)) = 0 :=
    fun a n => by
      rw [MulOpposite.unop_one, MulOpposite.unop_op, mul_one, one_mul, mul_comm, sub_self]
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨a, n, rfl⟩
  exact key a n

/-- Test (noncommutative case): for `A = End_ℚ(ℚ²)` the commutators `[A, A]` are not `0`:
`e₁₂ e₂₁ - e₂₁ e₁₂ ≠ 0`. -/
theorem hochschildCommutators_end_ne_bot :
    Algebra.hochschildCommutators ℚ (Module.End ℚ (ℚ × ℚ))
      (Algebra.selfBimodule ℚ (Module.End ℚ (ℚ × ℚ))) ≠ ⊥ := by
  intro h
  let e : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
  let f : Module.End ℚ (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  have key : e * (f * MulOpposite.unop 1) - 1 * (f * MulOpposite.unop (MulOpposite.op e)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun φ : Module.End ℚ (ℚ × ℚ) => (φ (1, 0)).1) h0
    simp only [MulOpposite.unop_one, MulOpposite.unop_op, mul_one, one_mul, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_sub, LinearMap.zero_apply, Prod.fst_zero,
      sub_zero, e, f] at h1
    exact one_ne_zero h1
  exact key ((Submodule.eq_bot_iff _).1 h _ (Submodule.subset_span ⟨e, f, rfl⟩))

/-- Characterisation: the standard complex is a complex in degrees `2 → 1 → 0`, `b ∘ b = 0`. -/
theorem hochschildBoundaryOne_comp_boundaryTwo (R : Type u) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] :
    Algebra.hochschildBoundaryOne R A ∘ₗ Algebra.hochschildBoundaryTwo R A = 0 :=
  TensorProduct.ext_threefold fun x a c => by
    simp only [Algebra.hochschildBoundaryOne, Algebra.hochschildBoundaryTwo, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_coe, id_eq, map_add, map_sub,
      LinearMap.zero_apply]
    simp only [mul_assoc]
    abel

section Alpha

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- Degenerate case (`α` is a derivation): `α(1) = 0`. -/
theorem hochschildAlpha_one : Algebra.hochschildAlpha R A 1 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.mem_comap.2
    ⟨(1 ⊗ₜ 1) ⊗ₜ 1, by simp [Algebra.hochschildBoundaryTwo]; rfl⟩

end Alpha

/-- Characterisation (`α` is a derivation for commutative `A`): `α` is the underlying map of a
Mathlib `Derivation R A HH₁(A)`, for the `A`-module structure on the standard-complex `HH₁`. -/
theorem hochschildAlpha_isDerivation (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] :
    ∃ D : Derivation R A (Algebra.standardHochschildH1 R A),
      ⇑D = Algebra.hochschildAlpha R A := by
  refine ⟨{ toLinearMap := Algebra.hochschildAlpha R A
            map_one_eq_zero' := hochschildAlpha_one R A
            leibniz' := fun a b => ?_ }, rfl⟩
  refine Eq.trans ((Submodule.Quotient.eq _).2 ?_) (Submodule.Quotient.mk_add _).symm
  refine Submodule.mem_comap.2 ⟨-(((1 : A) ⊗ₜ[R] a) ⊗ₜ[R] b), ?_⟩
  change Algebra.hochschildBoundaryTwo R A (-(((1 : A) ⊗ₜ[R] a) ⊗ₜ[R] b)) =
    (1 : A) ⊗ₜ[R] (a * b) - (a • ((1 : A) ⊗ₜ[R] b) + b • ((1 : A) ⊗ₜ[R] a))
  simp [Algebra.hochschildBoundaryTwo, TensorProduct.smul_tmul']
  abel

/-- `x ⊗ a ↦ x · a'` on `ℚ[X] ⊗ ℚ[X]`, which kills Hochschild boundaries. -/
noncomputable def polyDiff : ℚ[X] ⊗[ℚ] ℚ[X] →ₗ[ℚ] ℚ[X] :=
  LinearMap.mul' ℚ ℚ[X] ∘ₗ TensorProduct.map LinearMap.id derivative

/-- `α(X) ≠ 0` in `HH₁(ℚ[X])` (it is `dX` under `HH₁(ℚ[X]) ≅ Ω¹`). -/
theorem hochschildAlpha_X_ne_zero : Algebra.hochschildAlpha ℚ ℚ[X] X ≠ 0 := by
  have hb : polyDiff ∘ₗ Algebra.hochschildBoundaryTwo ℚ ℚ[X] = 0 :=
    TensorProduct.ext_threefold fun x a c => by
      simp [polyDiff, Algebra.hochschildBoundaryTwo, derivative_mul]
      ring
  intro h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1
    ((Submodule.Quotient.mk_eq_zero _).1 h))
  change _ = (1 : ℚ[X]) ⊗ₜ[ℚ] X at hy
  have h0 := congrArg polyDiff hy
  rw [← LinearMap.comp_apply, hb] at h0
  simp [polyDiff] at h0

end Algebra.HochschildHomologySanity
