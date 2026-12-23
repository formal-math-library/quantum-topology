import Canon.Lemmas.Frobenius.Basic

/-!
# Restriction and induction along a Frobenius algebra

Let `A` be a commutative Frobenius algebra over `R`. Restriction of scalars from `A` to `R` always
has the left adjoint `N ↦ A ⊗[R] N`. We define the bijection that makes the same functor a right
adjoint of the restriction.
-/

open scoped TensorProduct
open Coalgebra

namespace Published3

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] [AddCommGroup N] [Module R N]

/-- The map `m ↦ ∑ xᵢ ⊗ f (yᵢ m)`, where `Δ(1) = ∑ xᵢ ⊗ yᵢ`. -/
private noncomputable def inducedHom [FrobeniusAlgebra R A] (f : M →ₗ[R] N) :
    M →ₗ[A] A ⊗[R] N where
  toFun m := (f ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars R).lTensor A (comul 1)
  map_add' m m' := by
    rw [← LinearMap.add_apply, ← LinearMap.lTensor_add]
    congr 2
    ext a
    simp
  map_smul' a m := by
    have h₁ : f ∘ₗ (LinearMap.toSpanSingleton A M (a • m)).restrictScalars R =
        (f ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars R) ∘ₗ LinearMap.mulRight R a := by
      ext b
      simp [mul_smul]
    have h₂ (t : A ⊗[R] A) : (LinearMap.mulLeft R a).rTensor A t = a • t := by
      induction t with
      | zero => simp
      | tmul x y => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp [hx, hy]
    rw [h₁, LinearMap.lTensor_comp_apply, ← FrobeniusAlgebra.mulLeft_comul_one_eq_mulRight, h₂,
      ← TensorProduct.AlgebraTensorModule.coe_lTensor (A := A), map_smul, RingHom.id_apply]

/-- Restriction of scalars along a commutative Frobenius algebra `A` over `R` is left adjoint to
the induction `N ↦ A ⊗[R] N`: the bijection between the `R`-linear maps from an `A`-module `M` to
an `R`-module `N` and the `A`-linear maps `M → A ⊗[R] N`. It sends `f` to `m ↦ ∑ xᵢ ⊗ f (yᵢ m)`,
where `Δ(1) = ∑ xᵢ ⊗ yᵢ`, and its inverse is the composition with `ε ⊗ 1 : A ⊗[R] N → N`.

See more: khovanov-link-homology-frobenius p.1 -/
noncomputable def resIndEquiv [FrobeniusAlgebra R A] :
    (M →ₗ[R] N) ≃ₗ[R] (M →ₗ[A] A ⊗[R] N) where
  toFun := inducedHom
  invFun g := TensorProduct.lid R N ∘ₗ (counit (R := R) (A := A)).rTensor N ∘ₗ g.restrictScalars R
  map_add' f g := by
    ext m
    simp [inducedHom, LinearMap.add_comp, LinearMap.lTensor_add]
  map_smul' r f := by
    ext m
    simp [inducedHom, LinearMap.smul_comp, LinearMap.lTensor_smul]
  left_inv f := by
    ext m
    change TensorProduct.lid R N ((counit (R := R) (A := A)).rTensor N
      ((f ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars R).lTensor A (comul 1))) = f m
    rw [← LinearMap.comp_apply (LinearMap.rTensor N _), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  right_inv g := by
    ext m
    have h (t : A ⊗[R] N) : ((TensorProduct.lid R N ∘ₗ (counit (R := R) (A := A)).rTensor N) ∘ₗ
        (LinearMap.toSpanSingleton A (A ⊗[R] N) t).restrictScalars R).lTensor A (comul 1) = t := by
      induction t with
      | zero => simp
      | tmul a n =>
        have h' : (TensorProduct.lid R N ∘ₗ (counit (R := R) (A := A)).rTensor N) ∘ₗ
            (LinearMap.toSpanSingleton A (A ⊗[R] N) (a ⊗ₜ n)).restrictScalars R =
            LinearMap.toSpanSingleton R N n ∘ₗ counit ∘ₗ LinearMap.mulRight R a := by
          ext b
          simp [TensorProduct.smul_tmul']
        rw [h', LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
          ← FrobeniusAlgebra.comul_eq_mulRight_comul_one, lTensor_counit_comul]
        simp
      | add t u ht hu =>
        conv_rhs => rw [← ht, ← hu]
        rw [← LinearMap.add_apply, ← LinearMap.lTensor_add]
        congr 2
        ext b
        simp
    refine Eq.trans ?_ (h (g m))
    change LinearMap.lTensor A _ _ = _
    congr 2
    ext b
    simp

end Published3
