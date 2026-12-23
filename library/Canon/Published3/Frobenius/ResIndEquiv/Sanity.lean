import Canon.Lemmas.Frobenius.Examples
import Canon.Published3.Frobenius.ResIndEquiv
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for the adjunction between restriction and induction along a Frobenius algebra

* `lid_rTensor_counit_resIndEquiv`, `eq_resIndEquiv_of_counit`: the image of `f` is the only
  `A`-linear map whose composition with `ε ⊗ 1` is `f`.
* `resIndEquiv_comp`: the bijection is natural in both modules.
* `resIndEquiv_eq_sum`, `resIndEquiv_counit`, `resIndEquiv_dualNumber`: values.
* `exists_self_adjoint`: the functor `A ⊗[R] -` on `A`-modules is adjoint to itself.
-/

namespace Published3.ResIndEquivSanity

open Coalgebra
open scoped TensorProduct

section General

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N]

/-- The counit of the adjunction gives back the `R`-linear map. -/
theorem lid_rTensor_counit_resIndEquiv (f : M →ₗ[R] N) (m : M) :
    TensorProduct.lid R N ((counit (R := R) (A := A)).rTensor N (resIndEquiv (A := A) f m)) =
      f m :=
  LinearMap.congr_fun (resIndEquiv.symm_apply_apply f) m

/-- An `A`-linear map `M → A ⊗ N` is determined by its composition with the counit. -/
theorem eq_resIndEquiv_of_counit (f : M →ₗ[R] N) (g : M →ₗ[A] A ⊗[R] N)
    (h : ∀ m, TensorProduct.lid R N ((counit (R := R) (A := A)).rTensor N (g m)) = f m) :
    g = resIndEquiv f :=
  (LinearEquiv.symm_apply_eq _).1 (LinearMap.ext h)

/-- The value for any expression of `Δ(1)` as a sum of pure tensors. -/
theorem resIndEquiv_eq_sum {ι : Type*} (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (f : M →ₗ[R] N) (m : M) :
    resIndEquiv (A := A) f m = ∑ i ∈ s, x i ⊗ₜ f (y i • m) := by
  change LinearMap.lTensor A _ (comul (1 : A)) = _
  simp [← h]

/-- The counit `A → R` itself corresponds to `a ↦ a ⊗ 1`. -/
theorem resIndEquiv_counit (a : A) :
    resIndEquiv (A := A) (counit (R := R) (A := A)) a = a ⊗ₜ 1 := by
  have h := eq_resIndEquiv_of_counit (counit (R := R) (A := A))
    ((LinearMap.toSpanSingleton A (A ⊗[R] R) (1 ⊗ₜ 1))) fun a => by
      simp [TensorProduct.smul_tmul']
  rw [← h]
  simp [TensorProduct.smul_tmul']

/-- The bijection is natural in both modules. -/
theorem resIndEquiv_comp {M' N' : Type*} [AddCommGroup M'] [Module A M'] [Module R M']
    [IsScalarTower R A M'] [AddCommGroup N'] [Module R N'] (g : M' →ₗ[A] M) (f : M →ₗ[R] N)
    (h : N →ₗ[R] N') (m : M') :
    resIndEquiv (A := A) (h ∘ₗ f ∘ₗ g.restrictScalars R) m =
      h.lTensor A (resIndEquiv (A := A) f (g m)) := by
  obtain ⟨s, hs⟩ := FrobeniusAlgebra.exists_comul_one_eq_sum R A
  rw [resIndEquiv_eq_sum s _ _ hs, resIndEquiv_eq_sum s _ _ hs]
  simp

/-- **The functor `A ⊗ -` is adjoint to itself**: the `A`-linear maps `A ⊗ M → N` correspond to
the `A`-linear maps `M → A ⊗ N`. -/
theorem exists_self_adjoint [Module A N] [IsScalarTower R A N] :
    ∃ e : (A ⊗[R] M →ₗ[A] N) ≃ₗ[R] (M →ₗ[A] A ⊗[R] N), ∀ g m,
      TensorProduct.lid R N ((counit (R := R) (A := A)).rTensor N (e g m)) = g (1 ⊗ₜ m) :=
  ⟨((LinearMap.liftBaseChangeEquiv A).restrictScalars R).symm.trans resIndEquiv, fun _ m =>
    lid_rTensor_counit_resIndEquiv _ m⟩

end General

/-- Over the dual numbers, where `Δ(1) = 1 ⊗ ε + ε ⊗ 1`. -/
theorem resIndEquiv_dualNumber {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module (DualNumber R) M] [Module R M] [IsScalarTower R (DualNumber R) M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (m : M) :
    letI := Frobenius.dualNumberCoalgebra R
    haveI : FrobeniusAlgebra R (DualNumber R) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
    resIndEquiv (A := DualNumber R) f m =
      1 ⊗ₜ f (DualNumber.eps (R := R) • m) + DualNumber.eps ⊗ₜ f m := by
  let := Frobenius.dualNumberCoalgebra R
  have : FrobeniusAlgebra R (DualNumber R) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  rw [resIndEquiv_eq_sum Finset.univ (Frobenius.dualNumberLeft R) (Frobenius.dualNumberRight R)]
  · simp [Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  · rw [FrobeniusAlgebra.comul_apply_of_copairing _ _ _ (Frobenius.dualNumber_left R)]
    simp

end Published3.ResIndEquivSanity
