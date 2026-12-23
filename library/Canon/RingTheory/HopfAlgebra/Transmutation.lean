/-
The adjoint action of a Hopf algebra on itself and the operators `y ⊗ 1` and `1 ⊗ y` on the
coend of its finite-dimensional modules.
-/
import Canon.RingTheory.HopfAlgebra.Pairing

/-!
# The adjoint action and the operators `y ⊗ 1`, `1 ⊗ y`

For a Hopf algebra `H` over a field the coend `F` of the category of finite-dimensional
`H`-modules, taken with the dinatural maps `X ⊗ X∨ → F`, is the space of matrix coefficients
inside the dual space of `H`, the map at `X` sending `v ⊗ φ` to `a ↦ φ (a • v)`. An element `y`
of `H` acts on `F` through either of the two factors of `X ⊗ X∨`.

## Main definitions

* `HopfAlgebra.sandwich`, `HopfAlgebra.adjointAction`: the map `a ⊗ b ↦ (x ↦ a x b)` and the
  adjoint action built from it.
* `HopfAlgebra.antipodeEquiv`: a bijective antipode as a linear equivalence.
* `HopfAlgebra.coendSpace`: the space `F` of matrix coefficients.
* `HopfAlgebra.tensorOneAction`, `HopfAlgebra.oneTensorAction`: the operators `y ⊗ 1` and
  `1 ⊗ y` on `F`.
-/

universe u v

open Coalgebra TensorProduct

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

noncomputable def sandwich : H ⊗[k] H →ₗ[k] H →ₗ[k] H :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun a b => LinearMap.mulLeftRight k (a, b))
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.mulLeftRight_apply, add_mul, LinearMap.add_apply])
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.mulLeftRight_apply, Algebra.smul_mul_assoc, LinearMap.smul_apply])
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.mulLeftRight_apply, mul_add, LinearMap.add_apply])
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.mulLeftRight_apply, Algebra.mul_smul_comm, LinearMap.smul_apply])

noncomputable def adjointAction : H →ₗ[k] H →ₗ[k] H :=
  sandwich ∘ₗ (antipode k : H →ₗ[k] H).lTensor H ∘ₗ comul

noncomputable def antipodeEquiv (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    H ≃ₗ[k] H :=
  LinearEquiv.ofBijective (antipode k) hS

variable (k H) in
/-- The coend `F` of the finite-dimensional modules of `H`, realised inside the dual space of
`H`: the space of all matrix coefficients `a ↦ φ (a • v)`, for a finite-dimensional module `X`,
`v` in `X` and `φ` a linear form on `X`. It is the finite dual of `H`. -/
noncomputable def coendSpace : Submodule k (Module.Dual k H) :=
  (Subalgebra.toSubmodule (finiteDual k H)).map
    (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap

/-- A linear form belongs to `F` exactly when it is a matrix coefficient of a finite-dimensional
module. -/
theorem mem_coendSpace {f : Module.Dual k H} :
    f ∈ coendSpace k H ↔ ∃ (X : FDRep k H) (v : X) (φ : Module.Dual k X),
      φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap = f := by
  constructor
  · rintro ⟨g, ⟨X, v, φ, rfl⟩, rfl⟩
    exact ⟨X, v, φ, rfl⟩
  · rintro ⟨X, v, φ, rfl⟩
    exact ⟨_, ⟨X, v, φ, rfl⟩, rfl⟩

/-- The space `F` is stable under translating the argument of a functional on the right. -/
theorem mulRight_dualMap_mem_coendSpace (y : H) {f : Module.Dual k H}
    (hf : f ∈ coendSpace k H) : (LinearMap.mulRight k y).dualMap f ∈ coendSpace k H := by
  obtain ⟨X, v, φ, rfl⟩ := mem_coendSpace.1 hf
  exact mem_coendSpace.2 ⟨X, X.ρ y v, φ, LinearMap.ext fun x => by simp [map_mul]⟩

/-- The space `F` is stable under translating the argument of a functional on the left. -/
theorem mulLeft_dualMap_mem_coendSpace (y : H) {f : Module.Dual k H}
    (hf : f ∈ coendSpace k H) : (LinearMap.mulLeft k y).dualMap f ∈ coendSpace k H := by
  obtain ⟨X, v, φ, rfl⟩ := mem_coendSpace.1 hf
  exact mem_coendSpace.2 ⟨X, v, φ ∘ₗ X.ρ y, LinearMap.ext fun x => by simp [map_mul]⟩

/-- The operator `y ⊗ 1` on the coend `F` of the finite-dimensional modules of a Hopf algebra
`H`. On the matrix coefficient of `v ⊗ φ` in `X ⊗ X∨` it lets `y` act on `v`; so it sends
`f` in `F` to `a ↦ f (a * y)`, which is `⟨y, f₍₁₎⟩ f₍₂₎` for the coproduct of `F`.

Convention: `F` is the space of matrix coefficients in the dual space of `H`, the map `X ⊗ X∨ → F` sends `v ⊗ φ` to `a ↦ φ (a • v)` and `⟨y, f⟩ = f y`. `H` is any Hopf algebra over a field: neither the ribbon structure nor 3-modularity is used.

See more: lyubashenko-invariants-mcg p.19 -/
noncomputable def tensorOneAction (y : H) : Module.End k (coendSpace k H) :=
  (LinearMap.mulRight k y).dualMap.restrict fun _ hf => mulRight_dualMap_mem_coendSpace y hf

/-- The operator `1 ⊗ y` on the coend `F` of the finite-dimensional modules of a Hopf algebra
`H` with bijective antipode `S`. On the matrix coefficient of `v ⊗ φ` in `X ⊗ X∨` it lets `y`
act on `φ` as on `X∨`, by `φ ↦ φ (S⁻¹ y • ·)`; so it sends `f` in `F` to
`a ↦ f (S⁻¹ y * a)`, which is `⟨S⁻¹ y, f₍₂₎⟩ f₍₁₎` for the coproduct of `F`.

Convention: `F` and its pairing with `H` are as for `y ⊗ 1`, and `X∨` is the dual space with `(y • φ) v = φ (S⁻¹ y • v)`. `H` is any Hopf algebra over a field with bijective antipode: neither the ribbon structure nor 3-modularity is used.

See more: lyubashenko-invariants-mcg p.19 -/
noncomputable def oneTensorAction (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y : H) :
    Module.End k (coendSpace k H) :=
  (LinearMap.mulLeft k ((antipodeEquiv hS).symm y)).dualMap.restrict fun _ hf =>
    mulLeft_dualMap_mem_coendSpace _ hf

/-- The value of `y ⊗ 1` as a linear form. -/
@[simp]
theorem coe_tensorOneAction_apply (y : H) (f : coendSpace k H) (x : H) :
    (tensorOneAction y f : Module.Dual k H) x = (f : Module.Dual k H) (x * y) :=
  rfl

/-- The value of `1 ⊗ y` as a linear form. -/
@[simp]
theorem coe_oneTensorAction_apply (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y : H)
    (f : coendSpace k H) (x : H) :
    (oneTensorAction hS y f : Module.Dual k H) x =
      (f : Module.Dual k H) ((antipodeEquiv hS).symm y * x) :=
  rfl

end HopfAlgebra
