import Canon.RingTheory.Frobenius.Comultiplication
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Span

open TensorProduct

universe u v

namespace Module.Dual

variable (K : Type*) [CommSemiring K] (A : Type*) [CommSemiring A] [Algebra K A]

abbrev contragredientModule : Module A (Module.Dual K A) where
  smul a φ := φ ∘ₗ LinearMap.mulLeft K a
  one_smul φ := LinearMap.ext fun x => show φ (1 * x) = φ x by rw [one_mul]
  mul_smul a b φ := LinearMap.ext fun x =>
    show φ (a * b * x) = φ (b * (a * x)) by rw [mul_assoc, mul_left_comm]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun x =>
    show φ ((a + b) * x) = φ (a * x) + φ (b * x) by rw [add_mul, map_add]
  zero_smul φ := LinearMap.ext fun x => show φ (0 * x) = 0 by rw [zero_mul, map_zero]

@[simp] theorem contragredientModule_smul_apply (a : A) (φ : Module.Dual K A) (x : A) :
    (letI := contragredientModule K A; a • φ) x = φ (a * x) := rfl

end Module.Dual

namespace LinearMap

structure IsFrobeniusForm {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (f : A →ₗ[K] K) : Prop where
  finite : Module.Finite K A
  eq_bot_of_le_ker : ∀ I : Ideal A, (∀ x ∈ I, f x = 0) → I = ⊥









noncomputable def frobeniusDiscr {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : A →ₗ[R] R) (b : ι → A) : R :=
  (Matrix.of fun i j => f (b i * b j)).det

section Super

variable {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
  (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]

noncomputable def parityInvolution : Module.End K V :=
  (𝒱 0).subtype ∘ₗ DirectSum.component K (ZMod 2) (fun i => 𝒱 i) 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap -
    (𝒱 1).subtype ∘ₗ DirectSum.component K (ZMod 2) (fun i => 𝒱 i) 1 ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap

noncomputable def superTrace : Module.End K V →ₗ[K] K :=
  LinearMap.trace K V ∘ₗ LinearMap.mulLeft K (parityInvolution 𝒱)

end Super

end LinearMap

structure CommFrobeniusAlgebra (K : Type u) [Field K] : Type max u (v + 1) where
  carrier : Type v
  [commRing : CommRing carrier]
  [algebra : Algebra K carrier]
  form : carrier →ₗ[K] K
  isFrobeniusForm : form.IsFrobeniusForm

attribute [instance] CommFrobeniusAlgebra.commRing CommFrobeniusAlgebra.algebra

namespace CommFrobeniusAlgebra

variable {K : Type u} [Field K]

instance : CoeSort (CommFrobeniusAlgebra.{u, v} K) (Type v) := ⟨carrier⟩

@[ext]
structure Hom (A B : CommFrobeniusAlgebra.{u, v} K) where
  toAlgEquiv : A ≃ₐ[K] B
  form_apply (a : A) : B.form (toAlgEquiv a) = A.form a

instance category : CategoryTheory.Category (CommFrobeniusAlgebra.{u, v} K) where
  Hom := Hom
  id A := ⟨AlgEquiv.refl, fun _ => rfl⟩
  comp f g := ⟨f.toAlgEquiv.trans g.toAlgEquiv, fun a => by
    rw [AlgEquiv.trans_apply, g.form_apply, f.form_apply]⟩
  id_comp _ := Hom.ext (AlgEquiv.ext fun _ => rfl)
  comp_id _ := Hom.ext (AlgEquiv.ext fun _ => rfl)
  assoc _ _ _ := Hom.ext (AlgEquiv.ext fun _ => rfl)

noncomputable def pi {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : ι → CommFrobeniusAlgebra.{u, v} K) : CommFrobeniusAlgebra.{u, v} K where
  carrier := ∀ i, A i
  form := LinearMap.lsum K (fun i => A i) K fun i => (A i).form
  isFrobeniusForm := by
    have : ∀ i, Module.Finite K (A i) := fun i => (A i).isFrobeniusForm.finite
    refine ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => funext fun i => ?_⟩
    have hJ := (A i).isFrobeniusForm.eq_bot_of_le_ker (Ideal.span {x i}) fun y hy => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      have h := hI _ (I.mul_mem_left (Pi.single i c) hx)
      simp only [LinearMap.lsum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_sum, LinearMap.coe_comp, LinearMap.coe_proj, Finset.sum_apply,
        Function.comp_apply, Function.eval, Pi.mul_apply] at h
      rwa [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul, map_zero])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same] at h
    exact Ideal.mem_bot.1 (hJ ▸ Ideal.subset_span rfl)

end CommFrobeniusAlgebra
