import Canon.RepresentationTheory.Lie.Localization.Twist
import Mathlib.RingTheory.Kaehler.Polynomial

open scoped TensorProduct
open DModule Polynomial

universe u v

section Twist

variable {A : Type u} [CommRing A] {Λ : Type v} [Ring Λ] [Module A Λ] [SMulCommClass A Λ Λ]
  {V : Type*} [AddCommGroup V] [Module Λ V]

/-- `O(µ) ⊗ V → V(µ)`: every `l ∈ O(µ)` and `v ∈ V` give the element `x ⊗ φ ↦ x φ(l) v` of
`V(µ) = Hom_{D_λ}(D_λ ⊗ O(µ)^∨, V)` (the image of `l ⊗ v`). -/
theorem twist_exists_tmul {L : Type*} [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (l : L) (v : V) : ∃ f : twist A Λ L V,
      ∀ (x : Λ) (φ : Module.Dual A L), f (x ⊗ₜ φ) = (x * (φ l • (1 : Λ))) • v := by
  let g : Λ →+ Module.Dual A L →+ V :=
    { toFun := fun x =>
        { toFun := fun φ => (x * (φ l • (1 : Λ))) • v
          map_zero' := by simp
          map_add' := fun φ ψ => by simp [add_smul, mul_add] }
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_smul] }
  have hg : ∀ (a : A) (x : Λ) (φ : Module.Dual A L), g (a • x) φ = g x (a • φ) := by
    intro a x φ
    have e1 : a • x = x * (a • (1 : Λ)) := by rw [mul_smul_comm, mul_one]
    have e2 : (a • (1 : Λ)) * (φ l • (1 : Λ)) = (a * φ l) • (1 : Λ) := by
      rw [mul_smul_comm, mul_one, smul_smul, mul_comm (φ l) a]
    show ((a • x) * (φ l • (1 : Λ))) • v = (x * ((a • φ) l • (1 : Λ))) • v
    rw [e1, mul_assoc, e2, LinearMap.smul_apply, smul_eq_mul]
  let F := TensorProduct.liftAddHom g hg
  refine ⟨{ toFun := F, map_add' := F.map_add, map_smul' := fun y n => ?_ }, fun x φ => rfl⟩
  simp only [RingHom.id_apply]
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul x φ =>
    rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
    show ((y • x) * (φ l • (1 : Λ))) • v = y • ((x * (φ l • (1 : Λ))) • v)
    rw [smul_eq_mul, mul_assoc, mul_smul]
  | add n m hn hm => rw [smul_add, map_add, map_add, hn, hm, smul_add]

/-- `µ = 0`: `V(0) = V`, the evaluation `f ↦ f(1 ⊗ id)` of `V(0) = Hom_{D_λ}(D_λ ⊗ O_X^∨, V)` at
the generator is bijective. -/
theorem twist_self_eval_bijective :
    Function.Bijective fun f : twist A Λ A V =>
      f ((1 : Λ) ⊗ₜ (LinearMap.id : Module.Dual A A)) := by
  constructor
  · intro f g h
    have h' : f ((1 : Λ) ⊗ₜ (LinearMap.id : Module.Dual A A)) =
        g ((1 : Λ) ⊗ₜ (LinearMap.id : Module.Dual A A)) := h
    have key : ∀ n : twistInduced A Λ A,
        ∃ y : Λ, n = y • ((1 : Λ) ⊗ₜ[A] (LinearMap.id : Module.Dual A A)) := by
      intro n
      induction n using TensorProduct.induction_on with
      | zero => exact ⟨0, (zero_smul _ _).symm⟩
      | tmul x φ =>
        refine ⟨x * (φ 1 • (1 : Λ)), ?_⟩
        rw [← TensorProduct.tmul_eq_smul_one_tmul, mul_smul_comm, mul_one, TensorProduct.smul_tmul]
        congr 1
        ext
        simp
      | add n m hn hm =>
        obtain ⟨y, rfl⟩ := hn
        obtain ⟨z, rfl⟩ := hm
        exact ⟨y + z, (add_smul _ _ _).symm⟩
    refine LinearMap.ext fun n => ?_
    obtain ⟨y, rfl⟩ := key n
    rw [map_smul, map_smul, h']
  · intro v
    obtain ⟨f, hf⟩ := twist_exists_tmul (A := A) (Λ := Λ) (L := A) (1 : A) v
    exact ⟨f, by simp [hf]⟩

/-- `O_X` acts on `V(µ)` through `O_X → D_λ`: `(a f)(1 ⊗ φ) = a · f(1 ⊗ φ)`. -/
theorem twist_smul_apply {L : Type*} [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (a : A) (f : twist A Λ L V) (φ : Module.Dual A L) :
    (a • f) ((1 : Λ) ⊗ₜ φ) = (a • (1 : Λ)) • f ((1 : Λ) ⊗ₜ φ) := by
  show f (a • ((1 : Λ) ⊗ₜ[A] φ)) = _
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_eq_smul_one_tmul (a • (1 : Λ)) φ, map_smul]

end Twist

section RelativeLineBundle

variable (A : Type u) [CommRing A]

/-- `T_e = O_{Z_e}` (`Z_e → X` an isomorphism, `ρ - eρ = 0`): for `B = A`, the relative
anticanonical module is free of rank one. -/
theorem relativeAnticanonical_self [Nontrivial A] :
    Nonempty (Algebra.relativeAnticanonical A A ≃ₗ[A] A) := by
  have : Subsingleton Ω[A⁄A] := KaehlerDifferential.subsingleton_of_surjective A A
    fun a => ⟨a, rfl⟩
  have h : Module.finrank A Ω[A⁄A] = 0 := Module.finrank_zero_of_subsingleton
  unfold Algebra.relativeAnticanonical Algebra.relativeTopForms
  rw [h]
  exact ⟨(exteriorPower.zeroEquiv A Ω[A⁄A]).symm.dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf A A A⟩

/-- Relative dimension one (the chart `Spec A[X] → Spec A` of a `ℙ¹`-bundle `Z_s → X`): `T` is the
relative tangent line, containing `∂/∂X`, which pairs to `1` with the top form `dX`. -/
theorem relativeAnticanonical_polynomial [Nontrivial A] :
    ∃ t : Algebra.relativeAnticanonical A A[X],
      t (exteriorPower.ιMulti A[X] (Module.finrank A[X] Ω[A[X]⁄A])
        fun _ => KaehlerDifferential.D A A[X] X) = 1 := by
  have h : Module.finrank A[X] Ω[A[X]⁄A] = 1 := by
    rw [(KaehlerDifferential.polynomialEquiv A).finrank_eq, Module.finrank_self]
  unfold Algebra.relativeAnticanonical Algebra.relativeTopForms
  rw [h]
  exact ⟨(KaehlerDifferential.polynomialEquiv A).toLinearMap ∘ₗ
    (exteriorPower.oneEquiv A[X] Ω[A[X]⁄A]).toLinearMap, by simp [exteriorPower.oneEquiv_ιMulti]⟩

end RelativeLineBundle

