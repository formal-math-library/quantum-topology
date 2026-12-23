/-
Tests for the antilinear antiautomorphism `τ` of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Published3.QuantumGroup.TauAntiautomorphism
import Canon.QuantumGroup.UqAntiInvolution.Sanity
import Canon.QuantumGroup.UqBar.Sanity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.TauAntiautomorphism

/-!
# Tests for the antiautomorphism `τ`

* `τ` reverses products, is bijective, has the stated values on the generators and is determined by
  them.
* `τ (τ (E_i)) = K̃_i E_i K̃_i`: it is not an involution.
* A form on a module, antilinear in the first variable and linear in the second, for which the
  generators are adjoint to their images under `τ`, satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for all `u`.
* For `sl₂` it is `Uqsl2.tau`.
-/

namespace Published3.QuantumGroup.TauAntiautomorphismSanity

open _root_.QuantumGroup Uq.BarInvolutionSanity Uq.AntiInvolutionSanity
open Udot (indeterminate)

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- `τ` is the linear antiinvolution followed by the bar involution. -/
theorem tau_apply (x : Uq (RatFunc ℚ) indeterminate R) :
    tau R x = Uq.barInvolution R (Uq.antiInvolution (RatFunc ℚ) indeterminate R x) :=
  rfl

/-- `τ` fixes `1` and reverses products. -/
theorem tau_mul : tau R 1 = 1 ∧ ∀ x y, tau R (x * y) = tau R y * tau R x := by
  refine ⟨?_, fun x y => ?_⟩
  · rw [tau_apply, antiInvolution_one, map_one]
  · rw [tau_apply, antiInvolution_mul, map_mul]
    rfl

/-- `τ` is bijective. -/
theorem tau_bijective : Function.Bijective (tau R) :=
  (barInvolution_bijective R).comp (antiInvolution_bijective _ R)

/-- The involution of the field inverts the powers of `q`. -/
theorem ratFuncBar_pow (n : ℕ) : ratFuncBar ((indeterminate ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
    ((indeterminate ^ n)⁻¹ : (RatFunc ℚ)ˣ) := by
  have h : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (indeterminate ^ n) =
      (indeterminate ^ n)⁻¹ := by
    rw [map_pow, Uq.units_map_ratFuncBar_indeterminate, inv_pow]
  exact congrArg Units.val h

/-- The values of `τ` on the generators. -/
theorem tau_generators :
    (∀ i, tau R (Uq.E (RatFunc ℚ) indeterminate R i) =
        (((indeterminate ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.K (RatFunc ℚ) indeterminate R (-R.root i) * Uq.F (RatFunc ℚ) indeterminate R i)) ∧
      (∀ i, tau R (Uq.F (RatFunc ℚ) indeterminate R i) =
        (((indeterminate ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.K (RatFunc ℚ) indeterminate R (R.root i) * Uq.E (RatFunc ℚ) indeterminate R i)) ∧
      ∀ μ, tau R (Uq.K (RatFunc ℚ) indeterminate R μ) = Uq.K (RatFunc ℚ) indeterminate R (-μ) := by
  obtain ⟨hE, hF, hK⟩ := antiInvolution_generators indeterminate R
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [tau_apply, hE, barInvolution_smul, map_mul, barInvolution_K, barInvolution_F,
      ratFuncBar_pow]
  · rw [tau_apply, hF, barInvolution_smul, map_mul, barInvolution_K, barInvolution_E, neg_neg,
      ratFuncBar_pow]
  · rw [tau_apply, hK, barInvolution_K]

/-- `τ` is determined by its properties and its values on the generators. -/
theorem eq_tau (f : Uq (RatFunc ℚ) indeterminate R →ₛₗ[ratFuncBar] Uq (RatFunc ℚ) indeterminate R)
    (h1 : f 1 = 1) (hmul : ∀ x y, f (x * y) = f y * f x)
    (hE : ∀ i, f (Uq.E _ indeterminate R i) = tau R (Uq.E _ indeterminate R i))
    (hF : ∀ i, f (Uq.F _ indeterminate R i) = tau R (Uq.F _ indeterminate R i))
    (hK : ∀ μ, f (Uq.K _ indeterminate R μ) = tau R (Uq.K _ indeterminate R μ)) : f = tau R := by
  ext x
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, map_smulₛₗ, h1, (tau_mul R).1]
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [hmul, (tau_mul R).2, hx, hy]

/-- `τ (τ (E_i)) = K̃_i E_i K̃_i`, so `τ` is not an involution. -/
theorem tau_tau_E (i : I) : tau R (tau R (Uq.E (RatFunc ℚ) indeterminate R i)) =
    Uq.K (RatFunc ℚ) indeterminate R (R.root i) * Uq.E (RatFunc ℚ) indeterminate R i *
      Uq.K (RatFunc ℚ) indeterminate R (R.root i) := by
  obtain ⟨hE, hF, hK⟩ := tau_generators R
  rw [hE, map_smulₛₗ, (tau_mul R).2, hK, hF, neg_neg, smul_mul_assoc, smul_smul,
    Units.val_inv_eq_inv_val, map_inv₀, ratFuncBar_pow]
  simp

/-- A form for which the generators are adjoint to their images under `τ` is contravariant:
`⟨u x, y⟩ = ⟨x, τ(u) y⟩` for all `u`. -/
theorem form_tau {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (ρ : Uq (RatFunc ℚ) indeterminate R →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M)
    (B : M →ₛₗ[ratFuncBar] M →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hE : ∀ i x y, B (ρ (Uq.E _ indeterminate R i) x) y =
      B x (ρ (tau R (Uq.E _ indeterminate R i)) y))
    (hF : ∀ i x y, B (ρ (Uq.F _ indeterminate R i) x) y =
      B x (ρ (tau R (Uq.F _ indeterminate R i)) y))
    (hK : ∀ μ x y, B (ρ (Uq.K _ indeterminate R μ) x) y =
      B x (ρ (tau R (Uq.K _ indeterminate R μ)) y))
    (u : Uq (RatFunc ℚ) indeterminate R) (x y : M) : B (ρ u x) y = B x (ρ (tau R u) y) := by
  induction u using Uq.induction_on generalizing x y with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smulₛₗ, (tau_mul R).1, map_smul,
      map_one]
    simp
  | E i => exact hE i x y
  | F i => exact hF i x y
  | K μ => exact hK μ x y
  | add u w hu hw =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
      LinearMap.add_apply, hu, hw]
  | mul u w hu hw =>
    rw [map_mul, (tau_mul R).2, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu, hw]

/-- For `sl₂`, with one index of symmetrizer `1`, `τ` is the antiautomorphism `Uqsl2.tau`. -/
theorem exists_algEquiv_uqsl2 (C : CartanDatum Unit) (hC : C.cartan = .of fun _ _ => 2)
    (hd : C.d = 1) :
    ∃ e : Uqsl2 Uqsl2.indeterminate ≃ₐ[RatFunc ℚ]
        Uq (RatFunc ℚ) indeterminate (RootDatum.rootLattice C),
      ∀ x, tau _ (e x) = e (Uqsl2.tau x) := by
  obtain ⟨e, hE, hF, hK, hK'⟩ : ∃ e : Uqsl2 Uqsl2.indeterminate ≃ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) indeterminate (RootDatum.rootLattice C),
      e (UqAt.gen _ 1 _ (.E ())) = Uq.E _ _ _ () ∧ e (UqAt.gen _ 1 _ (.F ())) = Uq.F _ _ _ () ∧
        e (UqAt.gen _ 1 _ (.K ())) = Uq.K _ _ _ (Finsupp.single () 1) ∧
        e (UqAt.gen _ 1 _ (.Kinv ())) = Uq.K _ _ _ (-Finsupp.single () 1) := by
    obtain ⟨A, d, h1, h2, h3, h4⟩ := C
    obtain rfl : A = .of fun _ _ => 2 := hC
    obtain rfl : d = 1 := hd
    obtain ⟨e, he⟩ := Uq.exists_algEquiv_uqAt
      (⟨.of fun _ _ => 2, 1, h1, h2, h3, h4⟩ : CartanDatum Unit) indeterminate fun i => by
        simpa [sub_eq_zero] using Uq.indeterminate_ne_inv
    exact ⟨e, he ()⟩
  refine ⟨e, fun x => ?_⟩
  obtain ⟨tE, tF, tK⟩ := tau_generators (RootDatum.rootLattice C)
  have hp : (RootDatum.rootLattice C).pairing () ((RootDatum.rootLattice C).root ()) = 2 := by
    simp [RootDatum.rootLattice, hC, hd]
  have hc : (((indeterminate ^ C.d ())⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((indeterminate ^ (2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := by
    rw [hd, ← Units.val_mul, Pi.one_apply, pow_one, zpow_ofNat, sq, inv_mul_cancel_left]
    rfl
  have h : Uqsl2.IsTauAntiautomorphism fun x => e.symm (tau _ (e x)) := by
    refine ⟨?_, fun x y => ?_, fun f x => ?_, fun x y => ?_, ?_, ?_, ?_⟩
    · exact e.symm.bijective.comp ((tau_bijective _).comp e.bijective)
    · simp
    · simp
    · simp [(tau_mul _).2]
    · rw [e.symm_apply_eq, hE, tE, map_smul, map_mul, hF, hK', Uq.K_mul_F, smul_smul, map_neg, hp,
        neg_neg, hc]
      rfl
    · rw [e.symm_apply_eq, hF, tF, map_smul, map_mul, hE, hK, Uq.K_mul_E, smul_smul, hp, hc]
      rfl
    · rw [e.symm_apply_eq, hK, tK, hK']
  have h' := Uqsl2.existsUnique_isTauAntiautomorphism.choose_spec.2 _ h
  rw [← e.symm_apply_eq]
  exact congrFun h' x

end Published3.QuantumGroup.TauAntiautomorphismSanity
