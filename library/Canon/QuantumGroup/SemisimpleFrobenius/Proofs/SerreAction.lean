/-
The action of Serre's Lie algebra given by a map that kills the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.OrderRelations
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Lift

/-!
# From maps killing the small quantum group to Serre's Lie algebra

A map `φ` out of the restricted quantum group that kills `E_i`, `F_i` and `K_μ - 1` gives a
homomorphism of Lie algebras out of Serre's Lie algebra of the Cartan matrix, sending `e_i`,
`f_i`, `h_i` to `φ E_i^(ℓ)`, `φ F_i^(ℓ)`, `φ [K_i; 0 choose ℓ]`.

* `QuantumGroup.RestrictedUq.KillsSmall.isSerreFamily`: Serre's relations.
* `QuantumGroup.RestrictedUq.KillsSmall.lieHom` and its values on the generators.
-/

noncomputable section

open Canon.SerreAlgebra

namespace QuantumGroup.RestrictedUq.KillsSmall

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {A : Type*} [Ring A]
  [Algebra k A] {φ : RestrictedUq R k ζ →ₐ[k] A} {ℓ : ℕ} (hφ : KillsSmall φ ℓ)

include hφ

omit [DecidableEq I] in
/-- The images of `[K_i; 0 choose ℓ]`, `E_i^(ℓ)`, `F_i^(ℓ)` satisfy Serre's relations. -/
theorem isSerreFamily :
    IsSerreFamily C.cartan A (fun i => φ (kBinomial R k ζ i 0 ℓ))
      (fun i => φ (E R k ζ i ℓ)) (fun i => φ (F R k ζ i ℓ)) := by
  have key : ∀ (x y : A) (n : ℕ), ((fun z => ⁅x, z⁆)^[n]) y =
      ((LinearMap.mulLeft k x - LinearMap.mulRight k x) ^ n) y := by
    intro x y n
    rw [Module.End.pow_apply]
    refine congrFun (congrArg (·^[n]) (funext fun z => ?_)) y
    rw [Ring.lie_def]
    rfl
  have hsucc : ∀ {i j : I}, i ≠ j → (-C.cartan i j).toNat + 1 = C.serreExp i j := by
    intro i j hij
    have := C.cartan_nonpos i j hij
    rw [CartanDatum.serreExp]
    omega
  refine ⟨fun i j => ?_, fun i => ?_, fun i j hij => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [Ring.lie_def, sub_eq_zero]
    exact hφ.commute_h i j
  · rw [Ring.lie_def, hφ.e_mul_f, add_sub_cancel_left]
  · rw [Ring.lie_def, e_mul_f_of_ne hij, sub_self]
  · rw [Ring.lie_def, hφ.h_mul_e, mul_add, add_sub_cancel_left, ← Algebra.commutes,
      ← Algebra.smul_def, Int.cast_smul_eq_zsmul]
  · rw [Ring.lie_def, hφ.h_mul_f, mul_sub, sub_sub_cancel_left, ← Algebra.commutes,
      ← Algebra.smul_def, Int.cast_smul_eq_zsmul]
  · rcases eq_or_ne i j with rfl | hij
    · rw [C.cartan_diag, Ring.lie_def, sub_self]
      rfl
    · have h := hφ.serre_e hij
      rw [← hsucc hij, ← key, Function.iterate_succ_apply] at h
      exact h
  · rcases eq_or_ne i j with rfl | hij
    · rw [C.cartan_diag, Ring.lie_def, sub_self]
      rfl
    · have h := hφ.serre_f hij
      rw [← hsucc hij, ← key, Function.iterate_succ_apply] at h
      exact h

/-- The homomorphism out of Serre's Lie algebra given by `φ`. -/
def lieHom : Matrix.ToLieAlgebra k C.cartan →ₗ⁅k⁆ A :=
  lift hφ.isSerreFamily

/-- The value on `e_i`. -/
theorem lieHom_genE (i : I) : hφ.lieHom (genE k C.cartan i) = φ (E R k ζ i ℓ) :=
  (lift_gen hφ.isSerreFamily i).2.1

/-- The value on `f_i`. -/
theorem lieHom_genF (i : I) : hφ.lieHom (genF k C.cartan i) = φ (F R k ζ i ℓ) :=
  (lift_gen hφ.isSerreFamily i).2.2

/-- The value on `h_i`. -/
theorem lieHom_genH (i : I) : hφ.lieHom (genH k C.cartan i) = φ (kBinomial R k ζ i 0 ℓ) :=
  (lift_gen hφ.isSerreFamily i).1

end QuantumGroup.RestrictedUq.KillsSmall

end
