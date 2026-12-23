/-
Kashina's conjecture for cocommutative and for commutative semisimple Hopf algebras.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.Triangular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Special cases of Kashina's conjecture

* `ConjectureProofs.Kashina.exponent_dvd_finrank_of_isCocomm`: a cocommutative semisimple
  complex Hopf algebra is triangular for `1 ⊗ 1`, so its exponent divides its dimension.
* `ConjectureProofs.Kashina.exponent_dvd_finrank_of_commRing`: on a commutative semisimple
  complex Hopf algebra the points form a group of order the dimension, and the `m`-th Sweedler
  power is evaluated at a point `φ` as the evaluation at `φ ^ m`.
-/

open Coalgebra TensorProduct WithConv

namespace ConjectureProofs.Kashina

/-- In a cocommutative Hopf algebra `1 ⊗ 1` is a triangular structure. -/
theorem isTriangular_one {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [IsCocomm k H] :
    Hopf.IsTriangular k (1 : H ⊗[k] H) where
  isUnit := isUnit_one
  mul_comul x := by rw [Coalgebra.comm_comul, one_mul, mul_one]
  comul_fst := by
    change Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) 1 = _
    rw [map_one, map_one, map_one, mul_one]
  comul_snd := by
    change (Algebra.TensorProduct.assoc k k k H H H).symm
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) 1) = _
    rw [map_one, map_one, map_one, map_one, mul_one]
  flip_mul := by
    rw [mul_one, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]

/-- Kashina's conjecture for a cocommutative Hopf algebra. -/
theorem exponent_dvd_finrank_of_isCocomm
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [IsCocomm ℂ H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, Hopf.sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      Hopf.exponent ℂ H ∣ Module.finrank ℂ H :=
  Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular_proved
    (1 : H ⊗[ℂ] H) isTriangular_one

section Commutative

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
/-- A point evaluates the `m`-th convolution power of the identity as its own `m`-th power. -/
theorem point_convPow_id (φ : WithConv (H →ₐ[ℂ] ℂ)) (m : ℕ) :
    φ.ofConv.toLinearMap ∘ₗ (toConv (LinearMap.id : H →ₗ[ℂ] H) ^ m).ofConv =
      (φ ^ m).ofConv.toLinearMap := by
  induction m with
  | zero =>
    ext h
    simp [Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, LinearMap.algHom_comp_convMul_distrib, ih]
    exact (congrArg WithConv.ofConv (AlgHom.toLinearMap_convMul (φ ^ m) φ)).symm

/-- The points of a semisimple commutative algebra of finite dimension over `ℂ` separate. -/
theorem eq_zero_of_forall_point [IsSemisimpleRing H] {x : H} (hx : ∀ φ : H →ₐ[ℂ] ℂ, φ x = 0) :
    x = 0 := by
  have h : x ∈ Ring.jacobson H := by
    rw [← Ideal.jacobson_bot, Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hM⟩
    let := Ideal.Quotient.field M
    let e : ℂ ≃ₐ[ℂ] H ⧸ M :=
      AlgEquiv.ofBijective (Algebra.ofId ℂ (H ⧸ M))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    have := hx ((e.symm : H ⧸ M →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ M))
    rw [AlgHom.comp_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (e.symm.injective (this.trans (map_zero e.symm).symm))
  rwa [IsSemisimpleRing.jacobson_eq_bot, Submodule.mem_bot] at h

/-- A semisimple commutative algebra of dimension `n` over `ℂ` has `n` points. -/
theorem natCard_points [IsSemisimpleRing H] :
    Nat.card (H →ₐ[ℂ] ℂ) = Module.finrank ℂ H := by
  refine le_antisymm (card_algHom_le_finrank ℂ H ℂ) ?_
  have := Fintype.ofFinite (H →ₐ[ℂ] ℂ)
  let ev : H →ₗ[ℂ] ((H →ₐ[ℂ] ℂ) → ℂ) := LinearMap.pi fun φ => φ.toLinearMap
  have hev : Function.Injective ev := LinearMap.ker_eq_bot.1 <|
    LinearMap.ker_eq_bot'.2 fun x hx => eq_zero_of_forall_point fun φ => congrFun hx φ
  have := LinearMap.finrank_le_finrank_of_injective hev
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

/-- Kashina's conjecture for a commutative Hopf algebra. -/
theorem exponent_dvd_finrank_of_commRing [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, Hopf.sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      Hopf.exponent ℂ H ∣ Module.finrank ℂ H := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra ℂ H)
  have : Finite (WithConv (H →ₐ[ℂ] ℂ)) := Finite.of_equiv _ (WithConv.equiv _).symm
  have hcard : Nat.card (WithConv (H →ₐ[ℂ] ℂ)) = Module.finrank ℂ H :=
    (Nat.card_congr (WithConv.equiv _)).trans natCard_points
  have h : toConv (LinearMap.id : H →ₗ[ℂ] H) ^ Module.finrank ℂ H = 1 := by
    ext x
    refine sub_eq_zero.1 (eq_zero_of_forall_point fun φ => ?_)
    have hp := LinearMap.congr_fun (point_convPow_id (toConv φ) (Module.finrank ℂ H)) x
    rw [← hcard, pow_card_eq_one'] at hp
    rw [map_sub, sub_eq_zero, LinearMap.convOne_apply, AlgHom.commutes, ← hcard]
    exact hp
  refine ⟨⟨_, Module.finrank_pos, (Hopf.convPow_id_eq_one_iff _).1 h⟩, ?_⟩
  have hexp : Hopf.exponent ℂ H = orderOf (toConv (LinearMap.id : H →ₗ[ℂ] H)) := by
    simp only [Hopf.exponent, Hopf.sweedlerPower]
    exact Hopf.sInf_convPow_id_eq_orderOf
  rw [hexp]
  exact orderOf_dvd_of_pow_eq_one h

end Commutative

end ConjectureProofs.Kashina
