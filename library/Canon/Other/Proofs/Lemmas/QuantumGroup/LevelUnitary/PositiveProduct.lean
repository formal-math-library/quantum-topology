import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormObject
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The product of two positive forms

Without an R-matrix the product pairing of two positive definite Hermitian forms is the one of
their Kronecker product, so it is positive definite.

## Main statements

* `Canon.FinDimModule.re_flipPairing_comm_pos`
-/

noncomputable section

open Module ComplexConjugate ComplexOrder Matrix
open scoped TensorProduct Kronecker

namespace Canon.FinDimModule

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private lemma apply_eq_dotProduct {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    (Q : V →ₗ⋆[ℂ] Module.Dual ℂ V) (v w : V) :
    Q v w = star ⇑(b.repr v) ⬝ᵥ (Matrix.of fun i j => Q (b i) (b j)) *ᵥ ⇑(b.repr w) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smulₛₗ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply,
    RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma posDef_gram {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    {G : V →ₗ⋆[ℂ] Module.Dual ℂ V} (hG : ∀ x y, conj (G x y) = G y x)
    (hpos : ∀ x, x ≠ 0 → 0 < (G x x).re) : (Matrix.of fun i j => G (b i) (b j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => hG _ _) fun x hx => ?_
  obtain ⟨v, rfl⟩ : ∃ v : V, ⇑(b.repr v) = x :=
    ⟨b.equivFun.symm x, b.equivFun.apply_symm_apply x⟩
  rw [← apply_eq_dotProduct b G, Complex.lt_def]
  refine ⟨hpos v fun h => hx (by simp [h]), ?_⟩
  have := congrArg Complex.im (hG v v)
  simp only [Complex.conj_im] at this
  simp only [Complex.zero_im]
  linarith

/-- The product of two positive definite Hermitian forms is positive definite. -/
theorem re_flipPairing_comm_pos [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {G : V →ₗ⋆[ℂ] Module.Dual ℂ V} (hG : ∀ x y, conj (G x y) = G y x)
    (hGpos : ∀ x, x ≠ 0 → 0 < (G x x).re) {K : W →ₗ⋆[ℂ] Module.Dual ℂ W}
    (hK : ∀ x y, conj (K x y) = K y x) (hKpos : ∀ x, x ≠ 0 → 0 < (K x x).re) {v : V ⊗[ℂ] W}
    (hv : v ≠ 0) : 0 < (flipPairing G K v (TensorProduct.comm ℂ V W v)).re := by
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let Q : V ⊗[ℂ] W →ₗ⋆[ℂ] Module.Dual ℂ (V ⊗[ℂ] W) :=
    (TensorProduct.comm ℂ V W).toLinearMap.dualMap.comp (flipPairing G K)
  have h := ((posDef_gram b hG hGpos).kronecker (posDef_gram c hK hKpos)).dotProduct_mulVec_pos
    (x := ⇑((b.tensorProduct c).repr v)) fun h => hv ((b.tensorProduct c).repr.map_eq_zero_iff.1
      (DFunLike.coe_injective h))
  show 0 < (Q v v).re
  rw [apply_eq_dotProduct (b.tensorProduct c) Q]
  have e : (Matrix.of fun p q => Q (b.tensorProduct c p) (b.tensorProduct c q)) =
      (Matrix.of fun i j => G (b i) (b j)) ⊗ₖ (Matrix.of fun i j => K (c i) (c j)) :=
    Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by simp [Q, flipPairing_tmul, mul_comm]
  rw [e]
  exact (Complex.lt_def.1 h).1

end Canon.FinDimModule

end
