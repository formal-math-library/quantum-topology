import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.QuantumInvariant.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Enhanced Yang-Baxter operators

An enhanced Yang-Baxter operator gives a representation of every braid group on tensor powers and,
through a normalised trace, a number for every braid.
-/

open TensorProduct

namespace Canon

/-- An enhanced Yang-Baxter operator `(R, μ, a, b)` on a finite free module `V`: automorphisms `R`
of `V ⊗ V` and `μ` of `V` and two units `a`, `b` of the ground ring, such that `R` satisfies the
braid form of the Yang-Baxter equation and commutes with `μ ⊗ μ`, and the partial traces over the
right factor of `R^{±1} ∘ (1 ⊗ μ)` are `a^{±1} b` times the identity.


-/
structure EnhancedYangBaxterOperator (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] where
  /-- The automorphism of `V ⊗ V`. -/
  R : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)
  /-- The automorphism of `V`. -/
  μ : V ≃ₗ[k] V
  /-- The unit that corrects for the exponent sum. -/
  a : kˣ
  /-- The unit that corrects for the number of strands. -/
  b : kˣ
  yangBaxter : R.toLinearMap.rTensor V *
      (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) * R.toLinearMap.rTensor V =
    (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) * R.toLinearMap.rTensor V *
      (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V)
  commute_map : Commute (R.toLinearMap : Module.End k (V ⊗[k] V))
    (TensorProduct.map μ.toLinearMap μ.toLinearMap)
  partialTrace_R : partialTraceRight (R.toLinearMap ∘ₗ μ.toLinearMap.lTensor V) =
    ((a * b : kˣ) : k) • (1 : Module.End k V)
  partialTrace_R_symm : partialTraceRight (R.symm.toLinearMap ∘ₗ μ.toLinearMap.lTensor V) =
    ((a⁻¹ * b : kˣ) : k) • (1 : Module.End k V)

namespace EnhancedYangBaxterOperator

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V] (e : EnhancedYangBaxterOperator k V) {n : ℕ}

theorem left_ne_right (i : Fin (n - 1)) : BraidGroup.left i ≠ BraidGroup.right i := by
  simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]

/-- The representation of the braid group `B_n` on `V^⊗n` given by the operator: the generator in
position `i` goes to `R` on the factors `i` and `i + 1`, the identity on the others.


-/
noncomputable def braidRep (n : ℕ) : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, V))ˣ :=
  BraidGroup.lift
    (fun i => Units.map (pairHom (left_ne_right i))
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.R))
    (fun i j h => Units.ext <| by
      apply pairMap_comm <;> simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff] <;> omega)
    (fun i j h => Units.ext <| by
      have hj : BraidGroup.left j = BraidGroup.right i := by
        ext; simp [BraidGroup.left, BraidGroup.right, h]
      simp only [Units.val_mul, Units.coe_map]
      convert pairMap_braid _ e.yangBaxter (left_ne_right i)
        (l := BraidGroup.right j) (by simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega)
        (by simp [BraidGroup.right, Fin.ext_iff]; omega) using 3 <;> simp [pairHom, hj] <;> rfl)

@[simp]
theorem braidRep_σ (i : Fin (n - 1)) :
    (e.braidRep n (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) =
      pairMap e.R.toLinearMap (left_ne_right i) := by
  simp [braidRep]
  rfl

/-- Turaev's number for a braid `β` on `n` strands: `a^(-w) b^(-n)` times the trace of the image of
`β` composed with `μ^⊗n`, where `w` is the exponent sum of `β`.


-/
noncomputable def invariant (β : BraidGroup n) : k :=
  ((e.a ^ (-(BraidGroup.exponentSum β).toAdd) * (e.b ^ n)⁻¹ : kˣ) : k) *
    LinearMap.trace k (⨂[k] _ : Fin n, V)
      ((e.braidRep n β : Module.End k (⨂[k] _ : Fin n, V)) *
        PiTensorProduct.map fun _ => e.μ.toLinearMap)

end EnhancedYangBaxterOperator

end Canon
