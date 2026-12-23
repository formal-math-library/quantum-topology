/-
Sanity checks for the bimodule map of a central vector.
-/
import Canon.Published2.CentralVector
import Canon.Subfactor.CentralVectors
import Mathlib.Data.Matrix.Basis

/-!
# The bimodule map of a central vector: sanity checks

* The map sends `1` to the central vector, and every bimodule map out of `A` comes from exactly one
  central vector.
* For `V = A` the maps are the multiplications by central elements.  A matrix unit off the diagonal
  is not the value at `1` of a bimodule map.
* The central vectors of the tensor powers of a subalgebra give bimodule maps.
-/

namespace Published2.CentralVector.Tests

open scoped TensorProduct
open MulOpposite

attribute [local instance] TensorProduct.Algebra.module

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V]
  [Module (A ⊗[k] Aᵐᵒᵖ) V]

/-- The map sends `1` to the central vector. -/
theorem bimoduleHom_one (t : V)
    (ht : ∀ a : A, (a ⊗ₜ[k] op (1 : A)) • t = ((1 : A) ⊗ₜ[k] op a) • t) :
    bimoduleHom t ht 1 = t :=
  one_smul (A ⊗[k] Aᵐᵒᵖ) t

/-- The map of the vector `3` of the bimodule `ℤ` sends `2` to `6`. -/
theorem bimoduleHom_three
    (h : ∀ a : ℤ, (a ⊗ₜ[ℤ] op (1 : ℤ)) • (3 : ℤ) = ((1 : ℤ) ⊗ₜ[ℤ] op a) • (3 : ℤ)) :
    bimoduleHom (3 : ℤ) h 2 = 6 := by
  refine (TensorProduct.Algebra.smul_def (2 : ℤ) (op (1 : ℤ)) (3 : ℤ)).trans ?_
  norm_num

/-- Every bimodule map out of `A` is that of exactly one central vector. -/
theorem existsUnique_bimoduleHom_eq (f : A →ₗ[A ⊗[k] Aᵐᵒᵖ] V) :
    ∃! t : V, ∃ ht : ∀ a : A, (a ⊗ₜ[k] op (1 : A)) • t = ((1 : A) ⊗ₜ[k] op a) • t,
      bimoduleHom t ht = f := by
  have h : ∀ a b : A, (a ⊗ₜ[k] op b) • f 1 = f (a * b) := fun a b => by
    rw [← map_smul, TensorProduct.Algebra.smul_def, op_smul_eq_mul, one_mul, smul_eq_mul]
  refine ⟨f 1, ⟨fun a => by rw [h, h, mul_one, one_mul], LinearMap.ext fun a => ?_⟩, ?_⟩
  · exact (h a 1).trans (by rw [mul_one])
  · rintro t ⟨ht, rfl⟩
    exact (bimoduleHom_one t ht).symm

/-- For `A` itself these are the multiplications by the central elements. -/
theorem bimoduleHom_self (z : A) (hz : ∀ a : A, a * z = z * a) (a : A) :
    bimoduleHom (k := k) z (fun a => by simpa [TensorProduct.Algebra.smul_def] using hz a) a =
      z * a := by
  rw [← hz a]
  exact (TensorProduct.Algebra.smul_def a (op (1 : A)) z).trans
    (by rw [op_one, one_smul, smul_eq_mul])

/-- No bimodule map of the matrices sends `1` to a matrix unit off the diagonal. -/
theorem ne_single (f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ]
      (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ] Matrix (Fin 2) (Fin 2) ℚ) :
    f 1 ≠ Matrix.single 0 1 1 := by
  obtain ⟨t, ⟨ht, rfl⟩, -⟩ := existsUnique_bimoduleHom_eq f
  intro h
  rw [bimoduleHom_one] at h
  subst h
  have h := ht (Matrix.single 0 0 1)
  rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def] at h
  have := congrFun₂ h 0 1
  simp at this

/-- The central vectors of the tensor power `M ⊗_N ⋯ ⊗_N M` give maps of `N`-`N` bimodules. -/
theorem exists_bimoduleHom_of_mem_centralVectors {M : Type*} [Ring M] [Algebra ℂ M]
    (N : Subalgebra ℂ M) (k : ℕ+) (t : Subfactor.TensorPower N k)
    (ht : t ∈ Subfactor.TensorPower.centralVectors N k) :
    ∃ ht', ∀ n : N, bimoduleHom (k := ℂ) (A := N) t ht' n = ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t :=
  ⟨fun n => ht n, fun _ => rfl⟩

end Published2.CentralVector.Tests
