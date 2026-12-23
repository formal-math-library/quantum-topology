import Canon.Other.Proofs.Skein.BasedQuantumTorus
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# Embeddings of Chekhov–Fock algebras induced by gluing

When a triangulated surface is glued from one or two pieces, every edge of a piece lies over an edge
of the glued surface. Pulling exponent vectors back along this map of edges sends the torus of the
glued surface to the torus of the piece, or to the tensor product of the tori of the pieces.
-/

open scoped TensorProduct

namespace Canon

namespace BasedQuantumTorus

variable {R : Type*} [CommRing R] {ι κ κ₁ κ₂ : Type*}
  [Fintype ι] [Fintype κ] [Fintype κ₁] [Fintype κ₂]
  (u : Rˣ) (L : Matrix ι ι ℤ)

/-- The linear map between quantum tori that pulls exponent vectors back along a map of index
sets: for a surface glued to itself, the Weyl monomial of the glued surface with exponents `a` goes
to the Weyl monomial with exponent `a (π e)` at every edge `e` of the surface before gluing.


-/
noncomputable def gluingMap (u' : Rˣ) (L' : Matrix κ κ ℤ) (π : κ → ι) :
    BasedQuantumTorus u L →ₗ[R] BasedQuantumTorus u' L' :=
  (basis u L).constr R fun a => monomial u' L' (a ∘ π)

/-- The linear map from a quantum torus to a tensor product of two that pulls exponent vectors
back along two maps of index sets: for a surface glued from two pieces, the generator of a glued
edge goes to the tensor product of the generators of the two edges over it, and the generator of
any other edge to that of the edge over it, tensored with one.


-/
noncomputable def gluingMapTensor (u₁ : Rˣ) (L₁ : Matrix κ₁ κ₁ ℤ) (u₂ : Rˣ)
    (L₂ : Matrix κ₂ κ₂ ℤ) (π₁ : κ₁ → ι) (π₂ : κ₂ → ι) :
    BasedQuantumTorus u L →ₗ[R] BasedQuantumTorus u₁ L₁ ⊗[R] BasedQuantumTorus u₂ L₂ :=
  (basis u L).constr R fun a => monomial u₁ L₁ (a ∘ π₁) ⊗ₜ[R] monomial u₂ L₂ (a ∘ π₂)

/-- The linear map from a quantum torus to the tensor product of a finite family of tori that
pulls exponent vectors back along maps of index sets: for a surface cut into several pieces, the
Weyl monomial with exponents `a` goes to the tensor product over the pieces `k` of the Weyl
monomials with exponent `a (π k e)` at each edge `e` of the piece.


-/
noncomputable def gluingMapPi {n : Type*} [Fintype n] {κ : n → Type*} [∀ k, Fintype (κ k)]
    (u' : Rˣ) (L' : ∀ k, Matrix (κ k) (κ k) ℤ) (π : ∀ k, κ k → ι) :
    BasedQuantumTorus u L →ₗ[R] ⨂[R] k, BasedQuantumTorus u' (L' k) :=
  (basis u L).constr R fun a => PiTensorProduct.tprod R fun k => monomial u' (L' k) (a ∘ π k)

@[simp]
theorem gluingMap_monomial (u' : Rˣ) (L' : Matrix κ κ ℤ) (π : κ → ι) (a : ι → ℤ) :
    gluingMap u L u' L' π (monomial u L a) = monomial u' L' (a ∘ π) := by
  rw [gluingMap, ← basis_apply, Module.Basis.constr_basis]

@[simp]
theorem gluingMapTensor_monomial (u₁ : Rˣ) (L₁ : Matrix κ₁ κ₁ ℤ) (u₂ : Rˣ)
    (L₂ : Matrix κ₂ κ₂ ℤ) (π₁ : κ₁ → ι) (π₂ : κ₂ → ι) (a : ι → ℤ) :
    gluingMapTensor u L u₁ L₁ u₂ L₂ π₁ π₂ (monomial u L a) =
      monomial u₁ L₁ (a ∘ π₁) ⊗ₜ[R] monomial u₂ L₂ (a ∘ π₂) := by
  rw [gluingMapTensor, ← basis_apply, Module.Basis.constr_basis]

@[simp]
theorem gluingMapPi_monomial {n : Type*} [Fintype n] {κ : n → Type*} [∀ k, Fintype (κ k)]
    (u' : Rˣ) (L' : ∀ k, Matrix (κ k) (κ k) ℤ) (π : ∀ k, κ k → ι) (a : ι → ℤ) :
    gluingMapPi u L u' L' π (monomial u L a) =
      PiTensorProduct.tprod R fun k => monomial u' (L' k) (a ∘ π k) := by
  rw [gluingMapPi, ← basis_apply, Module.Basis.constr_basis]

end BasedQuantumTorus

end Canon
