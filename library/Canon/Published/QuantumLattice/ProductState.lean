/-
Pure product states of quantum lattice systems.
-/
import Canon.Quantum.Lattice.OnSite

/-!
# Pure product states

A unit vector `ξ x` at every site `x` of a quantum lattice system gives a vector state at every
site. The tensor product of these states is a pure state of the quasi-local algebra.

## Main definitions

* `Published.QuantumLattice.IsPureProductState hι ξ ω`: the functional `ω` is the pure product state
  of the unit vectors `ξ`.
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The functional `ω` on the quasi-local algebra is the **pure product state** of the vectors `ξ`,
where `ξ x` belongs to the space `ℂ ^ d x` of the site `x`: it is the state whose value at a tensor
product `⊗ a x` of operators at the sites of a finite volume is the product of the numbers
`⟨ξ x, a x ξ x⟩`. The value at the identity shows that the vectors are unit vectors.

See more: ogata-h-3-g p.7
Convention: any set of sites and any finite-dimensional spaces at the sites, where the source has the square lattice and one dimension at least two; inner products are linear in the second argument. -/
structure IsPureProductState (_hι : IsQuasiLocalAlgebra d ι)
    (ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- The functional is a state. -/
  isState : CStarAlgebra.IsState ω
  /-- The value at a tensor product of operators at the sites is the product of the values. -/
  apply_productOp : ∀ (X : Finset V) (a : ∀ x : X, Matrix (Fin (d x)) (Fin (d x)) ℂ),
    ω (ι X (productOp a)) = ∏ x : X, inner ℂ (ξ x) (Matrix.toEuclideanCLM (𝕜 := ℂ) (a x) (ξ x))

end Published.QuantumLattice
