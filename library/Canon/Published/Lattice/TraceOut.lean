/-
The conditional expectation of a quasi-local algebra that traces out finitely many sites.
-/
import Canon.Quantum.Lattice.QuasiLocal

/-!
# Tracing out finitely many sites

For a finite set `X` of sites the quasi-local algebra is the tensor product of the matrix algebra
of `X` and the algebra of the other sites. Applying the normalised trace to the first factor gives
the conditional expectation onto the operators supported away from `X`.

* `Published.Lattice.traceOut` is this map.
-/

namespace Published.Lattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The conditional expectation of a quasi-local algebra onto the operators supported off the
finite set `X` of sites: the identity on the other sites, tensored with the normalised trace of
`X`. With the matrix units `e u v` of `X` and `N`, the product of the dimensions of its local
spaces, it sends `a` to `N⁻¹ ∑ e u v * a * e v u`.

See more: bmns-automorphic-equivalence-within p.10; bmns-automorphic-equivalence-within p.24
Convention: the values are taken in the whole algebra, so that an operator away from `X` is identified with its tensor product with the identity of `X`; on the operators of a finite volume `Λ` this is the source's projection to the sites of `Λ` outside `X`. -/
noncomputable def traceOut (_hι : IsQuasiLocalAlgebra d ι) (X : Finset V) : A →ₗ[ℂ] A :=
  (∏ x ∈ X, (d x : ℂ))⁻¹ • ∑ u : ∀ x : X, Fin (d x), ∑ v : ∀ x : X, Fin (d x),
    LinearMap.mulLeftRight ℂ (ι X (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1)),
      ι X (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single v u 1)))

end Published.Lattice
