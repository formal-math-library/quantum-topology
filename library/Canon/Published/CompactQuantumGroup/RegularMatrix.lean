import Canon.Published.CompactQuantumGroup.RegularCorepresentation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The right regular corepresentation on a finite-dimensional subspace

Let `V` be the right regular corepresentation of a compact quantum group `(A, Δ)` on the space `H`
of the GNS map of its Haar state.  A finite-dimensional subspace of `H` with an orthonormal basis
`e` gives the matrix over `A` whose entries are the matrix coefficients `⟪e i, V (e j)⟫`.  When the
subspace is invariant, this is the matrix of the finite-dimensional corepresentation on it.

## Main definitions

* `regularMatrix hΔ hΛ e`: the matrix of these coefficients.
-/

noncomputable section

open StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}

/-- The matrix of the right regular corepresentation `V` of `(A, Δ)` on a finite-dimensional
subspace `K` of the space `H` of the GNS map `Λ` of the Haar state, in an orthonormal basis `e` of
`K`: its entry at `i` and `j` is the matrix coefficient `⟪e i, V (e j)⟫`.

See more: standard textbooks
Convention: the row index belongs to the conjugate linear argument, as for a matrix over the complex numbers; the subspace need not be invariant. -/
def regularMatrix (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) {K : Submodule ℂ H}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K) : Matrix ι ι A :=
  Matrix.of fun i j => regularCoeff hΔ hΛ (e i) (e j)

end Published.CompactQuantumGroup

end
