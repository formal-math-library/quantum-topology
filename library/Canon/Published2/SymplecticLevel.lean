import Canon.KazhdanWenzl.BoxRule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The symplectic fusion category at a level

The simple objects of the fusion category of the symplectic Lie algebra `sp(2n)` at level `k` are
labelled by the Young diagrams with at most `n` rows and at most `k` columns. The matrix `S`, the
quantum dimensions and the global dimension are given by determinants of sines.

## Main definitions

* `Published2.SymplecticLevel.shiftedWeight n μ`: the coordinates of the highest weight of the
  diagram `μ`, shifted by half the sum of the positive roots.
* `Published2.SymplecticLevel.sMatrix n k μ ν`: the entries of the matrix `S`.
* `Published2.SymplecticLevel.quantumDimension n k μ`: the quantum dimensions.
* `Published2.SymplecticLevel.vectorEigenvalue n k ν`: the eigenvalues of the multiplication by the
  vector representation.
* `Published2.SymplecticLevel.evenGlobalDimension n k`: the global dimension of the even part.
-/

open Real

noncomputable section

namespace Published2.SymplecticLevel

/-- The coordinates of `λ + ρ` for the symplectic Lie algebra `sp(2n)`: `λ` is the dominant weight
whose coordinates are the row lengths of the Young diagram `μ`, and `ρ = (n, n - 1, …, 1)` is half
the sum of the positive roots.

See more: kirillov-jr-lie-groups-lie-algebras p.127
Convention: coordinates in the frame `e_1, …, e_n`, numbered from 0; only the first `n` rows of the diagram are read. -/
def shiftedWeight (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℕ :=
  μ.rowLen i + (n - i)

/-- The matrix with the entries `sin (π l_i m_j / (k + n + 1))`, where `l` and `m` are the shifted
weights of `μ` and `ν`. -/
def sineMatrix (n k : ℕ) (μ ν : YoungDiagram) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => sin (π * (shiftedWeight n μ i * shiftedWeight n ν j) / (k + n + 1))

/-- The entry at `μ`, `ν` of the **matrix `S`** of the fusion category of `sp(2n)` at level `k`: the
sum `∑ w, ε(w) q ^ (2 (λ + ρ, w (λ' + ρ)))` over the Weyl group, divided by the same sum for two
empty diagrams, where `q = exp (π i / ℓ)` with `ℓ = 2 (k + n + 1)`. The Weyl group permutes the
coordinates and changes their signs, so that the sums are determinants of sines up to a common
factor.

See more: rowell-quantum-groups-unitary p.6
Convention: normalised to be `1` at two empty diagrams; the labels are meant to be diagrams with at most `n` rows and at most `k` columns. -/
def sMatrix (n k : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (sineMatrix n k μ ν).det / (sineMatrix n k ⊥ ⊥).det

/-- The **quantum dimension** of the simple object of the diagram `μ` in the fusion category of
`sp(2n)` at level `k`: the entry of the matrix `S` at `μ` and the empty diagram.

See more: rowell-quantum-groups-unitary p.5
See more: rowell-quantum-groups-unitary p.7 -/
def quantumDimension (n k : ℕ) (μ : YoungDiagram) : ℝ :=
  sMatrix n k μ ⊥

/-- The eigenvalue at `ν` of the multiplication by the vector representation, of dimension `2n`, in
the fusion ring of `sp(2n)` at level `k`: the character `∑ j, (z_j + z_j⁻¹)` at
`z_j = exp (π i m_j / (k + n + 1))`, where `m` is the shifted weight of `ν`. At the empty diagram it
is the quantum dimension of the vector representation.

See more: standard textbooks -/
def vectorEigenvalue (n k : ℕ) (ν : YoungDiagram) : ℝ :=
  ∑ j, 2 * cos (π * shiftedWeight n ν j / (k + n + 1))

/-- The **global dimension of the even part** of the fusion category of `sp(2n)` at level `k`: the
sum of the squares of the quantum dimensions over the diagrams of its label set with an even number
of boxes.

See more: standard textbooks -/
def evenGlobalDimension (n k : ℕ) : ℝ :=
  ∑ᶠ μ ∈ {μ | μ ∈ TubaWenzl.symplecticLabels n k ∧ Even μ.card}, quantumDimension n k μ ^ 2

end Published2.SymplecticLevel
