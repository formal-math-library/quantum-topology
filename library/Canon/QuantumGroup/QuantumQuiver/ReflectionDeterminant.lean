/-
The quantum determinant of a matrix satisfying the reflection equation.
-/
import Canon.QuantumGroup.GlRMatrix
import Canon.QuantumGroup.QuantumDeterminant
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Matrix.Mul

/-!
# The quantum determinant of the reflection equation algebra

For a matrix `A` with entries in an algebra, subject to `R₂₁ A₁ R A₂ = A₂ R₂₁ A₁ R`, the braided
copies `A₁`, `Ř₁ A₁ Ř₁⁻¹`, … of `A` on `(k^N)^⊗N`, with `Ř = R P`, have a product that commutes with
every `Ř_p`, so preserves the line of `q`-antisymmetric tensors.  Its eigenvalue there is the
quantum determinant.

## Main definitions

* `QuantumGroup.reflectionQDet q A`: the quantum determinant of `A`.
-/

noncomputable section

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

namespace BraidedCopies

/-- The matrix `A` acting on the `p`-th factor of the `m`-fold tensor power, whose basis consists
of the sequences of `m` indices. -/
def onLeg {m : ℕ} (p : Fin m) (A : Matrix (Fin N) (Fin N) B) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) B :=
  Matrix.of fun r s => if ∀ l, l ≠ p → r l = s l then A (r p) (s p) else 0

/-- A matrix on two indices acting on the `i`-th and the `j`-th factor of the `m`-fold tensor
power. -/
def onLegPair {m : ℕ} (i j : Fin m) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) B) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) B :=
  Matrix.of fun r s => if ∀ l, l ≠ i → l ≠ j → r l = s l then M (r i, r j) (s i, s j) else 0

/-- The braiding `Ř = R P` on the factors `i` and `j`, `P` the flip. -/
def braiding {m : ℕ} (i j : Fin m) : Matrix (Fin m → Fin N) (Fin m → Fin N) B :=
  onLegPair i j (((glRMatrix q N).submatrix id Prod.swap).map (algebraMap k B))

/-- The braided copy of `A` on the `p`-th factor: `A` itself for `p = 0`, and that of `p` carried
to the next factor by conjugation with `Ř`, the inverse of `Ř` being `Ř - (q - q⁻¹)`. -/
def braidedCopy {m : ℕ} (A : Matrix (Fin N) (Fin N) B) :
    (p : ℕ) → p < m → Matrix (Fin m → Fin N) (Fin m → Fin N) B
  | 0, h => onLeg ⟨0, h⟩ A
  | p + 1, h =>
    braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩ * braidedCopy A p (by omega) *
      (braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩ - ((q : k) - ↑q⁻¹) • 1)

/-- The product of all braided copies of `A`, in the order of the factors. -/
def braidedProduct (A : Matrix (Fin N) (Fin N) B) : Matrix (Fin N → Fin N) (Fin N → Fin N) B :=
  ((List.finRange N).map fun p : Fin N => braidedCopy q A (p : ℕ) p.isLt).prod

end BraidedCopies

open BraidedCopies

/-- The **quantum determinant** `det_q A` of an `N × N` matrix `A` subject to the reflection
equation `R₂₁ A₁ R A₂ = A₂ R₂₁ A₁ R`: with `ε = ∑ σ, (-q⁻¹)^ℓ(σ) e_σ` the `q`-antisymmetric tensor
and `Y` the product of the braided copies of `A`, the coefficient of `e_id` in `ε Y`, so that
`ε Y = det_q A • ε`.  It is the factor by which `A` changes the usual quantum determinant of a
quantum matrix `Z` with `R (A Z)₂ Z₁ = Z₁ (A Z)₂ R`:
`SharedLemmasB.QuantumDeterminants.reflectionQDet_mul_qdet`.  It is `a₀₀` for `N = 1`,
`a₀₀ a₁₁ - q² a₀₁ a₁₀` for `N = 2`, and the ordinary determinant at `q = 1` for commuting entries.

See more: ganev-jordan-safronov p.46
See more: standard notion (Pyatov–Saponov, Characteristic relations for quantum matrices, §2)
Convention: the book names `det_q` without a formula; it is the scalar by which the product of the braided copies acts on the `q`-antisymmetric line, normalised by `det_q 1 = 1`; any commutative ring, any unit `q` and any square matrix are allowed, the equation being what makes this the determinant. -/
def reflectionQDet (A : Matrix (Fin N) (Fin N) B) : B :=
  ∑ σ : Equiv.Perm (Fin N), (-(↑q⁻¹ : k)) ^ inversions σ • braidedProduct q A σ id

end QuantumGroup

end
