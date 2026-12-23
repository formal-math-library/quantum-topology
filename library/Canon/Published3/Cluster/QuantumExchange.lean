/-
Exchanges of toric frames and the mutation of quantum seeds.
-/
import Canon.Cluster.ToricSeedMutation
import Canon.Published3.Cluster.CompatiblePair
import Canon.Lemmas.Cluster.Exchange
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Exchanges of toric frames

A toric frame `M` assigns monomials `M c` of a skew field to the vectors `c` of a lattice `ι → ℤ`
with a skew-symmetric form.  One column of an exchange matrix that is compatible with the form is
all that the mutation of the frame at the index of this column needs: the column gives the two
monomials of the quantum exchange relation, the form of the mutated frame and its values.

## Main definitions

* `Published3.QuantumExchange Λ i`: the column of `i` in an exchange matrix compatible with `Λ`.
* `Published3.QuantumExchange.binomial`: the sum of the two monomials, the new variable.
* `Published3.QuantumExchange.exponentMatrix`: the matrix `E_ε` that changes the exponents.
* `Published3.QuantumExchange.mutatedForm`, `Published3.QuantumExchange.mutatedFrame`: the matrix
  of the form and the monomials of the mutated toric frame.
* `Published3.QuantumSeed.exchange`: the exchange of a quantum seed at an exchangeable index.
-/

noncomputable section

open Matrix

namespace Published3

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- An **exchange** at the index `i`, for toric frames whose form has the matrix `Λ`: the column of
`i` in an exchange matrix that makes a compatible pair with `Λ`.

See more: berenstein-zelevinsky-quantum-cluster p.11
See more: muller-skein-cluster-marked-surfaces p.28
Convention: the sign of Muller, `Λ * B = D`; for Berenstein and Zelevinsky the compatible pair is `(-Λ, B)`. -/
@[ext]
structure QuantumExchange (Λ : Matrix ι ι ℤ) (i : ι) where
  /-- The column of `i` in the exchange matrix. -/
  column : ι → ℤ
  /-- The matrix with this single column and `Λ` are a compatible pair. -/
  compatible : QuantumSeed.IsCompatiblePair (replicateCol ({i} : Finset ι) column) Λ

namespace QuantumExchange

variable {Λ : Matrix ι ι ℤ} {i : ι} (e : QuantumExchange Λ i)

/-- The **exchange binomial** of a toric frame `M`, the new variable at `i`.  For the column `b` of
the exchange it is the sum of the monomials of the two vectors that are the positive part of `b` and
the positive part of `-b`, each minus the basis vector of `i`.

See more: berenstein-zelevinsky-quantum-cluster p.12
See more: muller-skein-cluster-marked-surfaces p.29 -/
def binomial (M : (ι → ℤ) → F) : F :=
  M (e.column⁺ - Pi.single i 1) + M (e.column⁻ - Pi.single i 1)

/-- The matrix `E_ε` of an exchange at `i` with the column `b`, for a sign `ε`.  Its column of `i`
has the entry `-1` at `i` and the entry `max 0 (-ε * b j)` at every other index `j`; the other
columns are those of the identity matrix.

See more: berenstein-zelevinsky-quantum-cluster p.6 -/
def exponentMatrix (ε : ℤˣ) : Matrix ι ι ℤ :=
  Cluster.ToricSeed.signedE (replicateCol ({i} : Finset ι) e.column)
    ⟨i, Finset.mem_singleton_self i⟩ ε

/-- The matrix `E_εᵀ * Λ * E_ε` of the form of the mutated toric frame.

See more: berenstein-zelevinsky-quantum-cluster p.6
Convention: the sign of Muller; the matrix of the source is minus `Λ`, before and after the mutation. -/
def mutatedForm (ε : ℤˣ) : Matrix ι ι ℤ :=
  (e.exponentMatrix ε)ᵀ * Λ * e.exponentMatrix ε

/-- The value of the mutated toric frame at a vector `c` with `0 ≤ c i`. -/
def frameSum (ε : ℤˣ) (v : kˣ) (M : (ι → ℤ) → F) (c : ι → ℤ) : F :=
  ∑ p ∈ Finset.range ((c i).toNat + 1),
    QuantumGroup.qBinomial (v ^ (Λ *ᵥ e.column) i) (c i).toNat p •
      M (e.exponentMatrix ε *ᵥ c + ((ε : ℤ) * p) • e.column)

/-- The **mutated toric frame** `M'` of a toric frame `M` with the form `Λ`, for an exchange at `i`
with the column `b`.  For `0 ≤ c i` its value at `c` is the sum of the elements
`(c i choose p)_t • M (E_ε c + ε p b)` for `0 ≤ p ≤ c i`, with Gaussian binomial coefficients in
`t = q ^ (d / 2)`, where `d` is the positive entry of `Λ b`; and `M' (-c) = (M' c)⁻¹`.

See more: berenstein-zelevinsky-quantum-cluster p.11
Convention: the ground ring is any commutative ring; with the sign of Muller for `Λ` its unit `v` stands for `q ^ (-1 / 2)`, which has the same Gaussian binomial coefficients as `q ^ (1 / 2)`. -/
def mutatedFrame (ε : ℤˣ) (v : kˣ) (M : (ι → ℤ) → F) (c : ι → ℤ) : F :=
  if 0 ≤ c i then e.frameSum ε v M c else (e.frameSum ε v M (-c))⁻¹

end QuantumExchange

namespace QuantumSeed

/-- The exchange of a quantum seed at an exchangeable index `i`: the column of `i` in the exchange
matrix of the seed.

See more: muller-skein-cluster-marked-surfaces p.29 -/
def exchange (S : Cluster.QuantumSeed v F ex) (i : ex) : QuantumExchange S.Λ (i : ι) where
  column j := S.B j i
  compatible := by
    obtain ⟨D, hD, h⟩ := S.exists_form_col
    have key (j : ι) : (S.Λ *ᵥ S.col i) j = (Pi.single j 1 : ι → ℤ) i * D i := by
      rw [← h, Cluster.QuantumSeed.form, single_one_dotProduct]
    refine ⟨S.Λ_skew, Unique.forall_iff.2 ⟨(key i).trans_gt ?_, fun j hj => (key j).trans ?_⟩⟩
    · rw [Pi.single_eq_same, one_mul]
      exact hD i
    · rw [Pi.single_eq_of_ne (show (i : ι) ≠ j from hj.symm), zero_mul]

end QuantumSeed

end Published3

end
