/-
The braiding of the vector representations of the orthogonal and symplectic quantum groups, and
the link invariants that it gives on closed braids.
-/
import Canon.YangBaxter.BraidWord
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The vector representations of the orthogonal and symplectic quantum groups

The quantum groups of the Lie algebras `so_N` and `sp_N` (`N` even) act on a space `V` with basis
`e₀, …, e_{N-1}`, the quantum deformation of the vector representation.  The braiding of `V ⊗ V`
is known in closed form (Jimbo; Reshetikhin, Takhtajan and Faddeev), and with the operator
`K_{-2ρ}` it gives the Reshetikhin–Turaev invariant of a link presented as a closed braid as a
state sum.  This file writes the two series down together, with a sign `ε`: `ε = 1` is the
orthogonal series and `ε = -1` the symplectic one.

## Main definitions

* `YangBaxter.vectorBraiding ε N q`: the matrix of the braiding of `V ⊗ V`.
* `YangBaxter.vectorFramedInvariant ε N q m w`: the Reshetikhin–Turaev invariant of the closure
  of the braid word `w` on `m` strands, with the blackboard framing, all components coloured by
  `V`.
* `YangBaxter.orthogonalInvariant N q m w`: the quantum `so_N` invariant of the oriented link
  that closes `w`, the former invariant for `ε = 1` corrected by the writhe.

Indices are numbered from `0` and `i' = N - 1 - i` is the index opposite to `i`.  The basis vector
`e_i` is a weight vector; `YangBaxter.vectorRho ε N i` is twice the pairing of its weight with
the half sum `ρ` of the positive roots.
-/

namespace YangBaxter

variable {K : Type*} [Field K]

/-- Twice the pairing `2 (ρ, wt e_i)` of the weight of the basis vector `e_i` of the vector
representation with the half sum `ρ` of the positive roots: `N - 1 - 2 i - ε` for `i` before the
middle, `0` for the middle index of an odd `N`, and `N - 1 - 2 i + ε` for `i` after the middle.
For `so_5` the values are `3, 1, 0, -1, -3`, for `so_4` they are `2, 0, 0, -2` and for `sp_4` they
are `4, 2, -2, -4`. -/
def vectorRho (ε : ℤˣ) (N : ℕ) (i : Fin N) : ℤ :=
  (N : ℤ) - 1 - 2 * (i : ℤ) - (ε : ℤ) * SignType.sign ((N : ℤ) - 1 - 2 * (i : ℤ))

/-- The coefficient `γ_i` of `e_{i'} ⊗ e_i` in the invariant vector of `V ⊗ V`: it is `1` for
`i ≤ i'` and `ε q ^ (2 (ρ, wt e_i))` for `i > i'`. -/
def vectorWeight (ε : ℤˣ) (N : ℕ) (q : K) (i : Fin N) : K :=
  if 2 * (i : ℕ) + 1 ≤ N then 1 else ((ε : ℤ) : K) * q ^ vectorRho ε N i

/-- The braiding of the tensor square of the vector representation `V` of the quantum group of
the orthogonal Lie algebra `so_N` (for `ε = 1`) or of the symplectic Lie algebra `sp_N` (for
`ε = -1` and `N` even) with parameter `q`, as a matrix in the basis `e_a ⊗ e_b`: the entry in row
`(c, d)` and column `(a, b)` is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`.
With `a' = N - 1 - a`, the image of `e_a ⊗ e_b` is

`s • e_b ⊗ e_a + (q - q⁻¹) [a < b] • e_a ⊗ e_b - (q - q⁻¹) [b = a'] • ∑_{d > a} (γ_d / γ_a) • e_{d'} ⊗ e_d`,

where `s = q` if `a = b ≠ a'`, `s = q⁻¹` if `b = a' ≠ a` and `s = 1` otherwise, and
`γ = vectorWeight ε N q`.  This is the flip of the two factors composed with the `R`-matrix of the
series `B`, `C`, `D`; for `ε = 1` or `N` even, `q ≠ 0` and `q² ≠ 1`, it satisfies the
Yang–Baxter equation in its braid form and has the eigenvalues `q`, `-q⁻¹` and `ε q ^ (ε - N)`.

See more: Damaskinsky, Kulish, Sokolov, Gauss decomposition for quantum groups and supergroups,
arXiv:q-alg/9505001, Section 3, formula (32) (after Reshetikhin, Takhtajan, Faddeev, 1990); Martin,
Tsymbaliuk, Two-parameter quantum groups and R-matrices: classical types, arXiv:2407.01450
Convention: indices start at 0; the cited basis is rescaled: `ε_i ε_j q ^ (ρ_i - ρ_j)` becomes `γ_i / γ_j`; the flip is composed on the left (positive crossing); for `ε = -1` and odd `N` the formula is a default without meaning and may fail the Yang–Baxter equation; `q` is in a field, meant non-zero. -/
def vectorBraiding (ε : ℤˣ) (N : ℕ) (q : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  fun cd ab =>
    (if cd.1 = ab.2 ∧ cd.2 = ab.1 then
        if ab.1 = ab.2 then (if ab.1 = Fin.rev ab.1 then 1 else q)
        else if ab.2 = Fin.rev ab.1 then q⁻¹ else 1
      else 0) +
      (if cd = ab ∧ ab.1 < ab.2 then q - q⁻¹ else 0) -
      (if ab.2 = Fin.rev ab.1 ∧ cd.1 = Fin.rev cd.2 ∧ ab.1 < cd.2 then
        (q - q⁻¹) * (vectorWeight ε N q cd.2 / vectorWeight ε N q ab.1)
      else 0)

/-- The Reshetikhin–Turaev invariant of the closure of the braid word `w` on `m` strands, taken
with its blackboard framing, when every component is coloured by the vector representation `V`
of the quantum group of `so_N` (for `ε = 1`) or of `sp_N` (for `ε = -1` and `N` even) with
parameter `q`.  It is the state sum on the closed braid: a letter `(i, true)` of the word, a
positive crossing, acts on the tensor factors `i` and `i + 1` of the `m`-th tensor power of `V`
by the braiding `vectorBraiding ε N q`, a letter `(i, false)` by its inverse, and the invariant
is the trace of the operator of the word composed with `K_{-2ρ}` on every factor, where
`K_{-2ρ} e_i = q ^ (-2 (ρ, wt e_i)) • e_i`.  The sum runs over the basis vectors
`e_{f 0} ⊗ ⋯ ⊗ e_{f (m - 1)}` of the tensor power.

The invariant of the circle without crossings is the quantum dimension of `V`, and a positive
curl multiplies the invariant by `q ^ (N - ε)`, which is `q ^ (N - 1)` for `so_N` and
`q ^ (2 n + 1)` for `sp_{2 n}`.

See more: habiro-le-unified-simple-lie p.91
See more: tuba-wenzl-braided p.21
Convention: the link is a closed braid, a letter of the word being a positive crossing; the quantum trace is taken with `K_{-2ρ}`; the inverse of the braiding is the matrix inverse of Mathlib; for `ε = -1` and odd `N` the value has no meaning; `q` is any element of a field, meant non-zero. -/
noncomputable def vectorFramedInvariant (ε : ℤˣ) (N : ℕ) (q : K) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : K :=
  ∑ f : Fin m → Fin N,
    wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w f f *
      ∏ j, q ^ (-vectorRho ε N (f j))

/-- The quantum `(so_N, V)` invariant `Q_N` of the oriented link that closes the braid word `w`
on `m` strands, where `V` is the vector representation of the quantum group of `so_N` with
parameter `q`, the colour of every component: the Reshetikhin–Turaev invariant
`vectorFramedInvariant 1 N q m w` of the closed braid with its blackboard framing, multiplied by
`q ^ (-(N - 1) e)`, where `e` is the exponent sum of `w`, the writhe of the closed braid.  As a
positive curl multiplies the framed invariant by `q ^ (N - 1)`, the product does not depend on
the framing.  This is Turaev's invariant `a ^ (-w(β)) b ^ (-n) Tr (Φ(β) μ^{⊗n})` of the enhanced
Yang–Baxter operator `(R, μ, a, b) = (vectorBraiding 1 N q, K_{-2ρ}, q ^ (N - 1), 1)`, the one
that the quantum group of `so_N` gives on its vector representation.

See more: murakami-intro-volume-conjecture p.8
See more: murakami-intro-volume-conjecture p.5
Convention: g = so_N, V its vector representation; the enhanced Yang–Baxter operator is (R, μ, a, b) = (vectorBraiding 1 N q, K_{-2ρ}, q^(N-1), 1); links are closed braids; the circle has value the quantum dimension, not 1; `q` is any element of a field, meant non-zero: the value at `q = 0` is a default. -/
noncomputable def orthogonalInvariant (N : ℕ) (q : K) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    K :=
  q ^ (-(((N : ℤ) - 1) * wordExponent w)) * vectorFramedInvariant 1 N q m w

end YangBaxter
