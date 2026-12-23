/-
The Cartan element of a quantum group attached to a multi-index of its root vectors.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.RootLattice
import Canon.RootSystem.ReducedWord

/-!
# The Cartan elements `K_n`

Let `i = (i_1, …, i_t)` be a word in the index set of a Cartan datum `C`, and let
`γ_j = s_{i_1} ⋯ s_{i_{j-1}} (α_{i_j})` be the root at its `j`-th position.  The quantized
enveloping algebra contains the Cartan elements `K_α`, for `α` in the root lattice.  To a
multi-index `n = (n_1, …, n_t)` of natural numbers is attached the product `K_n` of the powers
`K_{γ_j}^{n_j}`; it is the Cartan element of the weight `∑ n_j γ_j`.  In the source `C` is the
datum of a simple Lie algebra and `i` is a longest reduced sequence, so that the `γ_j` are the
positive roots.

## Main definitions

* `QuantumGroup.Uq.pbwCartan`: the element `K_n`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The Cartan element `K_n = ∏_{j=1}^t K_{γ_j}^{n_j}` of the quantized enveloping algebra of the
Cartan datum `C`, attached to a word `i = (i_1, …, i_t)` in the index set and a multi-index
`n = (n_1, …, n_t)` of natural numbers; `γ_j = s_{i_1} ⋯ s_{i_{j-1}} (α_{i_j})` is the root at
the `j`-th position of `i`.  In the source `C` is the datum of a simple Lie algebra and `i` is a
longest reduced sequence, so that the `γ_j` are the positive roots; the source writes the
element as `K_{-|F^(n)|}`, with `|F^(n)| = -∑ n_j γ_j` the degree in the root lattice of the
monomial `F^(n)` in the root vectors `F_{γ_j}`.

See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.41
Convention: the quantized enveloping algebra is `Uq` over a field `k` at a unit `q`, with the Cartan elements `K_α` indexed by the root lattice; defined for every word `i` in the index set, where the source takes a longest reduced sequence; the positions of `i` are counted from `0`, and the factors, which commute, are multiplied in the order of the positions. -/
noncomputable def pbwCartan (i : List I) (n : Fin i.length → ℕ) :
    Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun j : Fin i.length =>
    K k q (RootDatum.rootLattice C) (C.wordRoot i j) ^ n j).prod

end Uq

end QuantumGroup
