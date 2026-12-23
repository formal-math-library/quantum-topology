/-
Characteristic solutions of an integer matrix, and characteristic sets of indices.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Characteristic solutions and characteristic sets of an integer matrix

For a framed link in the 3-sphere, the spin structures modulo an even number `d` of the 3-manifold
obtained by surgery correspond to the characteristic solutions modulo `d` of its linking matrix.
For `d = 2` these are the spin structures, and the solutions are the characteristic sublinks.  Both
notions are ones about integer matrices.

## Main definitions

* `Published2.IsCharacteristicSolution e A s`: the residues `s` modulo `d = 2 e` are a
  characteristic solution for `A`.
* `Published2.IsCharacteristicSet A C`: the set `C` of indices is characteristic for `A`.
-/

namespace Published2

/-- The residues `s i` modulo the even number `d = 2 e` are a **characteristic solution** for the
square integer matrix `A`: for every index `i` the sum of the products `A i j * s j` is
`d / 2 * A i i` modulo `d`.

See more: bbc-spin-modular-categories p.9
Convention: the matrix is any square integer matrix, the source's case being the linking matrix of a framed link. -/
def IsCharacteristicSolution {ι : Type*} [Fintype ι] (e : ℕ) (A : Matrix ι ι ℤ)
    (s : ι → ZMod (2 * e)) : Prop :=
  ∀ i, ∑ j, A i j * s j = e * A i i

/-- A finite set `C` of indices is **characteristic** for the square integer matrix `A` when, for
every index `i`, the sum of the entries of the row `i` in the columns of `C` is congruent modulo `2`
to the diagonal entry `A i i`.

For the linking matrix of a framed link, with the framings on the diagonal, this says that the
components in `C` form a characteristic sublink: each component, whether it belongs to `C` or not,
has a total linking number with the components in `C` which has the parity of its framing.

See more: bbc-spin-modular-categories p.9
Convention: the characteristic solutions of the source modulo `d = 2`, a solution being given by the set of the indices at which it is `1`; the matrix is any square integer matrix, the source's case being the linking matrix of a framed link. -/
def IsCharacteristicSet {ι : Type*} (A : Matrix ι ι ℤ) (C : Finset ι) : Prop :=
  ∀ i, ∑ j ∈ C, A i j ≡ A i i [ZMOD 2]

end Published2
