/-
The differential of the grid complex with all variables set to zero.
-/
import Canon.Grid.State
import Canon.Published3.Grid.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The tilde differential of a grid diagram

Setting all the variables `U_1, …, U_n` of the grid complex `C⁻(G)` over the field with two
elements to zero gives the complex `C̃(G)`, the vector space on the grid states with a differential
that counts the empty rectangles without `O`.

## Main definitions

* `Published3.Grid.tildeDifferential G`: the differential of `C̃(G)`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The differential of `C̃(G)`, the grid complex with all its variables set to zero: it sends a
grid state `x` to the sum, modulo two, of the final states of the empty rectangles that start at
`x` and contain no `O`.  Rectangles that contain an `X` count too, as they do in `C⁻(G)`.

See more: most-combinatorial-link-floer p.11 -/
noncomputable def tildeDifferential (G : Grid.Diagram n) :
    (Grid.State n →₀ ZMod 2) →ₗ[ZMod 2] (Grid.State n →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : Grid.EmptyRectB n =>
      r.src = x ∧ ∀ i, oMultiplicity G r.rect.chain i = 0), Finsupp.single r.tgt 1

end Published3.Grid
