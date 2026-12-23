import Canon.Grid.Diagram
import Canon.Grid.SignAssignment
import Canon.Grid.State
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The tilde grid complex

The grid complex of a grid diagram `G` becomes small when all its variables are set to zero and
the associated graded object for the Alexander filtration is taken.  What is left is the free
module on the grid states, with a differential that counts the empty rectangles containing no
marking of the diagram.  This is the complex from which grid homology is usually computed.

## Main definitions

* `Published2.GridTilde.differential k G S`: the differential of this complex over the ring `k`,
  for the sign assignment `S`.
-/

noncomputable section

namespace Published2.GridTilde

variable {n : ℕ}

/-- The **differential of the tilde grid complex** of the grid diagram `G`, on the free `k`-module
on the grid states: a grid state `x` is sent to the sum, over the empty rectangles `r` from `x` to
some state `y` which contain neither an `O` nor an `X` of the diagram, of `S(r) · y`, where `S` is
a sign assignment.  So its matrix has in the column `x` and the row `y` the number of these
rectangles from `x` to `y`, counted with signs.

See more: most-combinatorial-link-floer p.10 ; most-combinatorial-link-floer p.26
Convention: the signs are those with which the source refines the grid complex over the integers; any commutative ring, and over the source's field with two elements the signs play no role. -/
def differential (k : Type*) [CommRing k] (G : Grid.Diagram n) (S : Grid.SignAssignment n) :
    Module.End k (Grid.State n →₀ k) :=
  Finsupp.linearCombination k fun x =>
    ∑ r : Grid.EmptyRectB n with
        r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0,
      Finsupp.single r.tgt ((S.sign r : ℤ) : k)

end Published2.GridTilde

end
