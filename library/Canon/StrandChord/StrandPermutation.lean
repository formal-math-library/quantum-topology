/-
The action of the symmetric group on three letters on chord diagrams on three strands.
-/
import Canon.StrandChord.Completion

/-!
# The rearrangement of three strands

The symmetric group `S₃` acts on the algebra `A(3)` of chord diagrams on three vertical strands
by rearranging the strands: a permutation `σ` sends a diagram `D` to `σ D σ⁻¹`, the diagram
whose chords are those of `D` with every end point moved from its strand `a` to the strand
`σ a`. The action keeps the number of chords, so it carries over to the completion `Â(3)`, term
by term. For the permutation `1 ↦ i`, `2 ↦ j`, `3 ↦ k` the image of `D` is written `D^{ijk}`.

## Main definitions

* `StrandChord.strandPermutation.onChordAlgebra R σ`: the action of `σ` on `A(3)`.
* `StrandChord.strandPermutation R σ`: the action of `σ` on `A(3)`, carried over to `Â(3)`.
-/

namespace StrandChord

variable (R : Type*) [CommRing R]

/-- The action of a permutation `σ` of the three strands on the algebra `A(3)` of chord diagrams
on three vertical strands: the linear map sending a diagram `D` to `σ D σ⁻¹`, the diagram in
which every end point of a chord of `D` has moved from its strand `a` to the strand `σ a`. In
the terms of `StrandChord.ChordAlgebra.pull`, the strand `a` of the image lies over the strand
`σ⁻¹ a` of `D`. -/
noncomputable def strandPermutation.onChordAlgebra (σ : Equiv.Perm (Fin 3)) :
    ChordAlgebra R (Fin 3) →ₐ[R] ChordAlgebra R (Fin 3) :=
  ChordAlgebra.pull R fun a => some (σ.symm a)

/-- The **action of the symmetric group `S₃` on `A(3)` by rearranging the three strands**, and
on the completion `Â(3)`. A permutation `σ` sends a diagram `D` on three vertical strands to
`σ D σ⁻¹`, where `σ` also stands for the diagram without chords whose strands join the `i`-th
point at the bottom with the `σ i`-th point at the top: every end point of a chord of `D` moves
from its strand `a` to the strand `σ a`. This is extended linearly to `A(3)`, where it is
`strandPermutation.onChordAlgebra R σ`; it keeps the number of chords, and the map defined here
is the same action carried over to `Â(3)`, on each term of a formal sum. For an ordering
`(i, j, k)` of `1, 2, 3`, the image of `D` under the permutation `1 ↦ i`, `2 ↦ j`, `3 ↦ k` is
written `D^{ijk}`.

See more: cdm-vassiliev-book p.310
Convention: strands numbered 0, 1, 2: `D^{ijk}` is the value at the permutation sending 0, 1, 2 to `i - 1`, `j - 1`, `k - 1`; the action on `A(3)` is the helper `strandPermutation.onChordAlgebra`, and this map applies it to each term of a formal sum of `Â(3)`; any commutative ring of coefficients. -/
noncomputable def strandPermutation (σ : Equiv.Perm (Fin 3)) :
    CompletedChordAlgebra R (Fin 3) →ₐ[R] CompletedChordAlgebra R (Fin 3) :=
  GradedCompletion.map (strandPermutation.onChordAlgebra R σ)
    (ChordAlgebra.pull_mem_degreePart R _)

end StrandChord
