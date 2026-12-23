/-
Doubling a strand of chord diagrams on vertical strands.
-/
import Canon.StrandChord.Cabling

/-!
# The strand-doubling operation

The operation `Δ_i` sends a chord diagram on `n` vertical strands to the sum of the diagrams on
`n + 1` strands obtained by splitting the strand `i` in two parallel copies and letting each end
point on it go to either copy. It is the case of the cabling map `ChordAlgebra.pull` in which
the strand `i` has two copies and every other strand has one.

## Main definitions

* `StrandChord.ChordAlgebra.double R i`: the map `Δ_i` from the algebra of chord diagrams on `n`
  strands to the algebra on `n + 1` strands.
-/

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The **strand-doubling operation** `Δ_i : A(n) → A(n + 1)` on the algebras of chord diagrams
on vertical strands, where the chords need not be horizontal. In a diagram `D` on `n` strands
the strand `i` is split into two adjacent parallel copies and the later strands are renumbered;
each end point of a chord of `D` on the strand `i` may go to either copy and the other end
points stay where they are, and `Δ_i D` is the sum, over all these placements, of the diagrams
on `n + 1` strands so obtained, extended linearly. It is the operation `Δ_{1, …, 1, 2, 1, …, 1}`,
with `2` in the place `i`, among the operations `Δ_{n₁, …, n_k}` that replace the strand `j` by
`n_j` parallel copies and send a diagram to the sum of all its liftings.

See more: cdm-vassiliev-book p.310
See more: chmutov-duzhin-kontsevich-integral p.9
Convention: the strands are numbered from 0, so `double R i` is the source's `Δ` with index `i + 1`; the copies of the strand `i` are the strands `i` and `i + 1` and the later strands move up by one; the operations `Δ_{n₁, …, n_k}` are the maps `ChordAlgebra.pull`; any commutative ring of coefficients. -/
noncomputable def double {n : ℕ} (i : Fin n) :
    ChordAlgebra R (Fin n) →ₐ[R] ChordAlgebra R (Fin (n + 1)) :=
  pull R (fun a => some (i.predAbove a))

end ChordAlgebra

end StrandChord
