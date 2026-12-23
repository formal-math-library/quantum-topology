/-
Doubling and deleting a strand of chord diagrams on vertical strands.
-/
import Canon.StrandChord.Cabling

/-!
# The operations `Δ_i` and `ε_i` on chord diagrams on strands

For a strand `i` of chord diagrams on vertical strands there are two operations.  The doubling
`Δ_i` replaces the strand by a left and a right copy and sends a diagram to the sum of the
diagrams in which each end point of a chord on the strand `i` has gone to one of the two copies.
The deletion `ε_i` sends a diagram with an end point on the strand `i` to `0` and any other
diagram to what is left of it when the strand `i` is thrown away.  They are written
`id ⊗ ⋯ ⊗ Δ ⊗ ⋯ ⊗ id` and `id ⊗ ⋯ ⊗ ε ⊗ ⋯ ⊗ id`, with `Δ` or `ε` in the place `i`, where `Δ` and
`ε` are the two operations for diagrams on one strand.  Both are cases of the cabling map
`ChordAlgebra.pull`.

## Main definitions

* `StrandChord.ChordAlgebra.slotOperations R i`: the pair `(Δ_i, ε_i)` on the algebra of chord
  diagrams on `n + 1` strands.
-/

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The operations **`Δ_i` and `ε_i`** on the algebra `P_{n+1}` of chord diagrams on `n + 1`
vertical strands, where the chords need not be horizontal, as the pair `(Δ_i, ε_i)`.

The first map is the strand-doubling operation `Δ_i : P_{n+1} → P_{n+2}`.  In a diagram `D` the
strand `i` is replaced by two strands, the left and the right copy, next to each other; every
end point of a chord of `D` on the strand `i` may go to either copy, the other end points stay
where they are, and `Δ_i D` is the sum of the `2 ^ m` diagrams so obtained, where `m` is the
number of end points of `D` on the strand `i`.

The second map is the operation `ε_i : P_{n+1} → P_n`.  It sends `D` to `0` if some chord of `D`
has an end point on the strand `i`, and otherwise to the diagram obtained from `D` by throwing
away the strand `i`.

Both maps are extended linearly, and they respect products and units.  In the slot notation
they are `id ⊗ ⋯ ⊗ Δ ⊗ ⋯ ⊗ id` and `id ⊗ ⋯ ⊗ ε ⊗ ⋯ ⊗ id`, with `Δ` or `ε` in the place of the
strand `i`; here `Δ : P_1 → P_2` and `ε : P_1 → P_0` are the two maps for diagrams on one strand,
and `P_0`, the diagrams on no strands, consists of the scalars.

See more: le-murakami-universal-vk p.4
See more: le-murakami-universal-vk p.3
See more: le-murakami-universal-vk p.4
Convention: the strands are numbered from 0, so `slotOperations R i` is the pair of the source's `Δ` and `ε` with index `i + 1`, on the diagrams on `n + 1` strands; the copies of the doubled strand are the strands `i` and `i + 1`, and in both maps the other strands keep their order; the coefficients form any commutative ring, the rational numbers in the source; the two maps are given as homomorphisms of algebras. -/
noncomputable def slotOperations {n : ℕ} (i : Fin (n + 1)) :
    (ChordAlgebra R (Fin (n + 1)) →ₐ[R] ChordAlgebra R (Fin (n + 2))) ×
      (ChordAlgebra R (Fin (n + 1)) →ₐ[R] ChordAlgebra R (Fin n)) :=
  (pull R (fun a => some (i.predAbove a)), pull R (fun a => some (i.succAbove a)))

end ChordAlgebra

end StrandChord
