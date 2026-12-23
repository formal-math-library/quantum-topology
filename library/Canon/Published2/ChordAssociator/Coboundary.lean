/-
The coboundary on chord diagrams on strands.
-/
import Canon.Published2.ChordAssociator.Relations

/-!
# The coboundary on chord diagrams on strands

The chord diagrams on `n` strands, for all `n`, form a complex. Its differential is the alternating
sum of the maps that add a strand without chords in front, double one of the strands, and add a
strand without chords behind. This is the complex that measures how an associator can be changed.

## Main definitions

* `Published2.ChordAssociator.coboundary`: the differential from `n` to `n + 1` strands.
-/

namespace Published2.ChordAssociator

open StrandChord.CompletedChordAlgebra

/-- The coboundary on chord diagrams on strands, from `n` strands to `n + 1` strands:
`dψ = id ⊗ ψ - Δ₁ψ + Δ₂ψ - ⋯ ± Δ_nψ ∓ ψ ⊗ id`, where `id ⊗ ψ` and `ψ ⊗ id` have one more strand
without chords, in front or behind, and `Δ_i` doubles the strand `i`. On two strands it is
`ψ ↦ ψ₂₃ - (Δ ⊗ id)ψ + (id ⊗ Δ)ψ - ψ₁₂`.

See more: le-murakami-universal-vk p.17
Convention: the source writes the map on diagrams with marked external vertices, which are identified with chord diagrams on strands by an isomorphism that respects the doublings; here it acts on the completed algebra. Strands are numbered from 0, so the source's `Δ_i` is `double R (i - 1)`. -/
noncomputable def coboundary (R : Type*) [CommRing R] (n : ℕ) :
    StrandChord.CompletedChordAlgebra R (Fin n) →ₗ[R]
      StrandChord.CompletedChordAlgebra R (Fin (n + 1)) :=
  (idTensor R (n := n)).toLinearMap +
    ∑ i : Fin n, (-1 : R) ^ (i.val + 1) • (double R i).toLinearMap +
      (-1 : R) ^ (n + 1) • (tensorId R (n := n)).toLinearMap

end Published2.ChordAssociator
