import Canon.Lemmas.StrandChord.BraidRep

/-!
# The group in which an associator represents the braid group

Chord diagrams on `n` strands act together with the permutations of the strands: a pair `(D, s)`
of an invertible series `D` of chord diagrams and a permutation `s` is the series of diagrams `D`
put on top of strands that are permuted by `s`. These pairs form a group. An associator `Φ`, placed
on the strands before two neighbouring strands and on these two, conjugates the value of a crossing
in this group, and the conjugates satisfy the relations of the braid group.

## Main definitions

* `Published3.StrandGroup R ι`: the semidirect product of the group of units of the completed
  algebra of chord diagrams on the strands `ι` and the group of permutations of the strands.
* `Published3.blockAssociator Φ n i`: the element `Φ_i` of the completed algebra on `n` strands.
-/

namespace Published3

open StrandChord

/-- The **semidirect product of the units of the completed algebra of chord diagrams on the
strands `ι` and the permutations of the strands**. Its elements are the pairs `(D, s)` of an
invertible element `D` of the algebra and a permutation `s` of the strands, with the product
`(D₁, s₁) * (D₂, s₂) = (D₁ * s₁(D₂), s₁ * s₂)`, where `s₁(D₂)` is `D₂` with every end point of a
chord moved from its strand `a` to the strand `s₁ a`. For `n` strands this is the group in which an
associator represents the braid group on `n` strands.

See more: standard textbooks
Convention: the coefficients are any commutative ring and the strands any finite set; a permutation `s` moves the strand `a` to the place of the strand `s a`, and in a product of diagrams the first factor is on top. -/
abbrev StrandGroup (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι

/-- The element **`Φ_i`** of the completed algebra of chord diagrams on `n` strands, for an
invertible element `Φ` of the completed algebra on three strands, such as an associator, and two
neighbouring strands `i` and `i + 1`: the first strand of `Φ` is replaced by the block of the
parallel strands before `i`, its second strand is placed on the strand `i` and its third one on the
strand `i + 1`, and the later strands carry no end points.

See more: cdm-vassiliev-book p.300
See more: cdm-vassiliev-book p.273
Convention: strands and pairs of neighbours are numbered from 0, so the block has `i` strands, none for `i = 0`, where the first strand of `Φ` is deleted; in the source's notation the value is `Δ_{i,1,1} Φ ⊗ 1`, with `n - i - 2` trivial strands at the end; `Φ` is any unit over any commutative ring. -/
noncomputable def blockAssociator {R : Type*} [CommRing R]
    (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (n : ℕ) (i : Fin (n - 1)) :
    (CompletedChordAlgebra R (Fin n))ˣ :=
  pullU R (BraidRep.cab n i.val) Φ

end Published3
