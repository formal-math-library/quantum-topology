import Canon.StrandChord.Completion

/-!
# Cabling of series of chord diagrams

Every strand of a chord diagram is replaced by a bundle of parallel strands, and the diagram goes
to the sum of its liftings. This operation preserves the number of chords, so that it extends to
formal infinite sums of diagrams.

## Main definitions

* `Published2.StrandCabling.cabling R f`: the cabling operation on series of chord diagrams, where
  the new strand `a` is a copy of the strand `f a`.
-/

namespace Published2.StrandCabling

open StrandChord

/-- The **cabling operation** on formal series of chord diagrams, given by a map `f` from the new
strands to the old ones: every strand `i` is replaced by the new strands `a` with `f a = i`, copies
of the strand `i`, and the image of a chord diagram is the sum of all its liftings, in which every end of
a chord on the strand `i` is moved to one of the copies of `i`. A new strand `a` for which `f a` is
`none` is a copy of no strand and carries no chords.

See more: cdm-vassiliev-book p.273
See more: cdm-vassiliev-book p.310
Convention: the source replaces the strand `i` by `n_i` copies next to each other, here the copies may stand anywhere among the new strands; a strand with no copy is deleted, and the diagrams with a chord on it go to zero; the coefficients are in any commutative ring. -/
noncomputable def cabling (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype κ] (f : κ → Option ι) : CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R κ :=
  CompletedChordAlgebra.pull R f

end Published2.StrandCabling
