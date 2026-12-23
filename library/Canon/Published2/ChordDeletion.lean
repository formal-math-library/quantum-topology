/-
The operators that delete chords of a chord diagram in all possible ways.
-/
import Canon.ChordDiagram.Coproduct

/-!
# Deletion of chords

Deleting `m` chords of a chord diagram, and summing over the ways to do so, gives a linear operator
on the space of chord diagrams modulo the four-term relations. It lowers the number of chords by
`m`.

## Main definitions

* `Published2.ChordDeletion.deletionSum R m D`: the sum of the diagrams obtained from the chord
  diagram `D` by deleting `m` chords.
* `Published2.ChordDeletion.chordDeletion R k m`: the operator on the space of chord diagrams on `k`
  circles that this sum induces.
-/

noncomputable section

namespace Published2.ChordDeletion

open ChordDiagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The sum of the diagrams obtained from a chord diagram `D` on `k` circles by omitting `m` chords:
the sum, over all sets `J` of chords of `D` that miss exactly `m` chords, of the classes modulo the
four-term relations of the diagrams `D_J` with the chords in `J` only. It is `0` if `D` has fewer
than `m` chords. The diagram is read through one of its Gauss codes; the sum does not depend on the
code.

See more: cdm-vassiliev-book p.262
Convention: the source has one circle, here there is any number of circles. -/
def deletionSum (m : ℕ) (D : OnCircles k) : Space R k :=
  OnCircles.lift (fun w => ∑ J ∈ (flat w).toFinset.powerset with ((flat w).toFinset \ J).card = m,
    Space.ofWords R (restrict w J)) D

variable (k) in
/-- The chord deletion operator `p^(m)` on the space of chord diagrams on `k` circles modulo the
four-term relations: the linear operator, of degree `-m` in the number of chords, that omits `m`
chords of a chord diagram in all possible ways and takes the sum.

See more: cdm-vassiliev-book p.262
Convention: the source has one circle, here there is any number of circles and any ring of coefficients; the sum respects the four-term relations, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def chordDeletion (m : ℕ) : Space R k →ₗ[R] Space R k :=
  LinearMap.liftQOrZero (fourTerm R k) (Finsupp.linearCombination R (deletionSum R m))

end Published2.ChordDeletion

end
