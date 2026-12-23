/-
The orientation-reversal maps of the spaces of chord diagrams on circles.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.LinearAlgebra.QuotientLift
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Orientation reversal of chord diagrams

Reversing the orientation of a circle turns a chord diagram into another one, in which the ends of
the chords on this circle are met in the opposite order. With the sign `-1` for each of these ends
this respects the four-term relations, and so it gives a map of the spaces of chord diagrams.

## Main definitions

* `Published2.ChordReversal.diagram s D`: the chord diagram `D` with the circles of `s` reversed.
* `Published2.ChordReversal.reversal R s`: the map of the space of chord diagrams.
* `Published2.ChordReversal.reducedReversal R s`: the map of the space of unframed chord diagrams.
-/

noncomputable section

namespace Published2.ChordReversal

open ChordDiagram

variable {k : ℕ}

/-- Rearranging the letters of each word of a Gauss code gives a Gauss code. -/
theorem isCode_of_perm {v w : Fin k → List ℕ} (h : ∀ c, (v c).Perm (w c)) (hw : IsCode w) :
    IsCode v := fun c a ha => by
  simp only [(h _).count_eq]
  exact hw c a ((h c).mem_iff.1 ha)

/-- The chord diagram `D` on `k` circles with the orientations of the circles in the set `s`
reversed: the chords are the same, and along a circle in `s` their ends are met in the opposite
order. The diagram is read through one of its Gauss codes; the result does not depend on the code.

See more: le-murakami-universal-vk p.4
Convention: the source reverses one component; here the circles of a set are reversed together. All components are circles, and a circle keeps its number when it gets the opposite orientation, so the result is again a diagram on `k` numbered oriented circles. -/
def diagram (s : Finset (Fin k)) (D : OnCircles k) : OnCircles k :=
  OnCircles.mk (fun c => if c ∈ s then (Classical.choose D.2 c).reverse else Classical.choose D.2 c)
    (isCode_of_perm (fun c => by split_ifs <;> simp) (Classical.choose_spec D.2).1)

/-- The orientation-reversal map `S_s` on the space of chord diagrams on `k` circles modulo the
four-term relations, for a set `s` of circles: the linear map that sends the class of a chord
diagram `D` to `(-1) ^ n` times the class of `D` with the circles in `s` reversed, where `n` is the
number of the ends of chords on these circles, the total length of their words in any Gauss code.

See more: le-murakami-universal-vk p.4
Convention: the source reverses one component; here the circles of a set are reversed together, which is the composite of their reversals. The four-term relations are respected, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def reversal (R : Type*) [CommRing R] (s : Finset (Fin k)) : Space R k →ₗ[R] Space R k :=
  LinearMap.liftQOrZero (fourTerm R k) (Finsupp.linearCombination R fun D : OnCircles k =>
    (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • Space.of R (diagram s D))

/-- The orientation-reversal map on the space of unframed chord diagrams on `k` circles, modulo the
four-term and the one-term relations, for a set `s` of circles: the linear map that sends the class
of a chord diagram `D` to `(-1) ^ n` times the class of `D` with the circles in `s` reversed, where
`n` is the number of the ends of chords on these circles.

See more: le-murakami-universal-vk p.4
Convention: the source has the map modulo the four-term relations; this is the map that it induces modulo the one-term relations as well. The relations are respected, so the zero default of `LinearMap.liftQOrZero` is never taken. -/
def reducedReversal (R : Type*) [CommRing R] (s : Finset (Fin k)) :
    ReducedSpace R k →ₗ[R] ReducedSpace R k :=
  LinearMap.liftQOrZero (fourTerm R k ⊔ oneTerm R k) (Finsupp.linearCombination R
    fun D : OnCircles k =>
      (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • ReducedSpace.of R (diagram s D))

end Published2.ChordReversal

end
