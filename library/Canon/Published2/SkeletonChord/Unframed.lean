/-
Chord diagrams on lines and circles modulo the four-term and the one-term relations.
-/
import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra

/-!
# Unframed chord diagrams on lines and circles

A chord is isolated if its two ends are neighbours on one line or circle.  For invariants that do
not depend on a framing the diagrams with an isolated chord are set to zero.

## Main definitions

* `Published2.SkeletonChord.oneTerm R X n`: the span of the chord diagrams with an isolated chord.
* `Published2.SkeletonChord.UnframedSpace R X n`: the chord diagrams with `n` chords on the skeleton
  `X`, modulo the four-term relations and the diagrams with an isolated chord.
* `Published2.SkeletonChord.ofFramed R X n`: the projection that forgets the framing.
* `Published2.SkeletonChord.ofDiagram R D`: the class of a chord diagram.
-/

namespace Published2.SkeletonChord

noncomputable section

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ)

/-- The one-term relations, also called framing independence relations: the submodule spanned by
the diagrams with `n` chords on the skeleton `X` that have an isolated chord, one whose two ends are
neighbours on one component.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.99
See more: chmutov-duzhin-kontsevich-integral p.2
Convention: `R` is any commutative ring; the submodule lies in the free module on the configurations of chords that represent the diagrams. -/
abbrev oneTerm : Submodule R (X.ChordGenerator n →₀ R) :=
  TangleSkeleton.oneTermRelations R X n

/-- The space `A'_n(X)` of unframed chord diagrams with `n` chords on the skeleton `X`: the free
module on the diagrams modulo the four-term relations and the one-term relations.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.99
Convention: `R` is any commutative ring, and `X` any collection of lines and circles; configurations of chords that represent the same diagram are identified in the same step. -/
abbrev UnframedSpace : Type _ :=
  (X.ChordGenerator n →₀ R) ⧸ (TangleSkeleton.chordRelations R X n ⊔ oneTerm R X n)

/-- The projection from the framed to the unframed chord diagrams on the skeleton `X`, which divides
the space `A_n(X)` of the chord diagrams modulo the four-term relations by the diagrams with an
isolated chord.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.99 -/
def ofFramed : TangleSkeleton.ChordModule R X n →ₗ[R] UnframedSpace R X n :=
  Submodule.factor le_sup_left

variable {X n}

/-- The class of a chord diagram on the skeleton `X` modulo the four-term and the one-term
relations.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.99
Convention: the diagram is given by a configuration of chords that represents it. -/
def ofDiagram (D : X.ChordGenerator n) : UnframedSpace R X n :=
  Submodule.Quotient.mk (.single D 1)

end

end Published2.SkeletonChord
