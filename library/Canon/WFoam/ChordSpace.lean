import Canon.WFoam.ChordRelation
import Canon.WFoam.SKTGStructure
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The spaces of chord diagrams on trivalent graph skeleta

The space of chord diagrams of a skeleton of signed long knotted trivalent graphs and a number
of chords, after Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*,
Section 4.7. All of them are subspaces of one quotient, that of the formal combinations of
chord diagrams by the relations.

## Main definitions

* `WFoamB.ChordSpace K s m`: the space of chord diagrams with `m` chords on the skeleton `s`.
-/

namespace WFoamB

open Diagram SKTG

namespace ChordSpace

open ChordRel

variable (K : Type*) [Field K]

/-- The formal combinations of chord diagrams on trivalent graph skeleta, of all skeleta and
all numbers of chords, modulo the relations. -/
abbrev Raw : Type _ :=
  (Diag →₀ K) ⧸ ChordRel K

/-- The quotient map from formal combinations of chord diagrams. -/
noncomputable def mk : (Diag →₀ K) →ₗ[K] Raw K :=
  (ChordRel K).mkQ

/-- The class of a diagram; a diagram that is no chord diagram on a trivalent graph skeleton
has class zero. -/
noncomputable def of (d : Diagram Unit) : Raw K :=
  mk K (chordSum K [(1, d)])

/-- A chord diagram lies **on the skeleton** `s`: with its chords removed it is the skeleton
`s`, up to the order in which the edges are listed. -/
def IsOn (s : sKTGSig.Kind) (d : Diagram Unit) : Prop :=
  IsChordDiagram d ∧ (Quot.mk _ (d.skeleton : Diagram Unit) : SKTG.Skeleton) = s.1

end ChordSpace

open ChordRel ChordSpace in
/-- The space `𝒜ᵘ(s)` of **chord diagrams on the trivalent graph skeleton `s`**, in degree
`m`: the span of the classes of the chord diagrams with `m` chords on `s` among the
combinations of chord diagrams modulo the relations 4T and VI. A chord diagram on `s` is the
graph `s` with `m` chords, each joining two points of its edges and closed components.

See more: bar-natan-dancso-w-knotted-ii p.48
Convention: over a field K; the spaces of all skeleta and degrees lie in one quotient, in which this one is the image of the combinations of diagrams with m chords on s, as every relation has one skeleton and one number of chords; the graphs are framed, so there is no one-term relation. -/
noncomputable def ChordSpace (K : Type*) [Field K] (s : sKTGSig.Kind) (m : ℕ) :
    Submodule K (ChordSpace.Raw K) :=
  Submodule.span K {x | ∃ d, IsOn s d ∧ d.chords.length = m ∧ x = ChordSpace.of K d}

end WFoamB
