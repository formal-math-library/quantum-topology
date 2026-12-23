import Canon.WFoam.SignedKTG
import Canon.WFoam.ArrowDiagram
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Chord diagrams on trivalent graph skeleta and their relations

Chord diagrams on the skeleta of signed long knotted trivalent graphs, after Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*, Section 4.7. A chord diagram is a
`WFoamB.Diagram Unit` without caps and wens, with one or two tangle ends: a trivalent graph
whose vertices carry a sign, a cyclic order of their three edges and a distinguished edge,
with finitely many chords, the chord `c` joining the points marked `Mark.over c` and
`Mark.under c` of its edges and closed components.

This file gives the subspace of the relations and, on formal combinations of chord diagrams, the
maps that the operations of signed knotted trivalent graphs induce. That these maps send relations
to relations is proved in `Canon/Lemmas/WFoam/ChordRel`; the space of each skeleton and degree is
in `Canon/WFoam/ChordSpace.lean`, and the maps on the quotient are in
`Canon/WFoam/ChordSKTG.lean`.

## Main definitions

* `WFoamB.ChordRel.Diag`: the chord diagrams on trivalent graph skeleta.
* `WFoamB.ChordRel K`: the span of the relations 4T and VI between chord diagrams, together
  with the identification of the ways to write one chord diagram.
* `WFoamB.ChordSpace.chordUnary`, `WFoamB.ChordSpace.chordBinary`: the operations on chord
  diagrams, extended linearly as `WFoamB.ChordSpace.unaryLin`, `WFoamB.ChordSpace.binaryLin`.
-/

namespace WFoamB

open Diagram SKTG

namespace SKTG

instance {σ : Type} (j : Op₂) (T S : Diagram σ) : Decidable (Fits j T S) := by
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩ <;> unfold Fits <;> infer_instance

end SKTG

namespace ChordRel

/-- A diagram is a chord diagram on the skeleton of a long trivalent graph: it is valid, has
no caps and no wens, and has one or two tangle ends. The entry of a vertex in the list of
vertices is its sign, as for the diagrams of signed knotted trivalent graphs. -/
def IsChordDiagram (d : Diagram Unit) : Prop :=
  d.Valid ∧ d.caps = 0 ∧ Mark.wen ∉ d.marks ∧ (d.ends = 1 ∨ d.ends = 2)

instance (d : Diagram Unit) : Decidable (IsChordDiagram d) := by
  unfold IsChordDiagram
  infer_instance

/-- The chord diagrams on the skeleta of long trivalent graphs, of all skeleta and with any
number of chords. -/
abbrev Diag : Type :=
  {d : Diagram Unit // IsChordDiagram d}

/-- The formal combination of chord diagrams with the listed integer coefficients; a listed
diagram that is no chord diagram on a trivalent graph skeleton has no share in it. -/
noncomputable def chordSum (K : Type*) [Field K] (ts : List (ℤ × Diagram Unit)) : Diag →₀ K :=
  (ArrowRel.formalSum K ts).subtypeDomain IsChordDiagram

/-- Two chord diagrams are two writings of one: they list the edges in different orders or
start the closed components at different points, number the chords differently, or differ by
exchanging the two ends of one chord. -/
def Rewritten (d d' : Diagram Unit) : Prop :=
  Relisted d d' ∨ (∃ σ : ℕ → ℕ, d' = d.mapMarks (Mark.map σ)) ∨
    ∃ c : ℕ, d' = d.swapMarks (Mark.over c) (Mark.under c)

/-- The generating relations: the differences of two writings of one chord diagram, the 4T
relations and the VI relations. -/
def relators (K : Type*) [Field K] : Set (Diag →₀ K) :=
  {r | ∃ d d' : Diag, Rewritten d.1 d'.1 ∧ r = Finsupp.single d 1 - Finsupp.single d' 1} ∪
    {r | ∃ (d : Diag) (a b : ℕ), a < d.1.chords.length ∧ b < d.1.chords.length ∧ a ≠ b ∧
      r = chordSum K (ArrowRel.fourTTerms d.1 a b)} ∪
    {r | ∃ (d : Diag) (v : ℕ) (m : Mark), v < d.1.vertices.length ∧ m ∈ d.1.marks ∧
      r = chordSum K (ArrowRel.viTerms d.1 v m)}

end ChordRel

open ChordRel in
/-- The **relations of chord diagrams on trivalent graph skeleta**: the linear span, in the
formal combinations of chord diagrams on the skeleta of long trivalent graphs, of

* the differences of two writings of one chord diagram: the edges listed in another order, a
  closed component started at another point, the chords numbered differently, the two ends of
  a chord exchanged;
* 4T: an end of a chord `a` is placed just before an end of another chord `b`, minus just
  after it, plus the same with the other end of `b`;
* VI: a chord end is placed next to a vertex on each of its three edges in turn, with the
  sign `+` on an edge pointing towards the vertex and `-` on an edge pointing away from it.

Every diagram of one relation has the same skeleton and the same number of chords. The skeleta
are those of long trivalent graphs, which page 48 takes to be the trivalent tangles with one or
two ends: the noose has one end and the strand two, and both occur.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: long graphs have 1 or 2 ends, as p.48 says (not exactly 2: the noose has 1); skeleta are signed as in sKTG, with numbered vertices and closed components; marks are ordered by edge direction, and 4T does not depend on it; no one-term relation (framed); this is the kernel of projection onto 𝒜ᵘ. -/
noncomputable def ChordRel (K : Type*) [Field K] : Submodule K (ChordRel.Diag →₀ K) :=
  Submodule.span K (ChordRel.relators K)

namespace ChordSpace

open ChordRel

/-! ### Operations on chord diagrams -/

/-- The orientation switch of the edge at the end `ε`, on a chord diagram: the edge is
reversed, with the signs of the vertices changing as for knotted graphs, and the diagram is
multiplied by `-1` for every chord end on the edge. -/
def chordSwitch (ε : End) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandAt ε with
  | none => [(1, d)]
  | some s => [((-1) ^ s.2.1.length, switchWith id ε d)]

/-- The orientation switch of the closed component number `k`, on a chord diagram: the
component is reversed, and the diagram is multiplied by `-1` for every chord end on it. -/
def chordSwitchLoop (k : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.loops[k]? with
  | none => [(1, d)]
  | some w => [((-1) ^ w.length, switchLoop id k d)]

/-- The unzip of the edge that starts at the leg `0` of the vertex `v`, on a chord diagram,
when the edge can be unzipped: the sum over all ways to move each chord end on the edge to
one of its two copies. Otherwise the diagram is returned unchanged. -/
def chordUnzipFrom (v : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandFrom (End.leg v 0) with
  | some (_, w, End.leg v' l) =>
    if l = 0 ∧ Unzippable v v' d then
      (ArrowOp.splitWord w).map fun p => (1, unzipWith v v' p.1 p.2 d)
    else [(1, d)]
  | _ => [(1, d)]

/-- The unzip of the edge at the end `ε`, the distinguished leg of a vertex, on a chord
diagram: every chord end on the edge is replaced by the sum of its two lifts to the two
copies of the edge, so a diagram with `k` chord ends on the edge is sent to a sum of `2 ^ k`
diagrams. The cases are those of the unzip of knotted graphs; where the edge cannot be
unzipped the diagram is returned unchanged. -/
def chordUnzip (ε : End) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match ε with
  | End.leg v l =>
    if l = 0 then
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => chordUnzipFrom v d
      | none, some (End.leg v' l', _, _) => if l' = 0 then chordUnzipFrom v' d else [(1, d)]
      | _, _ => [(1, d)]
    else [(1, d)]
  | _ => [(1, d)]

/-- The **operations with one input on chord diagrams**, each given by the list of its terms
with their coefficients:

* the orientation switch of the edge at the end `ε` (`Sum.inl (Sum.inl ε)`) or of the closed
  component number `k` (`Sum.inl (Sum.inr k)`): one diagram, in which the edge is reversed,
  with the sign `(-1) ^ n` for the `n` chord ends on it;
* the unzip of the edge at the end `ε` (`Sum.inr ε`): with the coefficient `1` each, the `2 ^ n`
  diagrams in which each of the `n` chord ends on the edge lies on one of its two copies.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: as in sKTG, a switch changes vertex signs where the edge is not distinguished, and an unzip also needs matching strand directions (p.50): where the edge starts the two others point in, where it stops they point out; an absent edge, or an unzip not allowed, gives the diagram back. -/
def chordUnary : Op₁ → Diagram Unit → List (ℤ × Diagram Unit)
  | Sum.inl (Sum.inl ε) => chordSwitch ε
  | Sum.inl (Sum.inr k) => chordSwitchLoop k
  | Sum.inr ε => chordUnzip ε

/-- The **operations with two inputs on chord diagrams**: insertion, disjoint union and
stick-on of the two graphs together with the chord ends on their edges, the chords of the
second diagram numbered after those of the first. It is one diagram, with coefficient `1`.

See more: bar-natan-dancso-w-knotted-ii p.48
Convention: two diagrams that do not fit the operation give the empty list, that is zero; the stick-on has one operation for each sign of the new vertex, as for signed knotted trivalent graphs. -/
def chordBinary (j : Op₂) (a b : Diagram Unit) : List (ℤ × Diagram Unit) :=
  if Fits j a b then [(1, glue j a b)] else []

/-- An operation with one input, extended linearly to formal combinations of chord
diagrams. -/
noncomputable def unaryLin (K : Type*) [Field K] (i : Op₁) :
    (Diag →₀ K) →ₗ[K] (Diag →₀ K) :=
  Finsupp.linearCombination K fun d : Diag => chordSum K (chordUnary i d.1)

/-- An operation with two inputs, extended bilinearly to formal combinations of chord
diagrams: it is zero on two diagrams that do not fit it. -/
noncomputable def binaryLin (K : Type*) [Field K] (j : Op₂) :
    (Diag →₀ K) →ₗ[K] (Diag →₀ K) →ₗ[K] (Diag →₀ K) :=
  Finsupp.linearCombination K fun a : Diag => Finsupp.linearCombination K fun b : Diag =>
    chordSum K (chordBinary j a.1 b.1)

end ChordSpace

end WFoamB
