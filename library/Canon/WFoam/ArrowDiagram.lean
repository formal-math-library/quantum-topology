import Canon.WFoam.Foam
import Canon.WFoam.StrandDiagram
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.Defs

/-!
# Arrow diagrams on foam skeleta: operations and relations

Arrow diagrams on foam skeleta, following Bar-Natan and Dancso, *Finite type invariants of
w-knotted objects II*, Sections 4.3 and 4.6. An arrow diagram on a foam skeleton is a
`WFoamB.Diagram Unit`: the chords are the arrows, `Mark.over a` is the tail and
`Mark.under a` the head of the arrow `a`. This file gives, on diagrams and on their formal
combinations, the operations induced by the auxiliary operations of w-tangled foams, and the
relations 4T, TC, RI, VI, CP, FR, W², CW and TV.

## Main definitions

* `WFoamB.ArrowOp.aux`: the orientation switch, the unzip, the deletion of a long strand and
  wenjugation on arrow diagrams.
* `WFoamB.ArrowRel K o ri`: the relations between formal combinations of arrow diagrams, with
  RI (`ri = true`, the default: the relations of `𝒜ˢʷ`) or without it (those of `𝒜ʷ`).
* `WFoamB.StrandDiagram.place`: an arrow diagram on strands placed on edges of a skeleton.
-/

namespace WFoamB

open Diagram

/-! ### Operations on arrow diagrams -/

namespace ArrowOp

/-- The ways to distribute the marks of a word between two copies of its edge: a wen goes to
both copies, an arrow end goes to one of them. The first component is the word of the first
copy. -/
def splitWord : List Mark → List (List Mark × List Mark)
  | [] => [([], [])]
  | x :: t =>
    if x = Mark.wen then (splitWord t).map fun p => (x :: p.fst, x :: p.snd)
    else (splitWord t).flatMap fun p => [(x :: p.fst, p.snd), (p.fst, x :: p.snd)]

/-- The orientation switch of the edge at the end `ε`, on an arrow diagram: the edge is
reversed and the diagram is multiplied by `-1` for every arrow end on the edge. -/
def switch (ε : End) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandAt ε with
  | none => [(1, d)]
  | some s => [((-1) ^ (s.2.1.length - wenCount s.2.1), d.switch id ε)]

/-- Whether a mark is the tail of an arrow. -/
def isTail : Mark → Bool
  | Mark.over _ => true
  | _ => false

/-- Wenjugation of an arrow diagram: the diagram is multiplied by `-1` for every arrow tail,
and the vertices change type with the skeleton. -/
def wenjugate (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  [((-1) ^ d.marks.countP isTail, d.setVertices (d.vertices.map not))]

/-- The deletion of the long strand at the end `ε`, on an arrow diagram: a diagram with an
arrow end on the strand is sent to zero, otherwise the strand is removed. Where the edge at
`ε` is not a long strand the diagram is returned unchanged. -/
def delete (ε : End) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandAt ε with
  | some (End.tangle _, w, End.tangle _) =>
    if w.length = wenCount w then [(1, d.delete ε)] else []
  | _ => [(1, d)]

/-- The unzip of the edge that starts at the stem of the vertex `v`, on an arrow diagram,
when the edge can be unzipped as an edge between two vertices or as a capped edge: the sum
over all ways to move each arrow end on the edge to one of its two copies. Otherwise the
diagram is returned unchanged. -/
def unzipFrom (v : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandFrom (End.leg v 0) with
  | none => [(1, d)]
  | some s =>
    match s.2.2 with
    | End.leg v' l =>
      if l = 0 ∧ EdgeUnzippable v v' d then
        (splitWord s.2.1).map fun p => (1, edgeUnzipWith v v' p.fst p.snd d)
      else [(1, d)]
    | End.cap c =>
      if DiscUnzippable v c d then
        (splitWord s.2.1).map fun p => (1, discUnzipWith v c p.fst p.snd d)
      else [(1, d)]
    | End.tangle _ => [(1, d)]

/-- The unzip of the edge at the stem `ε` of a vertex, on an arrow diagram: every arrow end
on the edge is replaced by the sum of its two lifts to the two copies of the edge, so a
diagram with `k` arrow ends on the edge is sent to a sum of `2 ^ k` diagrams. The cases are
those of the unzip of foams; where the edge cannot be unzipped the diagram is returned
unchanged. -/
def unzip (ε : End) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match ε with
  | End.leg v l =>
    if l = 0 then
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => unzipFrom v d
      | none, some (End.leg v' l', _, _) => if l' = 0 then unzipFrom v' d else [(1, d)]
      | none, some (End.cap c, _, _) =>
        if DiscUnzippable v c
            (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
          (unzipFrom v
            (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2))).map
            fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
        else [(1, d)]
      | _, _ => [(1, d)]
    else [(1, d)]
  | _ => [(1, d)]

/-- The **auxiliary operations on arrow diagrams**, each sending a diagram to a signed sum of
diagrams, given as the list of its terms with their signs. They act at an end `ε` of the
edge concerned:

* the orientation switch `Sum.inl (Sum.inl ε)` reverses the edge and multiplies the diagram
  by `-1` for every arrow end on it, heads and tails alike;
* the unzip `Sum.inl (Sum.inr (Sum.inl ε))`, with `ε` the stem of a vertex, doubles the edge
  at `ε`, which is an edge between the stems of two vertices or a capped edge as for foams,
  and sends the diagram to the sum over all ways to move each arrow end on the edge to one of
  its two copies;
* the deletion `Sum.inl (Sum.inr (Sum.inr ε))` of a long strand sends a diagram with an arrow
  end on the strand to zero and removes the strand from the others;
* wenjugation `Sum.inr ()` multiplies the diagram by `-1` for every arrow tail.

See more: bar-natan-dancso-w-knotted-ii p.39
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: an unzip is named by a stem end of its edge (for a capped edge: the stem, not the cap); every other selector, and one of an edge of the wrong sort for switch or deletion, returns the diagram unchanged; a wen on an unzipped edge goes to both copies; wenjugation also exchanges the two vertex types. -/
def aux : (End ⊕ End ⊕ End) ⊕ Unit → Diagram Unit → List (ℤ × Diagram Unit)
  | Sum.inl (Sum.inl ε) => switch ε
  | Sum.inl (Sum.inr (Sum.inl ε)) => unzip ε
  | Sum.inl (Sum.inr (Sum.inr ε)) => delete ε
  | Sum.inr _ => wenjugate

end ArrowOp

/-! ### Arrow diagrams on strands, placed on a skeleton -/

/-- The arrow diagram on the skeleton `s` that carries the diagram `D` on `n` of its edges:
the word of strand `i` of `D` is put on the edge of `s` that starts at the end `e i`, after
the marks that this edge already carries. -/
def StrandDiagram.place {n : ℕ} (s : Diagram Unit) (e : Fin n → End) (D : StrandDiagram n) :
    Diagram Unit :=
  (s.setStrands (s.strands.map fun t =>
    (t.1, t.2.1 ++ ((List.finRange n).filter fun i => e i = t.1).flatMap
      (fun i => (D.1 i).map (Sum.elim Mark.over Mark.under)), t.2.2))).setChords
    (List.replicate D.degree ())

/-! ### Relations between arrow diagrams -/

namespace ArrowRel

/-- Move the mark `m` next to the mark `m'`: immediately before `m'` on its edge when
`before` is true, immediately after it otherwise. -/
def reattach (d : Diagram Unit) (m m' : Mark) (before : Bool) : Diagram Unit :=
  d.bindMarks fun e =>
    if e = m then [] else if e = m' then (if before then [m, m'] else [m', m]) else [e]

/-- The two diagrams of a TC relation, with their signs: the tail of the arrow `a` placed
immediately before, respectively immediately after, the tail of the arrow `b`. -/
def tcTerms (d : Diagram Unit) (a b : ℕ) : List (ℤ × Diagram Unit) :=
  [(1, reattach d (Mark.over a) (Mark.over b) true),
    ((-1), reattach d (Mark.over a) (Mark.over b) false)]

/-- The two diagrams of an RI relation, with their signs: the head of the arrow `a` placed
immediately before, respectively immediately after, its own tail. -/
def riTerms (d : Diagram Unit) (a : ℕ) : List (ℤ × Diagram Unit) :=
  [(1, reattach d (Mark.under a) (Mark.over a) true),
    ((-1), reattach d (Mark.under a) (Mark.over a) false)]

/-- The four diagrams of a 4T relation, with their signs: the head of the arrow `a` placed
immediately before and immediately after the tail of the arrow `b`, then immediately before
and immediately after the head of `b`. -/
def fourTTerms (d : Diagram Unit) (a b : ℕ) : List (ℤ × Diagram Unit) :=
  [(1, reattach d (Mark.under a) (Mark.over b) true),
    ((-1), reattach d (Mark.under a) (Mark.over b) false),
    (1, reattach d (Mark.under a) (Mark.under b) true),
    ((-1), reattach d (Mark.under a) (Mark.under b) false)]

/-- The three diagrams of a VI relation at the vertex `v`, with their signs: the arrow end
`m` placed on each of the three edges at `v`, nearest to `v`, with the sign `1` when the
edge points towards the vertex and `-1` when it points away from it. -/
def viTerms (d : Diagram Unit) (v : ℕ) (m : Mark) : List (ℤ × Diagram Unit) :=
  (List.finRange 3).map fun l =>
    (if d.isOut (End.leg v l) then 1 else (-1),
      insertAt (End.leg v l) m (d.bindMarks fun e => if e = m then [] else [e]))

/-- The diagram of a CP relation: the head of the arrow `a` placed on the capped edge number
`k`, nearest to the cap. -/
def cpTerm (d : Diagram Unit) (k a : ℕ) : Diagram Unit :=
  insertAt (End.cap k) (Mark.under a) (d.bindMarks fun e => if e = Mark.under a then [] else [e])

/-- The diagrams obtained from `d` by one of the wen relations that keep the sign: FR for a
head (a wen immediately before the head of an arrow is moved after it), W² (the first pair
of neighbouring wens is removed from every edge and closed component), CW (a wen that is the
mark next to a cap is removed) and TV (three wens, one on each edge at a vertex and each the
mark next to the vertex, are removed and the type of the vertex is changed). -/
def wenMoves (d : Diagram Unit) : List (Diagram Unit) :=
  (List.range d.chords.length).map (fun c => d.mapWords (swapAdj Mark.wen (Mark.under c))) ++
    [d.mapWords dropWens] ++
    (List.range d.caps).filterMap (fun k =>
      if NextTo Mark.wen (End.cap k) d then some (dropAt (End.cap k) d) else none) ++
    (List.range d.vertices.length).filterMap fun v =>
      if NextTo Mark.wen (End.leg v 0) d ∧
          NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
          NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) then
        some ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
          (d.vertices.modify v not))
      else none

/-- The diagrams obtained from `d` by FR for a tail: a wen immediately before the tail of an
arrow is moved after it. -/
def wenTailMoves (d : Diagram Unit) : List (Diagram Unit) :=
  (List.range d.chords.length).filterMap fun c =>
    if Before Mark.wen (Mark.over c) d then some (d.mapWords (swapAdj Mark.wen (Mark.over c)))
    else none

end ArrowRel

/-- The formal combination of arrow diagrams with the listed integer coefficients. -/
noncomputable def ArrowRel.formalSum (K : Type*) [Field K] (ts : List (ℤ × Diagram Unit)) :
    Diagram Unit →₀ K :=
  (ts.map fun t => Finsupp.single t.2 (t.1 : K)).sum

/-- The **relations of arrow diagrams on foam skeleta**: the combinations of arrow diagrams
declared zero, each for every valid diagram in which it can be read.

* The difference of two equal diagrams, or of two that differ by renumbering the arrows.
* TC: the tail of an arrow `a` just before the tail of an arrow `b`, minus the same just
  after it.
* 4T: the head of `a` just before the tail of `b` minus the same just after it, plus the
  head of `a` just before the head of `b` minus the same just after it.
* RI, when `ri` is `true`: the head of an arrow just before its own tail minus the same just
  after it. This relation belongs to `𝒜ˢʷ` only; with `ri` equal to `false` the relations
  are those of the full version `𝒜ʷ`.
* VI: the signed sum of the three diagrams with a given arrow end next to a vertex on each
  of its three edges, `+` on the edges pointing towards the vertex and `-` on the others.
* CP: a diagram with an arrow head next to a cap.
* When `o` is `false` (skeleta with wens): FR (a wen commutes with a neighbouring arrow
  head and anticommutes with a tail), W² (two neighbouring wens cancel), CW (a wen next to
  a cap is removed) and TV (three wens around a vertex are removed and the vertex changes
  type).

RI identifies an isolated arrow with the one pointing the other way, `D_L = D_R`; it is the
graded form of spinning a kink. It does not set the isolated arrow to zero (in Part I that is FI,
the relation of the unframed theory): `D_A = D_L = D_R` is a free generator of `𝒜ˢʷ(↑₁)`, and the
one-wheel, which is the difference of the two, vanishes.

See more: bar-natan-dancso-w-knotted-ii p.38
See more: bar-natan-dancso-w-knotted-ii p.47
See more: bar-natan-dancso-w-knotted-i p.26
Convention: o = false: §4.3 (p.38), with wens; o = true: §4.6 (p.47: 4T, TC, VI, CP, RI alone, for wen-free skeleta); ri is true unless given (𝒜ˢʷ); RI is D_L = D_R as worded in Part I, p.26; vertices and caps belong to the skeleton, so only arrows are renumbered; marks are ordered by edge direction. -/
def ArrowRel (K : Type*) [Field K] (o : Bool) (ri : Bool := true) :
    Set (Diagram Unit →₀ K) :=
  {r | ∃ d d' : Diagram Unit, d.Valid ∧ d'.Valid ∧
      (Same d d' ∨ ∃ σ : ℕ → ℕ, d' = d.mapMarks (Mark.map σ)) ∧
      r = Finsupp.single d 1 - Finsupp.single d' 1} ∪
    {r | ∃ (d : Diagram Unit) (a b : ℕ), d.Valid ∧ a ∈ Finset.range d.chords.length ∧
      b ∈ Finset.range d.chords.length ∧ a ≠ b ∧
      (r = ArrowRel.formalSum K (ArrowRel.tcTerms d a b) ∨
        r = ArrowRel.formalSum K (ArrowRel.fourTTerms d a b))} ∪
    {r | ri = true ∧ ∃ (d : Diagram Unit) (a : ℕ), d.Valid ∧
      a ∈ Finset.range d.chords.length ∧ r = ArrowRel.formalSum K (ArrowRel.riTerms d a)} ∪
    {r | ∃ (d : Diagram Unit) (v : ℕ) (m : Mark), d.Valid ∧
      v ∈ Finset.range d.vertices.length ∧ m ∈ d.marks ∧ m ≠ Mark.wen ∧
      r = ArrowRel.formalSum K (ArrowRel.viTerms d v m)} ∪
    {r | ∃ (d : Diagram Unit) (k a : ℕ), d.Valid ∧ k ∈ Finset.range d.caps ∧
      a ∈ Finset.range d.chords.length ∧ r = Finsupp.single (ArrowRel.cpTerm d k a) 1} ∪
    {r | o = false ∧ ∃ d d' : Diagram Unit, d.Valid ∧ d'.Valid ∧ d' ∈ ArrowRel.wenMoves d ∧
      r = Finsupp.single d 1 - Finsupp.single d' 1} ∪
    {r | o = false ∧ ∃ d d' : Diagram Unit, d.Valid ∧ d' ∈ ArrowRel.wenTailMoves d ∧
      r = Finsupp.single d 1 + Finsupp.single d' 1}

/-! ### The operations on formal combinations -/

namespace ArrowSpace

/-- The terms of an operation on the diagram `d`, kept to valid diagrams: no term when `d` is
not valid; the listed terms `ts` when each of them is a valid diagram; otherwise the diagram
`d` itself. -/
def guard (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)) : List (ℤ × Diagram Unit) :=
  if d.Valid then (if ∀ t ∈ ts, t.2.Valid then ts else [(1, d)]) else []

/-- The disjoint union of two diagrams, kept to valid diagrams: the disjoint union when both
diagrams are valid, and no term otherwise. -/
def juxtTerms (a b : Diagram Unit) : List (ℤ × Diagram Unit) :=
  if a.Valid ∧ b.Valid then [(1, Diagram.juxt a b)] else []

/-- An auxiliary operation on formal combinations of arrow diagrams: a valid diagram is sent
to the signed sum of the diagrams that the operation gives, when these are valid, and to
itself otherwise; a diagram that is not valid is sent to zero. -/
noncomputable def auxLin (K : Type*) [Field K] (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun d => ArrowRel.formalSum K (guard d (ArrowOp.aux i d))

/-- The action of a wiring diagram on formal combinations of arrow diagrams: a valid diagram
is sent to the diagram that the wiring diagram gives, when this is valid, and to itself
otherwise; a diagram that is not valid is sent to zero. -/
noncomputable def rewireLin (K : Type*) [Field K] {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun d => ArrowRel.formalSum K (guard d [(1, Diagram.rewire W d)])

/-- The disjoint union of formal combinations of arrow diagrams, linear in both: the
disjoint union of two valid diagrams, and zero when one of the two diagrams is not valid. -/
noncomputable def juxtLin (K : Type*) [Field K] :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun a => Finsupp.linearCombination K fun b =>
    ArrowRel.formalSum K (juxtTerms a b)

/-- A subspace of the formal combinations of arrow diagrams is stable when it is preserved
by disjoint union with any valid diagram on either side, by the action of every wiring
diagram and by every auxiliary operation, all of them taken on valid diagrams only. -/
def Stable (K : Type*) [Field K] (N : Submodule K (Diagram Unit →₀ K)) : Prop :=
  (∀ a, ∀ x ∈ N, juxtLin K (Finsupp.single a 1) x ∈ N) ∧
    (∀ a, ∀ x ∈ N, juxtLin K x (Finsupp.single a 1) ∈ N) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (W : WiringDiagram ins out),
      ∀ x ∈ N, rewireLin K W x ∈ N) ∧
    ∀ i, ∀ x ∈ N, auxLin K i x ∈ N

end ArrowSpace

end WFoamB
