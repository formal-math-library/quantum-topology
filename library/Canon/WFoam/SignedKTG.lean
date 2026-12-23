import Canon.WFoam.Foam

/-!
# Signed knotted trivalent graphs

The diagrams and operations of the signed long knotted trivalent graphs of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*, Section 4.7 (Definition 4.24): framed
trivalent tangles with one or two ends in three-space, whose vertices carry a cyclic order of
their three edges, a sign and a distinguished edge, with the orientation switches, the edge
unzips, the insertions of tangles with two ends, the disjoint unions of tangles with one end
and the stick-on operations.

A knotted graph is given by a diagram in the plane, up to the Reidemeister moves; a diagram in
the plane is recorded by its Gauss diagram, a value of the type `WFoamB.Diagram Bool` of the
w-tangled foams, read as follows. The entry of a vertex in the list of vertices is its sign,
`true` for a positive vertex; the leg `0` of a vertex is its distinguished edge, and the legs
`0`, `1`, `2` follow each other counterclockwise around the vertex. There are no caps and no
wens. An edge is named by one of its ends, and a closed component, which has no end, by its
number in the list of the closed components. A Gauss diagram is that of a diagram in the plane
exactly when the surface on which it can be drawn is a sphere, which is a count of the faces
that its crossings and vertices cut out (`WFoamB.SKTG.Planar`).

## Main definitions

* `WFoamB.SKTG.IsDiagram`: the Gauss diagrams of the plane diagrams of trivalent tangles with
  one or two ends.
* `WFoamB.SKTG.Isotopic`: isotopy, the equivalence relation that the Reidemeister moves
  between them generate.
* `WFoamB.SKTG.unary`, `WFoamB.SKTG.binary`: the operations, on diagrams.
-/

namespace WFoamB

open Diagram

namespace SKTG

/-! ### Diagrams in the plane -/

/-- A place at which a piece of an edge is attached to a crossing, a vertex or a tangle end:
a side of a passage through a crossing (`false` for the side on which the edge arrives at the
crossing, `true` for the side on which it leaves), or an end of the skeleton. -/
abbrev Port : Type := (Mark × Bool) ⊕ End

/-- The pieces into which the marks `w` cut an edge that runs from the place `a` to the place
`b`, each given by the two places that it joins. -/
def wordLinks : Port → List Mark → Port → List (Port × Port)
  | a, [], b => [(a, b)]
  | a, x :: t, b => (a, Sum.inl (x, false)) :: wordLinks (Sum.inl (x, true)) t b

/-- The pieces of the edges and of the closed components of a diagram between consecutive
marks, each given by the two places that it joins. A closed component without marks has no
piece. -/
def links {σ : Type} (d : Diagram σ) : List (Port × Port) :=
  d.strands.flatMap (fun s => wordLinks (Sum.inr s.1) s.2.1 (Sum.inr s.2.2)) ++
    d.loops.flatMap fun w =>
      match w with
      | [] => []
      | x :: t => wordLinks (Sum.inl (x, true)) t (Sum.inl (x, false))

/-- The place at the other end of the piece of an edge attached at the place `p`. -/
def across {σ : Type} (d : Diagram σ) (p : Port) : Port :=
  match (links d).find? (fun l => l.1 = p) with
  | some l => l.2
  | none => ((links d).find? (fun l => l.2 = p)).elim p Prod.fst

/-- The next place counterclockwise around a crossing, a vertex or the tangle ends. At a
positive crossing the four places follow each other counterclockwise in the order: the over
strand leaves, the under strand leaves, the over strand arrives, the under strand arrives; at
a negative crossing the over and the under strand exchange their roles. At a vertex the legs
`0`, `1`, `2` follow each other counterclockwise. The two ends of a tangle with two ends count
as one point, at which the tangle is closed up; the end of a tangle with one end is alone. -/
def turn (d : Diagram Bool) : Port → Port
  | Sum.inl (Mark.over c, b) => Sum.inl (Mark.under c, b == sgn d c)
  | Sum.inl (Mark.under c, b) => Sum.inl (Mark.over c, b != sgn d c)
  | Sum.inl (Mark.wen, b) => Sum.inl (Mark.wen, b)
  | Sum.inr (End.tangle i) => Sum.inr (End.tangle (if d.ends = 2 then 1 - i else i))
  | Sum.inr (End.leg v l) => Sum.inr (End.leg v (l + 1))
  | Sum.inr (End.cap c) => Sum.inr (End.cap c)

/-- All the places of a diagram: four at each crossing and the ends of the skeleton. -/
def ports {σ : Type} (d : Diagram σ) : List Port :=
  (List.range d.chords.length).flatMap (fun c =>
    [Sum.inl (Mark.over c, false), Sum.inl (Mark.over c, true),
      Sum.inl (Mark.under c, false), Sum.inl (Mark.under c, true)]) ++
    d.skeletonEnds.map Sum.inr

/-- The number of cycles of the permutation of `0, …, n - 1` whose values are listed in `f`:
the number of the `i` whose cycle contains none of `0, …, i - 1`. -/
def cycleCount (f : List ℕ) : ℕ :=
  ((List.range f.length).filter fun i =>
    (List.range i).all fun j =>
      decide (j ∉ List.iterate (fun k => f.getD k k) i f.length)).length

/-- One step of the spreading of labels: every `i` takes the least of its own label and of
the labels of `f i` and `g i`. -/
def spread (f g lab : List ℕ) : List ℕ :=
  (List.range lab.length).map fun i =>
    min (lab.getD i i) (min (lab.getD (f.getD i i) i) (lab.getD (g.getD i i) i))

/-- The number of orbits of the group generated by two permutations of `0, …, n - 1` whose
values are listed in `f` and `g`: every `i` is labelled by the least element of its orbit,
found by spreading the labels `n` times, and the `i` that keep their own label are counted. -/
def orbitCount (f g : List ℕ) : ℕ :=
  ((List.range f.length).filter fun i =>
    ((spread f g)^[f.length] (List.range f.length)).getD i i = i).length

/-- The list of the numbers of the places `h p`, for the places `p` of a diagram in order. -/
def portMap {σ : Type} (d : Diagram σ) (h : Port → Port) : List ℕ :=
  (ports d).map fun p => (ports d).idxOf (h p)

/-- A Gauss diagram is **planar** when it is the Gauss diagram of a diagram drawn in the
plane, in which the edges at every vertex follow each other counterclockwise in the order of
their numbers and, for a tangle with two ends, both ends reach the unbounded region. The
crossings, the vertices and the tangle ends, joined by the pieces of the edges, form a graph
with a cyclic order of the pieces at every point, the counterclockwise order that the signs
of the crossings and the numbers of the legs prescribe. Walking along a piece and turning to
the next piece at its end traces the faces of the surface on which the graph is drawn with
these cyclic orders, and the graph is planar exactly when every connected part of it is drawn
on a sphere: `V + F = E + 2 C` for the numbers `V` of points, `E` of pieces, `F` of faces and
`C` of connected parts. -/
def Planar (d : Diagram Bool) : Prop :=
  cycleCount (portMap d (turn d)) + cycleCount (portMap d fun p => turn d (across d p)) =
    (ports d).length / 2 + 2 * orbitCount (portMap d (across d)) (portMap d (turn d))

instance (d : Diagram Bool) : Decidable (Planar d) := by
  unfold Planar
  infer_instance

/-- The **diagrams of signed knotted trivalent graphs**: the Gauss diagrams of the plane
diagrams of trivalent tangles with one or two ends whose edges are directed and whose
vertices carry a cyclic order of their three edges, a sign and a distinguished edge. The
entry of a vertex in the list of vertices is its sign, `true` for a positive vertex; the leg
`0` of a vertex is its distinguished edge, and the cyclic order of the three edges is that of
the legs `0`, `1`, `2`, which is counterclockwise in the plane. Such a diagram is a valid
diagram without caps and wens, with one or two tangle ends, that is planar.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: a tangle in space is given by a plane diagram, recorded as a Gauss diagram: the passages through the crossings along every edge and the signs of the crossings; vertices are numbered; leg 0 of a vertex is its distinguished edge, legs 0, 1, 2 follow counterclockwise, the entry true is the sign +. -/
def IsDiagram (d : Diagram Bool) : Prop :=
  d.Valid ∧ d.caps = 0 ∧ Mark.wen ∉ d.marks ∧ (d.ends = 1 ∨ d.ends = 2) ∧ Planar d

instance (d : Diagram Bool) : Decidable (IsDiagram d) := by
  unfold IsDiagram
  infer_instance

/-! ### The Reidemeister moves -/

/-- The fourth Reidemeister move at the leg `l` of the vertex `v`, applied to the crossing `c`
of a piece `P` of an edge with that leg, next to `v`: the piece is moved across the vertex,
and crosses the two other legs instead, next to `v`. For `up = true` the piece passes over,
for `up = false` it passes under. The crossing `c` becomes the crossing with the leg `l + 1`
and a new crossing, numbered last, is the crossing with the leg `l + 2`. The sign of the
crossing with one of these legs is the sign of `c` exactly when, of that leg and the leg `l`,
one points away from `v` and the other points towards `v`. On `P` the two passages are
consecutive, and `P` meets the leg `l + 1` first exactly when it crosses the leg `l` from the
side of the leg `l + 1`: when `((sign of c) = (the leg l points away from v)) = up`. -/
def slide (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) (d : Diagram Bool) : Diagram Bool :=
  let n := d.chords.length
  let onLeg : ℕ → Mark := fun k => if up then Mark.under k else Mark.over k
  let onP : ℕ → Mark := fun k => if up then Mark.over k else Mark.under k
  let away : Leg → Bool := fun k => (d.strandFrom (End.leg v k)).isSome
  let s := sgn d c
  let d₁ := d.bindMarks (fun z =>
    if z = onLeg c then []
    else if z = onP c then (if (s == away l) == up then [onP c, onP n] else [onP n, onP c])
    else [z])
  let d₂ := insertAt (End.leg v (l + 2)) (onLeg n) (insertAt (End.leg v (l + 1)) (onLeg c) d₁)
  d₂.setChords (d.chords.set c (if away l != away (l + 1) then s else !s) ++
    [if away l != away (l + 2) then s else !s])

/-- The fourth Reidemeister move: a piece of an edge that crosses one of the three edges at a
vertex next to the vertex, over or under, is moved across the vertex. -/
def Slide (d d' : Diagram Bool) : Prop :=
  ∃ up : Bool, ∃ v ∈ List.range d.vertices.length, ∃ l : Leg, ∃ c ∈ crossings d,
    NextTo (if up then Mark.under c else Mark.over c) (End.leg v l) d ∧ d' = slide up v l c d

instance (d d' : Diagram Bool) : Decidable (Slide d d') := by
  unfold Slide
  infer_instance

/-- Two diagrams are the same diagram written differently: they have the same tangle ends,
vertices, caps and chords, the same edges, listed in a possibly different order, and the same
closed components in the same order, each read from a possibly different starting point. -/
def Relisted {σ : Type} (d d' : Diagram σ) : Prop :=
  d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.caps = d.caps ∧ d'.chords = d.chords ∧
    d'.strands.Perm d.strands ∧
    d'.loops.map (fun w => (w : Cycle Mark)) = d.loops.map (fun w => (w : Cycle Mark))

instance {σ : Type} [DecidableEq σ] (d d' : Diagram σ) : Decidable (Relisted d d') := by
  unfold Relisted
  infer_instance

/-- A Reidemeister move between two diagrams of signed knotted trivalent graphs, each move
stated in one direction: the same diagram written differently, a renumbering of the
crossings, the spun first move, which turns a kink over and keeps its sign, the second and
the third move, or the fourth move, which moves a piece of an edge over or under a vertex.
The vertices and the closed components keep their numbers, and the vertices their signs and
distinguished edges. -/
def Move (d d' : Diagram Bool) : Prop :=
  IsDiagram d ∧ IsDiagram d' ∧
    (Relisted d d' ∨ Renumber d d' ∨ MoveR1s d d' ∨ MoveR2 d d' ∨ MoveR3 d d' ∨ Slide d d')

instance (d d' : Diagram Bool) : Decidable (Move d d') := by
  unfold Move
  infer_instance

/-- **Isotopy of signed knotted trivalent graphs**, between their diagrams: two diagrams are
isotopic when a finite sequence of Reidemeister moves of framed knotted graphs, each applied
forwards or backwards, leads from one to the other. The moves are the spun first move, which
turns a kink over and keeps its sign, the second and the third move, and the fourth move,
which moves a piece of an edge over or under a vertex; the vertices and the closed components
keep their numbers, and the vertices their signs and distinguished edges. It is the
equivalence relation that the moves generate; these are the moves R1', R2, R3, R4 of
Bar-Natan–Dancso, Homomorphic expansions for knotted trivalent graphs, Section 2.

Diagrams are isotopic exactly when the framed trivalent tangles in space that they draw are
isotopic (`RefinedNotions.TrivalentIsotopy.IsDiagramOf.isotopic_iff`); the numbers serve as names
only (`RefinedNotions.TrivalentIsotopy.IsDiagramOf.exists_isotopic_renumbered_iff`).

See more: bar-natan-dancso-w-knotted-ii p.47
See more: bar-natan-dancso-w-knotted-ii p.48
Convention: graphs are framed; their isotopy is, on plane diagrams with the blackboard framing read as Gauss diagrams, the equivalence generated by R1', R2, R3, R4; vertices and closed components are numbered, naming edges, and isotopy keeps the numbers: other numberings count as different. -/
def Isotopic (d d' : Diagram Bool) : Prop :=
  Relation.EqvGen Move d d'

/-! ### The operations on diagrams -/

/-- The names of the edges and closed components of a diagram: an edge is named by one of its
ends (`Sum.inl ε`), and a closed component by its number in the list of the closed components
(`Sum.inr k`). -/
abbrev Edge : Type := End ⊕ ℕ

/-- The names of the operations with one input: the orientation switch of an edge or closed
component (`Sum.inl e`), and the unzip of the edge at an end (`Sum.inr ε`). -/
abbrev Op₁ : Type := Edge ⊕ End

/-- The names of the operations with two inputs: the insertion into an edge or closed
component (`Sum.inl e`), the disjoint union (`Sum.inr (Sum.inl ())`), and the two stick-ons
onto an edge or closed component `e`, at a positive new vertex (`Sum.inr (Sum.inr (e, true))`)
or at a negative one (`Sum.inr (Sum.inr (e, false))`). -/
abbrev Op₂ : Type := Edge ⊕ Unit ⊕ (Edge × Bool)

/-- The list of the signs of the vertices after the orientation of an edge is reversed at
the end `ε`: the sign of the vertex changes when `ε` is one of its two legs that are not
distinguished. -/
def flipAt : End → List Bool → List Bool
  | End.leg v l, vs => if l = 0 then vs else vs.modify v not
  | _, vs => vs

/-- The orientation switch of the edge at the end `ε`, for diagrams whose chords carry the
attributes `σ`: the edge is reversed, `flip` is applied to the chords that have exactly one
mark on it, and the sign of the vertex at an end of the edge changes when the edge is not the
distinguished edge of that vertex. An edge that joins the two legs of a vertex that are not
distinguished changes its sign twice. -/
def switchWith {σ : Type} (flip : σ → σ) (ε : End) (d : Diagram σ) : Diagram σ :=
  match d.strandAt ε with
  | none => d
  | some s => (d.switch flip ε).setVertices (flipAt s.2.2 (flipAt s.1 d.vertices))

/-- The orientation switch of the edge at the end `ε` of a diagram of a knotted graph: the
edge is reversed, the crossings of this edge with other edges change sign, and the sign of a
vertex at which the edge is not distinguished changes. -/
def switch (ε : End) (d : Diagram Bool) : Diagram Bool :=
  switchWith not ε d

/-- The orientation switch of the closed component number `k`, for diagrams whose chords
carry the attributes `σ`: its word of marks is read backwards and `flip` is applied to the
chords that have exactly one mark on it. A diagram with no such component is returned
unchanged. -/
def switchLoop {σ : Type} (flip : σ → σ) (k : ℕ) (d : Diagram σ) : Diagram σ :=
  match d.loops[k]? with
  | none => d
  | some w =>
    (d.setLoops (d.loops.set k w.reverse)).setChords
      (d.chords.zipIdx.map fun a =>
        if Mark.over a.2 ∈ w ↔ Mark.under a.2 ∈ w then a.1 else flip a.1)

/-- Unzip the edge from the leg `0` of `v` to the leg `0` of `v'`, the two new edges carrying
the words `ww` and `we`. Seen along the edge, the leg `1` of `v` and the leg `2` of `v'` lie
to its left, the leg `2` of `v` and the leg `1` of `v'` to its right: the edge is removed, the
leg `1` of `v` is continued by `ww` and then by the leg `2` of `v'`, the leg `2` of `v` by
`we` and then by the leg `1` of `v'`, and the two vertices disappear, the remaining ones
being renumbered in order. -/
def unzipWith {σ : Type} (v v' : ℕ) (ww we : List Mark) (d : Diagram σ) : Diagram σ :=
  match d.strandFrom (End.leg v 0) with
  | none => d
  | some s =>
    let d₁ : Diagram σ := d.setStrands
      ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) :: d.strands.erase s)
    let d₂ :=
      fuse (End.leg v' 1) (fuse (End.leg v 2) (fuse (End.leg v' 2) (fuse (End.leg v 1) d₁)))
    (d₂.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
      ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))

/-- The edge from the distinguished leg of the vertex `v` to the distinguished leg of the
vertex `v'` can be unzipped: `v` and `v'` are two different vertices of opposite signs, the
two other legs of `v` point towards `v`, and the two other legs of `v'` point away from
`v'`. -/
def Unzippable {σ : Type} (v v' : ℕ) (d : Diagram σ) : Prop :=
  v ≠ v' ∧ d.vertices.getD v true ≠ d.vertices.getD v' true ∧
    d.isOut (End.leg v 1) = true ∧ d.isOut (End.leg v 2) = true ∧
    (d.strandFrom (End.leg v' 1)).isSome ∧ (d.strandFrom (End.leg v' 2)).isSome

instance {σ : Type} (v v' : ℕ) (d : Diagram σ) : Decidable (Unzippable v v' d) := by
  unfold Unzippable
  infer_instance

/-- What a passage through a crossing becomes when the edge with the word `w`, which starts
at the distinguished leg of a vertex of sign `t`, is doubled; `signs` are the signs of the
crossings, `n` in number. The two copies of the edge are the left and the right one, seen
along the edge, and `far` says whether the passage is on the far copy, which is the left one
for `t` true and the right one otherwise; it is `false` for a passage on the near copy or on
another edge. A passage over or under the doubled edge becomes two consecutive passages, in
the order in which the strand meets the two copies: it meets the right copy first when it
passes under the edge at a positive crossing or over it at a negative one, and the left copy
first otherwise. The copy of the crossing `c` in which the over strand is the far copy is
numbered `c + n`, the copy in which the under strand is the far copy is numbered `c + 2 * n`,
and `c + 3 * n` when both are. -/
def doubleMark (signs : List Bool) (t : Bool) (w : List Mark) (far : Bool) : Mark → List Mark
  | Mark.over c =>
    let k := c + if far then signs.length else 0
    if Mark.under c ∈ w then
      if signs.getD c true == t then [Mark.over (k + 2 * signs.length), Mark.over k]
      else [Mark.over k, Mark.over (k + 2 * signs.length)]
    else [Mark.over k]
  | Mark.under c =>
    let k := c + if far then 2 * signs.length else 0
    if Mark.over c ∈ w then
      if signs.getD c true == t then [Mark.under k, Mark.under (k + signs.length)]
      else [Mark.under (k + signs.length), Mark.under k]
    else [Mark.under k]
  | x => [x]

/-- The doubling of the edge with the word `w` that starts at the distinguished leg of the
vertex `v`: the diagram in which every passage through a crossing is replaced by its copies,
as in `doubleMark`, with four times as many crossings, and the words of the near and of the
far copy of the edge. -/
def doubleEdge (v : ℕ) (w : List Mark) (d : Diagram Bool) :
    Diagram Bool × List Mark × List Mark :=
  ((d.bindMarks (doubleMark d.chords (d.vertices.getD v true) w false)).setChords
      (d.chords ++ d.chords ++ d.chords ++ d.chords),
    w.flatMap (doubleMark d.chords (d.vertices.getD v true) w false),
    w.flatMap (doubleMark d.chords (d.vertices.getD v true) w true))

/-- Unzip the edge that starts at the leg `0` of the vertex `v`, when it can be unzipped: it
runs to the leg `0` of another vertex `v'`, the two other legs of `v` point towards `v`,
those of `v'` away from `v'`, and the two vertices have opposite signs. The edge is doubled,
every crossing on it becoming two crossings (four for a crossing of the edge with itself); a
strand that passes under the edge from its right meets the right copy first, and such a
crossing is positive. Otherwise the diagram is returned unchanged. -/
def unzipFrom (v : ℕ) (d : Diagram Bool) : Diagram Bool :=
  match d.strandFrom (End.leg v 0) with
  | some (_, w, End.leg v' l) =>
    if l = 0 ∧ Unzippable v v' d then
      compact (unzipWith v v'
        (if d.vertices.getD v true then (doubleEdge v w d).2.2 else (doubleEdge v w d).2.1)
        (if d.vertices.getD v true then (doubleEdge v w d).2.1 else (doubleEdge v w d).2.2)
        (doubleEdge v w d).1)
    else d
  | _ => d

/-- The unzip of the edge at the end `ε`, the distinguished leg of a vertex: the edge is
doubled, and the two copies continue the edges next to it at its two ends. It applies to an
edge that is distinguished at both of its ends, which are different vertices of opposite
signs, when the two other edges at the vertex where it starts point towards that vertex and
the two other edges at the vertex where it stops point away from it. In all other cases the
diagram is returned unchanged. -/
def unzip (ε : End) (d : Diagram Bool) : Diagram Bool :=
  match ε with
  | End.leg v l =>
    if l = 0 then
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => unzipFrom v d
      | none, some (End.leg v' l', _, _) => if l' = 0 then unzipFrom v' d else d
      | _, _ => d
    else d
  | _ => d

/-- The tangle with two ends `S` can be inserted into an edge: it has two tangle ends, at one
of which an edge starts while at the other an edge stops. -/
def Insertable {σ : Type} (S : Diagram σ) : Prop :=
  S.ends = 2 ∧ S.isOut (End.tangle 0) ≠ S.isOut (End.tangle 1)

instance {σ : Type} (S : Diagram σ) : Decidable (Insertable S) := by
  unfold Insertable
  infer_instance

/-- Insert the tangle `S` with two ends into the edge of `T` at the end `ε`, at the start of
that edge: the edge runs from its start to the end of `S` at which an edge of `S` starts,
and the edge of `S` that stops at its other end is continued by the marks of the edge of `T`.
The vertices and the chords of `S` are numbered after those of `T`. When `T` has no edge at
`ε`, or `S` cannot be inserted, `T` is returned unchanged. -/
def insert {σ : Type} (ε : End) (T S : Diagram σ) : Diagram σ :=
  match T.strandAt ε with
  | none => T
  | some s =>
    if Insertable S then
      let i : ℕ := if S.isOut (End.tangle 0) then 1 else 0
      ((fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
        ((juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
          (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) ::
            (juxt T S).strands.erase s)))).setEnds T.ends)
    else T

/-- Insert the tangle `S` with two ends into the closed component number `k` of `T`, at the
start of its word: the component is cut open there, it runs from the end of `S` at which an
edge of `S` stops, through its own marks, to the end of `S` at which an edge of `S` starts,
and is joined to these edges of `S`. If this closes up to a closed component again, that
component is listed first. When `T` has no closed component number `k`, or `S` cannot be
inserted, `T` is returned unchanged. -/
def insertLoop {σ : Type} (k : ℕ) (T S : Diagram σ) : Diagram σ :=
  match T.loops[k]? with
  | none => T
  | some w =>
    if Insertable S then
      let i : ℕ := if S.isOut (End.tangle 0) then 1 else 0
      ((fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
        (((juxt T S).setStrands ((End.tangle (T.ends + (1 - i)), w, End.tangle (T.ends + i)) ::
          (juxt T S).strands)).setLoops ((juxt T S).loops.eraseIdx k)))).setEnds T.ends)
    else T

/-- The disjoint union of two tangles with one end each, a tangle with two ends: the end of
`T` is the end `0` and the end of `S` the end `1`. When one of them does not have exactly
one end, `T` is returned unchanged. -/
def union {σ : Type} (T S : Diagram σ) : Diagram σ :=
  if T.ends = 1 ∧ S.ends = 1 then juxt T S else T

/-- Stick the tangle `S` with one end onto the edge of `T` at the end `ε`, at the start of
that edge, at a vertex of sign `sg`: the edge is cut in two at a new vertex, numbered last, at
which the end of `S` is attached from the right of the edge, seen along it. At a positive
vertex the half of the edge that leaves the vertex is distinguished, at a negative vertex the
half that arrives at it; with the edge pointing up this is a vertex drawn as `Y`, respectively
as `λ`. The other forms of a vertex are obtained from these two by orientation switches. When
`T` has no edge at `ε`, or `S` does not have exactly one end, `T` is returned unchanged. -/
def stick {σ : Type} (ε : End) (sg : Bool) (T S : Diagram σ) : Diagram σ :=
  match T.strandAt ε with
  | none => T
  | some s =>
    if S.ends = 1 then
      let nv : ℕ := T.vertices.length + S.vertices.length
      let lIn : Leg := if sg then 1 else 0
      let lOut : Leg := if sg then 0 else 2
      let lS : Leg := if sg then 2 else 1
      Diagram.mk T.ends ((juxt T S).vertices ++ [sg]) (juxt T S).caps
        ((s.1, [], End.leg nv lIn) :: (End.leg nv lOut, s.2.1, s.2.2) ::
            (((juxt T S).mapEnds fun x =>
              if x = End.tangle T.ends then End.leg nv lS else x).strands.erase s))
        (juxt T S).loops (juxt T S).chords
    else T

/-- Stick the tangle `S` with one end onto the closed component number `k` of `T`, at the
start of its word, at a vertex of sign `sg`: the component becomes an edge from a new vertex,
numbered last, to the same vertex, and the end of `S` is attached at that vertex from the
right of the component, seen along it. The edge leaves a positive vertex and arrives at a
negative one at the distinguished leg. When `T` has no closed component number `k`, or `S`
does not have exactly one end, `T` is returned unchanged. -/
def stickLoop {σ : Type} (k : ℕ) (sg : Bool) (T S : Diagram σ) : Diagram σ :=
  match T.loops[k]? with
  | none => T
  | some w =>
    if S.ends = 1 then
      let nv : ℕ := T.vertices.length + S.vertices.length
      let lIn : Leg := if sg then 1 else 0
      let lOut : Leg := if sg then 0 else 2
      let lS : Leg := if sg then 2 else 1
      Diagram.mk T.ends ((juxt T S).vertices ++ [sg]) (juxt T S).caps
        ((End.leg nv lOut, w, End.leg nv lIn) ::
          ((juxt T S).mapEnds fun x =>
            if x = End.tangle T.ends then End.leg nv lS else x).strands)
        ((juxt T S).loops.eraseIdx k) (juxt T S).chords
    else T

/-- The **orientation switch and the unzip** of signed knotted trivalent graphs, on their
diagrams. An edge is named by one of its ends, and a closed component by its number in the
list of the closed components.

* The orientation switch of the edge at the end `ε` (`Sum.inl (Sum.inl ε)`) or of the closed
  component number `k` (`Sum.inl (Sum.inr k)`) reverses it; its crossings with the rest of
  the graph change sign in the Gauss diagram, and the sign of a vertex at an end of the edge
  changes unless the edge is the distinguished edge of that vertex.
* The unzip `Sum.inr ε` doubles the edge at the distinguished leg `ε` of a vertex, when the
  edge is distinguished at both of its ends, which are two vertices of opposite signs; the
  two copies continue the edges next to it at its two ends, and the two vertices disappear.

A Gauss diagram that is not a diagram of a signed knotted trivalent graph is returned
unchanged.

See more: bar-natan-dancso-w-knotted-ii p.49
See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.50
Convention: an unzip needs matching strand directions (p.50 calls the others illegal), as in [BND]: where the edge starts the two other edges point in, where it stops they point out; an edge is named by one of its ends, a closed component by its number; an operation that is not defined returns the diagram. -/
def unary (i : Op₁) (d : Diagram Bool) : Diagram Bool :=
  if IsDiagram d then
    match i with
    | Sum.inl (Sum.inl ε) => switch ε d
    | Sum.inl (Sum.inr k) => switchLoop not k d
    | Sum.inr ε => unzip ε d
  else d

/-- The **gluing of two diagrams** with chords of any sort by an operation with two inputs: the
tangle insertion of `S` into the edge at the end `ε` (`Sum.inl (Sum.inl ε)`) or into the closed
component number `k` (`Sum.inl (Sum.inr k)`) of `T`, the disjoint union
(`Sum.inr (Sum.inl ())`) of `T` and `S` with one end each, and the stick-on of `S`, with one
end, at a vertex of sign `sg` onto the edge at the end `ε` (`Sum.inr (Sum.inr (Sum.inl ε, sg))`)
or onto the closed component number `k` (`Sum.inr (Sum.inr (Sum.inr k, sg))`) of `T`. The edges
keep their crossings or chord ends, and those of `S` are numbered after those of `T`. An inserted
tangle stands at the start of the edge of `T`, along its direction; the new vertex of a stick-on is
numbered last, and the stuck-on edge, on the right of the edge of `T`, is not distinguished at it.
Inputs that do not fit an operation give back `T`. Plane diagrams are glued to plane diagrams
(`WFoamB.SKTG.IsDiagram.glue`) and isotopic ones to isotopic ones (`WFoamB.SKTG.Isotopic.glue`), so
the gluing acts on the signed knotted trivalent graphs.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: isotopic plane inputs give isotopic plane results (SKTG.Isotopic.glue), so it acts on KTGs; it serves Gauss diagrams, planar or not, chord diagrams and skeleta; inputs that do not fit give T; S goes at the start of T's edge, along it; a new vertex is last, with S on its right, not distinguished. -/
def glue {σ : Type} : Op₂ → Diagram σ → Diagram σ → Diagram σ
  | Sum.inl (Sum.inl ε) => insert ε
  | Sum.inl (Sum.inr k) => insertLoop k
  | Sum.inr (Sum.inl _) => union
  | Sum.inr (Sum.inr (Sum.inl ε, sg)) => stick ε sg
  | Sum.inr (Sum.inr (Sum.inr k, sg)) => stickLoop k sg

/-- The **tangle insertion, the disjoint union and the stick-on** of signed knotted trivalent
graphs, on their diagrams, for two inputs `T` and `S`. An edge of `T` is named by one of its
ends, and a closed component of `T` by its number in the list of the closed components.

* The insertion `Sum.inl e` puts a copy of the tangle `S` with two ends into the edge or
  closed component `e` of `T`.
* The disjoint union `Sum.inr (Sum.inl ())` of two tangles with one end each is a tangle
  with two ends: the juxtaposition of the two Gauss diagrams.
* The two stick-ons `Sum.inr (Sum.inr (e, sg))` attach the end of the tangle `S` with one end
  to the edge or closed component `e` of `T`, from its right, at a new vertex of sign `sg`.
  The stuck-on edge is not the distinguished edge of the new vertex: that is the half of `e`
  that leaves a positive vertex, respectively arrives at a negative one.

The disjoint union is defined for any two Gauss diagrams with one end each, in the plane or
not, as their juxtaposition. An insertion or a stick-on returns `T` when `T` or `S` is not a
diagram of a signed knotted trivalent graph.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: defaults: union juxtaposes any two one-ended Gauss diagrams, else T; insertion, stick-on give T outside KTG diagrams. An end names an edge; S goes at its start along its direction; new vertex last; stick-on ± gives a vertex drawn Y or λ along the edge, S on the right. -/
def binary : Op₂ → Diagram Bool → Diagram Bool → Diagram Bool
  | Sum.inr (Sum.inl _), T, S => union T S
  | j, T, S => if IsDiagram T ∧ IsDiagram S then glue j T S else T

/-- The inputs `T` and `S` fit an operation with two inputs: for an insertion, `T` has the
edge or the closed component named and `S` can be inserted; for a disjoint union, both have
exactly one tangle end; for a stick-on, `T` has the edge or the closed component named and
`S` has exactly one tangle end. -/
def Fits {σ : Type} : Op₂ → Diagram σ → Diagram σ → Prop
  | Sum.inl (Sum.inl ε), T, S => (T.strandAt ε).isSome ∧ Insertable S
  | Sum.inl (Sum.inr k), T, S => k < T.loops.length ∧ Insertable S
  | Sum.inr (Sum.inl _), T, S => T.ends = 1 ∧ S.ends = 1
  | Sum.inr (Sum.inr (Sum.inl ε, _)), T, S => (T.strandAt ε).isSome ∧ S.ends = 1
  | Sum.inr (Sum.inr (Sum.inr k, _)), T, S => k < T.loops.length ∧ S.ends = 1

/-- The unzip of the edge that starts at the leg `0` of the vertex `v` in a graph without
crossings: both copies of the edge keep its word. -/
def graphUnzipFrom {σ : Type} (v : ℕ) (d : Diagram σ) : Diagram σ :=
  match d.strandFrom (End.leg v 0) with
  | some (_, w, End.leg v' l) =>
    if l = 0 ∧ Unzippable v v' d then unzipWith v v' w w d else d
  | _ => d

/-- The unzip of the edge at the end `ε` in a graph without crossings, in the cases of
`WFoamB.SKTG.unzip`. -/
def graphUnzip {σ : Type} (ε : End) (d : Diagram σ) : Diagram σ :=
  match ε with
  | End.leg v l =>
    if l = 0 then
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => graphUnzipFrom v d
      | none, some (End.leg v' l', _, _) => if l' = 0 then graphUnzipFrom v' d else d
      | _, _ => d
    else d
  | _ => d

/-- The orientation switch and the unzip of graphs without crossings. The operations with two
inputs act on graphs by `WFoamB.SKTG.glue`. -/
def graphUnary : Op₁ → Diagram Unit → Diagram Unit
  | Sum.inl (Sum.inl ε) => switchWith id ε
  | Sum.inl (Sum.inr k) => switchLoop id k
  | Sum.inr ε => graphUnzip ε

/-- The orientation switch and the unzip on Gauss diagrams, whether or not they can be drawn in
the plane; on plane diagrams these are `WFoamB.SKTG.unary`. -/
def gaussUnary : Op₁ → Diagram Bool → Diagram Bool
  | Sum.inl (Sum.inl ε) => switch ε
  | Sum.inl (Sum.inr k) => switchLoop not k
  | Sum.inr ε => unzip ε

end SKTG

end WFoamB
