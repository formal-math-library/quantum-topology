import Canon.WFoam.Foam

/-!
# Operations on the skeleta of w-tangled foams

A skeleton of a w-tangled foam is a graph with directed edges, made of trivalent vertices
(each with a stem, an inner and an outer edge), caps and wens, whose free ends are its tangle
ends. Here it is a valid diagram without chords in the sense of `WFoamB.Diagram`. This file
defines the operations that Bar-Natan and Dancso use on such skeleta in *Finite type invariants
of w-knotted objects II*, Sections 4.1 and 4.2.3: the two operations that generate the action of
the wiring diagrams (disjoint union, and joining two free ends), the orientation switch of an
edge, the unzip of an edge between two vertices, the unzip of a capped edge, and the deletion
of a long strand.

## Main definitions

* `WFoamB.SkeletonOp`: the symbols of these operations.
* `WFoamB.skeletonOperation`: the partial operation on skeleta that a symbol stands for.
-/

namespace WFoamB

open Diagram

/-- The two vertices joined, stem to stem, by the edge at the end `e` of a diagram, when this
edge carries no wen: the pair `(v, w)` for which the edge runs from the stem of the vertex `v`
to the stem of the vertex `w`. There is no value when the edge at `e` is not of this sort. -/
def stemEdge {σ : Type} (d : Diagram σ) (e : End) : Option (ℕ × ℕ) :=
  match d.strandAt e with
  | some (End.leg v l, x, End.leg w l') =>
    if l = 0 ∧ l' = 0 ∧ Mark.wen ∉ x then some (v, w) else none
  | _ => none

/-- The vertex and the cap joined by the edge at the end `e` of a diagram, when this edge
runs between the stem of a vertex and a cap: the triple `(v, c, b)` of the number of the
vertex, the number of the cap, and the direction of the edge, `b = true` when it runs from the
vertex to the cap. There is no value when the edge at `e` is not of this sort. -/
def cappedStem {σ : Type} (d : Diagram σ) (e : End) : Option (ℕ × ℕ × Bool) :=
  match d.strandAt e with
  | some (End.leg v l, _, End.cap c) => if l = 0 then some (v, c, true) else none
  | some (End.cap c, _, End.leg v l) => if l = 0 then some (v, c, false) else none
  | _ => none

/-- Whether the inner and the outer edge of the vertex `v` both point towards `v`. -/
def pointsIn {σ : Type} (d : Diagram σ) (v : ℕ) : Bool :=
  (d.strandInto (End.leg v 1)).isSome && (d.strandInto (End.leg v 2)).isSome

/-- Whether the inner and the outer edge of the vertex `v` both point away from `v`. -/
def pointsOut {σ : Type} (d : Diagram σ) (v : ℕ) : Bool :=
  (d.strandFrom (End.leg v 1)).isSome && (d.strandFrom (End.leg v 2)).isSome

/-- The unzip of the capped edge that runs from the stem of the vertex `v` to the cap `c` of a
skeleton: it is defined when this edge carries no wen and the inner and the outer edge of `v`
point towards `v`. The edge and the vertex are removed, the inner edge of `v` ends in the cap
`c`, and the outer edge of `v` ends in a new cap, numbered last. -/
def unzipToCap (v c : ℕ) (s : Diagram Empty) : Option (Diagram Empty) :=
  if s.Valid ∧ s.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.cap c) ∧
      pointsIn s v = true then
    some (discUnzipWith v c [] [] s)
  else none

/-- The symbols of the operations on skeleta. The first two generate the action of the
wiring diagrams; in the other four an edge is named by one of its two ends. -/
def SkeletonOp : Type := (Unit ⊕ (ℕ × ℕ)) ⊕ (End ⊕ End) ⊕ (End ⊕ End)

/-- The symbol of the disjoint union of two skeleta. -/
@[match_pattern] def SkeletonOp.union : SkeletonOp := Sum.inl (Sum.inl ())

/-- The symbol of joining the free end `i`, at which an edge leaves the skeleton, to the free
end `j`, at which an edge enters it. -/
@[match_pattern] def SkeletonOp.join (i j : ℕ) : SkeletonOp := Sum.inl (Sum.inr (i, j))

/-- The symbol of the orientation switch of the edge at the end `e`. -/
@[match_pattern] def SkeletonOp.switch (e : End) : SkeletonOp := Sum.inr (Sum.inl (Sum.inl e))

/-- The symbol of the unzip of the edge at `e`, an edge between the stems of two vertices. -/
@[match_pattern] def SkeletonOp.unzip (e : End) : SkeletonOp := Sum.inr (Sum.inl (Sum.inr e))

/-- The symbol of the unzip of the edge at `e`, an edge between the stem of a vertex and a
cap. -/
@[match_pattern] def SkeletonOp.discUnzip (e : End) : SkeletonOp :=
  Sum.inr (Sum.inr (Sum.inl e))

/-- The symbol of the deletion of the long strand at the end `e`. -/
@[match_pattern] def SkeletonOp.delete (e : End) : SkeletonOp := Sum.inr (Sum.inr (Sum.inr e))

/-- The **operations on skeleta** of w-tangled foams. A skeleton is a valid diagram without
chords: directed edges between tangle ends, legs of vertices (stem, inner edge, outer edge)
and caps, each edge with the wens that it carries. The value `skeletonOperation o l` is the
result of the operation `o` on the list `l` of skeleta, and there is no value when the
operation is not defined on `l`.

* `union` takes two skeleta to their disjoint union, the second numbered after the first.
* `join i j` takes a skeleton in which an edge leaves at the free end `i` and an edge enters
  at the free end `j`: the two edges become one edge, directed as both were, and the two ends
  are no longer free ends. These two operations generate the action of the wiring diagrams.
* `switch e` reverses the edge at the end `e`; nothing else changes.
* `unzip e` applies to an edge without wen that runs from the stem of a vertex `v` to the
  stem of a vertex `w`, when the inner and outer edges of `v` point towards `v`, those of `w`
  point away from `w`, and the two vertices are of different types. The edge and the two
  vertices are removed; the inner edge of `v` is continued by a copy of the edge into the
  inner edge of `w`, and the outer edge of `v` by a second copy into the outer edge of `w`.
* `discUnzip e` applies to an edge without wen between the stem of a vertex `v` and a cap,
  when the inner and outer edges of `v` point towards `v` if the edge runs to the cap, and
  away from `v` if it runs from the cap; in the second case the three edges at `v` are
  reversed, the unzip is done, and the two new edges are reversed back. The edge, the vertex
  and the cap are removed, and the inner and the outer edge of `v`, directed as before, each
  end in a cap of their own.
* `delete e` applies to an edge that runs from a tangle end to a tangle end, and removes it.

See more: bar-natan-dancso-w-knotted-ii p.36
See more: bar-natan-dancso-w-knotted-ii p.37
See more: bar-natan-dancso-w-knotted-ii p.33
See more: bar-natan-dancso-w-knotted-ii p.36
See more: bar-natan-dancso-w-knotted-ii p.37
Convention: operations act on skeleton diagrams, not on classes under the wen relations; ends, vertices and caps are numbered, and an edge is named by either of its ends, so a closed component, which has no end, is not switched; two stems are aligned when the vertices have different types, as for the two generating vertices joined as drawn; after the unzip of a capped edge the inner edge keeps the cap and the outer edge gets a new cap, numbered last. -/
def skeletonOperation : SkeletonOp → List (Diagram Empty) → Option (Diagram Empty)
  | SkeletonOp.union, [s, t] => if s.Valid ∧ t.Valid then some (juxt s t) else none
  | SkeletonOp.join i j, [s] =>
    if s.Valid ∧ (s.strandInto (End.tangle i)).isSome ∧ (s.strandFrom (End.tangle j)).isSome then
      some (contract i j s)
    else none
  | SkeletonOp.switch e, [s] =>
    if s.Valid ∧ (s.strandAt e).isSome then some (switch id e s) else none
  | SkeletonOp.unzip e, [s] =>
    match stemEdge s e with
    | some (v, w) =>
      if s.Valid ∧ pointsIn s v ∧ pointsOut s w ∧
          s.vertices.getD v true ≠ s.vertices.getD w true then
        some (edgeUnzipWith v w [] [] s)
      else none
    | none => none
  | SkeletonOp.discUnzip e, [s] =>
    match cappedStem s e with
    | some (v, c, true) => unzipToCap v c s
    | some (v, c, false) =>
      (unzipToCap v c
        (switch id (End.leg v 2) (switch id (End.leg v 1) (switch id (End.leg v 0) s)))).map
        fun t => switch id (End.cap s.caps) (switch id (End.cap c) t)
    | none => none
  | SkeletonOp.delete e, [s] =>
    match s.strandAt e with
    | some (End.tangle _, _, End.tangle _) => if s.Valid then some (Diagram.delete e s) else none
    | _ => none
  | _, _ => none

end WFoamB
