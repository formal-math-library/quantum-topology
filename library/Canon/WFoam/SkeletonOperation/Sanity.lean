import Canon.WFoam.SkeletonOperation
import Canon.Lemmas.WFoam.Valid
import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.WFoam.WenParityOps

/-!
# Tests for the operations on skeleta

Each operation on concrete skeleta, with its value, and on skeleta on which it is not defined;
the operations keep skeleta valid and count vertices, caps and free ends as expected; they
agree with the operations on foam diagrams without crossings.
-/

namespace WFoamB.SkeletonOperationSanity

open Diagram

/-! ### The skeleta of the tests -/

/-- The bare strand, from the free end `0` to the free end `1`. -/
def strand : Diagram Empty :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- The strand with `n` wens on it. -/
def wens (n : ℕ) : Diagram Empty :=
  Diagram.mk 2 [] 0 [(End.tangle 0, List.replicate n Mark.wen, End.tangle 1)] [] []

/-- A vertex of type `t` at which the outer and the inner edge come in from the free ends `0`
and `1`, joined by its stem, which carries the word `x`, to a vertex of type `t'` from which
the inner and the outer edge leave to the free ends `2` and `3`. -/
def stemSkeleton (t t' : Bool) (x : List Mark) : Diagram Empty :=
  Diagram.mk 4 [t, t'] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
    (End.leg 1 2, [], End.tangle 3)] [] []

/-- Two strands: one from the free end `0` to the free end `3`, one from `1` to `2`. -/
def twoStrands : Diagram Empty :=
  Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 3), (End.tangle 1, [], End.tangle 2)] [] []

/-- A vertex at which the outer and the inner edge come in from the free ends `0` and `1`,
and whose stem, which carries the word `x`, runs to a cap. -/
def cappedVertex (x : List Mark) : Diagram Empty :=
  Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.cap 0)] [] []

/-- The skeleton `cappedVertex []` with its three edges reversed: the stem runs from the cap
to the vertex, and the inner and the outer edge leave to the free ends. -/
def cappedVertexRev : Diagram Empty :=
  Diagram.mk 2 [true] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
    (End.cap 0, [], End.leg 0 0)] [] []

/-- The skeleton with the edge at the free end `k` reversed. -/
def flip (k : ℕ) (s : Diagram Empty) : Diagram Empty :=
  switch id (End.tangle k) s

/-- All these are skeleta, and so are the generators: the two vertices with any directions of
their edges, the cap and the wen. A diagram with an end that no edge reaches is not one. -/
theorem valid_examples : strand.Valid ∧ (wens 3).Valid ∧ (stemSkeleton true false []).Valid ∧
    twoStrands.Valid ∧ (cappedVertex []).Valid ∧ cappedVertexRev.Valid ∧
    (∀ t a b c : Bool, (vertexOf t a b c : Diagram Empty).Valid) ∧ (cap : Diagram Empty).Valid ∧
    (wen : Diagram Empty).Valid ∧ ¬ (Diagram.mk 3 [] 0 [(End.tangle 0, [], End.tangle 1)] [] [] :
      Diagram Empty).Valid := by
  decide

/-! ### Disjoint union and joining free ends -/

/-- The disjoint union of the two generating vertices: the ends and the vertex of the second
one are numbered after those of the first. The order matters for the numbering. -/
theorem union_values :
    skeletonOperation SkeletonOp.union [vertex true, vertex false] =
      some (Diagram.mk 6 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2),
        (End.tangle 3, [], End.leg 1 0), (End.leg 1 1, [], End.tangle 4),
        (End.leg 1 2, [], End.tangle 5)] [] []) ∧
    skeletonOperation SkeletonOp.union [cap, wen] =
      some (Diagram.mk 3 [] 1 [(End.tangle 0, [], End.cap 0),
        (End.tangle 1, [Mark.wen], End.tangle 2)] [] []) ∧
    skeletonOperation SkeletonOp.union [wen, cap] =
      some (Diagram.mk 3 [] 1 [(End.tangle 0, [Mark.wen], End.tangle 1),
        (End.tangle 2, [], End.cap 0)] [] []) := by
  decide

/-- The disjoint union takes exactly two skeleta, and both must be skeleta: a diagram with a
free end that no edge reaches is not one. -/
theorem union_undefined :
    skeletonOperation SkeletonOp.union [strand] = none ∧
    skeletonOperation SkeletonOp.union [strand, strand, strand] = none ∧
    skeletonOperation SkeletonOp.union
      [strand, Diagram.mk 1 [] 0 [] [] []] = none := by
  decide

/-- Joining the free end `2` of the disjoint union of the two generating vertices, where the
stem of the first leaves, to the free end `3`, where the stem of the second enters, gives the
two vertices joined by their stems. -/
theorem join_values :
    (skeletonOperation SkeletonOp.union [vertex true, vertex false]).bind
        (fun s => skeletonOperation (SkeletonOp.join 2 3) [s]) =
      some (Diagram.mk 4 [true, false] 0 [(End.leg 0 0, [], End.leg 1 0),
        (End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []) ∧
    Same (stemSkeleton true false [])
      (Diagram.mk 4 [true, false] 0 [(End.leg 0 0, [], End.leg 1 0),
        (End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []) := by
  decide

/-- The join is not defined with the two ends in the other order, for two ends at which edges
enter, for two ends at which edges leave, for one end taken twice, or for an end that is not
there. -/
theorem join_undefined :
    (skeletonOperation SkeletonOp.union [vertex true, vertex false]).bind
        (fun s => skeletonOperation (SkeletonOp.join 3 2) [s]) = none ∧
    (skeletonOperation SkeletonOp.union [vertex true, vertex false]).bind
        (fun s => skeletonOperation (SkeletonOp.join 0 1) [s]) = none ∧
    (skeletonOperation SkeletonOp.union [vertex true, vertex false]).bind
        (fun s => skeletonOperation (SkeletonOp.join 2 4) [s]) = none ∧
    skeletonOperation (SkeletonOp.join 1 1) [strand] = none ∧
    skeletonOperation (SkeletonOp.join 1 2) [strand] = none := by
  decide

/-- Joining the two ends of a strand closes it to a circle; joining the end of a strand with
a wen to the beginning of another strand with a wen gives one edge with the two wens. -/
theorem join_strands :
    skeletonOperation (SkeletonOp.join 1 0) [strand] = some (Diagram.mk 0 [] 0 [] [[]] []) ∧
    skeletonOperation (SkeletonOp.join 0 1) [strand] = none ∧
    (skeletonOperation SkeletonOp.union [wens 1, wens 1]).bind
        (fun s => skeletonOperation (SkeletonOp.join 1 2) [s]) = some (wens 2) := by
  decide

/-! ### The orientation switch -/

/-- The switch reverses one edge: the strand, a strand with wens (which keeps them), the stem
of the generating vertex, named by either of its ends. Nothing else changes. There is no
switch at an end that is not an end of the skeleton. -/
theorem switch_values :
    skeletonOperation (SkeletonOp.switch (End.tangle 0)) [strand] =
      some (Diagram.mk 2 [] 0 [(End.tangle 1, [], End.tangle 0)] [] []) ∧
    skeletonOperation (SkeletonOp.switch (End.tangle 1)) [wens 2] =
      some (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.wen, Mark.wen], End.tangle 0)] [] []) ∧
    skeletonOperation (SkeletonOp.switch (End.leg 0 0)) [vertex true] =
      some (vertexOf true false false false) ∧
    skeletonOperation (SkeletonOp.switch (End.tangle 2)) [vertex true] =
      some (vertexOf true false false false) ∧
    skeletonOperation (SkeletonOp.switch (End.tangle 0)) [vertex true] =
      some (vertexOf true true false true) ∧
    skeletonOperation (SkeletonOp.switch (End.cap 0)) [strand] = none ∧
    skeletonOperation (SkeletonOp.switch (End.tangle 2)) [strand] = none ∧
    skeletonOperation (SkeletonOp.switch (End.tangle 0)) [strand, strand] = none := by
  decide

/-- Every direction variant of a vertex is obtained from the generating vertex of its type by
switches of its edges, and two switches of one edge give the skeleton back. -/
theorem switch_generates (t a b c : Bool) :
    (∃ l : List End, l.foldl (fun s e => s.bind fun x => skeletonOperation (SkeletonOp.switch e) [x])
      (some (vertex t)) = some (vertexOf t a b c)) ∧
    (skeletonOperation (SkeletonOp.switch (End.leg 0 1)) [vertexOf t a b c]).bind
      (fun x => skeletonOperation (SkeletonOp.switch (End.leg 0 1)) [x]) =
        some (vertexOf t a b c) := by
  refine ⟨⟨(if a = t then [] else [End.leg 0 0]) ++ (if b = !t then [] else [End.leg 0 1]) ++
    (if c = !t then [] else [End.leg 0 2]), ?_⟩, ?_⟩
  · revert t a b c
    decide
  · revert t a b c
    decide

/-! ### The unzip of an edge between two vertices -/

/-- Unzipping the stem that joins the two generating vertices gives two strands: the outer
edges are joined into one, the inner edges into the other. The edge may be named by either
of its two ends. -/
theorem unzip_values :
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton true false []] =
      some twoStrands ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 1 0)) [stemSkeleton true false []] =
      some twoStrands ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton false true []] =
      some twoStrands := by
  decide

/-- The unzip is not defined for two vertices of one type, whose inner edges lie on different
sides of the stem, nor for a stem that carries a wen, whatever the types. -/
theorem unzip_undefined :
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton true true []] = none ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton false false []] = none ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton true false [Mark.wen]] =
      none ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton true true [Mark.wen]] =
      none := by
  decide

/-- The unzip is not defined either when one of the four other edges points the wrong way, at
an end that is not a stem, on a capped stem, or on two skeleta. -/
theorem unzip_undefined_edges :
    (∀ k ∈ [0, 1, 2, 3], skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [flip k (stemSkeleton true false [])] = none) ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 1)) [stemSkeleton true false []] = none ∧
    skeletonOperation (SkeletonOp.unzip (End.tangle 0)) [stemSkeleton true false []] = none ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [cappedVertex []] = none ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [stemSkeleton true false [], strand] = none := by
  decide

/-- The vertex at which the edge starts is the one whose inner and outer edges must come in:
with all five edges reversed the stem runs from the second vertex to the first, the unzip is
defined again, and its result is the two strands reversed. -/
theorem unzip_reversed :
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [switch id (End.leg 0 0) (flip 0 (flip 1 (flip 2 (flip 3 (stemSkeleton true false [])))))] =
        some (Diagram.mk 4 [] 0 [(End.tangle 3, [], End.tangle 0),
          (End.tangle 2, [], End.tangle 1)] [] []) ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [switch id (End.leg 0 0) (stemSkeleton true false [])] = none := by
  decide

/-- When the inner edge of the second vertex runs back into the inner edge of the first, the
unzip closes the inner copy of the stem to a circle. -/
theorem unzip_circle :
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.leg 1 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
        (End.leg 1 2, [], End.tangle 1)] [] []] =
      some (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) := by
  decide

/-! ### The unzip of a capped edge -/

/-- Unzipping the capped stem of a vertex removes the vertex: the inner edge ends in the old
cap, the outer edge in a new cap. The edge may be named by its end at the vertex or by its
cap. With the three edges reversed the result is the same with its two edges reversed: the
two edges keep their directions. -/
theorem discUnzip_values :
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertex []] =
      some (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [], End.cap 0)] [] []) ∧
    skeletonOperation (SkeletonOp.discUnzip (End.cap 0)) [cappedVertex []] =
      some (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [], End.cap 0)] [] []) ∧
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertexRev] =
      some (Diagram.mk 2 [] 2 [(End.cap 1, [], End.tangle 0),
        (End.cap 0, [], End.tangle 1)] [] []) ∧
    skeletonOperation (SkeletonOp.discUnzip (End.cap 0)) [cappedVertexRev] =
      some (Diagram.mk 2 [] 2 [(End.cap 1, [], End.tangle 0),
        (End.cap 0, [], End.tangle 1)] [] []) := by
  decide

/-- The unzip of a capped edge is not defined: when one of the two other edges points the
wrong way, in either direction of the capped edge; for a capped edge with a wen; for an edge
between two vertices; at an end of another edge; when only the capped edge is reversed. -/
theorem discUnzip_undefined :
    (∀ k ∈ [0, 1], skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0))
      [flip k (cappedVertex [])] = none) ∧
    (∀ k ∈ [0, 1], skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0))
      [flip k cappedVertexRev] = none) ∧
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertex [Mark.wen]] = none ∧
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [stemSkeleton true false []] = none ∧
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 1)) [cappedVertex []] = none ∧
    skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0))
      [switch id (End.cap 0) (cappedVertex [])] = none := by
  decide

/-! ### The deletion of a long strand -/

/-- Deleting a long strand of a skeleton removes it, with its wens, and the free ends that
are left are numbered in order; the strand may be named by either of its ends. An edge that
ends at a vertex or at a cap is not deleted. -/
theorem delete_values :
    (skeletonOperation SkeletonOp.union [strand, wens 1]).bind
      (fun s => skeletonOperation (SkeletonOp.delete (End.tangle 0)) [s]) = some (wens 1) ∧
    (skeletonOperation SkeletonOp.union [strand, wens 1]).bind
      (fun s => skeletonOperation (SkeletonOp.delete (End.tangle 3)) [s]) = some strand ∧
    (skeletonOperation SkeletonOp.union [strand, wens 1]).bind
      (fun s => skeletonOperation (SkeletonOp.delete (End.tangle 2)) [s]) = some strand ∧
    skeletonOperation (SkeletonOp.delete (End.tangle 0)) [strand] = some empty ∧
    skeletonOperation (SkeletonOp.delete (End.tangle 0)) [vertex true] = none ∧
    skeletonOperation (SkeletonOp.delete (End.leg 0 0)) [stemSkeleton true false []] = none ∧
    skeletonOperation (SkeletonOp.delete (End.tangle 0)) [cap] = none ∧
    skeletonOperation (SkeletonOp.delete (End.tangle 4)) [strand] = none := by
  decide

/-! ### Every operation gives a skeleton -/

/-- In a valid skeleton every mark is a wen. -/
theorem marks_wen {s : Diagram Empty} (hs : s.Valid) {x : Mark} (hx : x ∈ s.marks) :
    x = Mark.wen := by
  by_contra hne
  have h2 : s.chords = [] := by
    cases hc : s.chords with
    | nil => rfl
    | cons a _ => exact a.elim
  have hmem : x ∈ s.marks.filter (fun x => x ≠ Mark.wen) := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hx, hne⟩
  have h1 := hs.2.mem_iff.1 hmem
  rw [h2] at h1
  simp at h1

/-- The word of an edge of a valid skeleton has no passage of a chord. -/
theorem filter_word {s : Diagram Empty} (hs : s.Valid) {ε : End} {st : Strand}
    (h : s.strandFrom ε = some st) :
    ((([] : List Mark) ++ []).filter fun x => x ≠ Mark.wen).Perm
      (st.2.1.filter fun x => x ≠ Mark.wen) := by
  have hm : st ∈ s.strands := List.mem_of_find?_eq_some h
  have : (st.2.1.filter fun x => x ≠ Mark.wen) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_not]
    exact marks_wen hs (mem_marks_of_mem_strand hm hx)
  rw [this]
  exact List.Perm.refl _

/-- The edge that `stemEdge` finds is an edge of the diagram from the stem of the first vertex
to the stem of the second, without wen, and the given end is one of its ends. -/
theorem stemEdge_spec {σ : Type} {d : Diagram σ} {e : End} {v w : ℕ}
    (h : stemEdge d e = some (v, w)) :
    ∃ x, (End.leg v 0, x, End.leg w 0) ∈ d.strands ∧ Mark.wen ∉ x ∧
      (e = End.leg v 0 ∨ e = End.leg w 0) := by
  unfold stemEdge at h
  split at h
  · rename_i v' l x w' l' heq
    split_ifs at h with hc
    obtain ⟨rfl, rfl, hx⟩ := hc
    cases h
    have hm := List.mem_of_find?_eq_some heq
    have hp := List.find?_some heq
    simp only [decide_eq_true_eq] at hp
    exact ⟨x, hm, hx, hp.imp Eq.symm Eq.symm⟩
  · cases h

/-- An end of a diagram with its skeleton is not both the start and the stop of edges. -/
theorem start_ne_stop {σ : Type} {d : Diagram σ} (hd : d.HasSkeleton) {a b : Strand}
    (ha : a ∈ d.strands) (hb : b ∈ d.strands) : a.1 ≠ b.2.2 := by
  intro hab
  have h1 : a.1 ∈ d.starts := List.mem_map.2 ⟨a, ha, rfl⟩
  have h2 : a.1 ∈ d.stops := List.mem_map.2 ⟨b, hb, hab.symm⟩
  have h3 := count_strandEnds a.1 d
  have h4 := List.count_pos_iff.2 h1
  have h5 := List.count_pos_iff.2 h2
  have h6 := List.nodup_iff_count_le_one.1 hd.nodup_strandEnds a.1
  omega

theorem valid_of_unzipToCap {v c : ℕ} {s t : Diagram Empty} (h : unzipToCap v c s = some t) :
    t.Valid := by
  unfold unzipToCap at h
  split_ifs at h with hv
  cases h
  obtain ⟨hs, hx, hp⟩ := hv
  simp only [pointsIn, Bool.and_eq_true] at hp
  exact ⟨hasSkeleton_discUnzipWith hs.1 hp.1 hp.2 hx [] [],
    (hasChords_discUnzipWith hx c (filter_word hs hx)).2 hs.2⟩

/-- Every operation on skeleta gives a skeleton: a value of `skeletonOperation` is a valid
diagram (it has no chords by its type). -/
theorem valid_of_skeletonOperation {o : SkeletonOp} {l : List (Diagram Empty)}
    {s : Diagram Empty} (h : skeletonOperation o l = some s) : s.Valid := by
  unfold skeletonOperation at h
  split at h
  · split_ifs at h with hv
    cases h
    exact (valid_juxt_iff_right hv.1 _).2 hv.2
  · split_ifs at h with hv
    cases h
    exact hv.1.contract _ _
  · split_ifs at h with hv
    cases h
    exact (valid_switch _ _ _).2 hv.1
  · split at h
    · rename_i v w hst
      split_ifs at h with hv
      cases h
      obtain ⟨hs, hin, hout, -⟩ := hv
      obtain ⟨x, hm, -, -⟩ := stemEdge_spec hst
      have hx := strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts hs.1) hm
      simp only [pointsIn, Bool.and_eq_true] at hin
      simp only [pointsOut, Bool.and_eq_true] at hout
      have hvw : v ≠ w := fun hvw => start_ne_stop hs.1 hm hm (by rw [hvw])
      exact ⟨hasSkeleton_edgeUnzipWith hs.1 hvw hin.1 hin.2 hout.1 hout.2 hx [] [],
        (hasChords_edgeUnzipWith hx _ (filter_word hs hx)).2 hs.2⟩
    · cases h
  · split at h
    · exact valid_of_unzipToCap h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact (valid_switch _ _ _).2 ((valid_switch _ _ _).2 (valid_of_unzipToCap ht))
    · cases h
  · split at h
    · split_ifs at h with hv
      cases h
      exact hv.delete _
    · cases h
  · cases h

/-! ### Wiring diagrams, foam diagrams without crossings, and the numbering -/

/-- The wiring diagram that joins a merging vertex to a splitting vertex along their stems. -/
def joinStems : WiringDiagram [[false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 9, 8, 0, 1, 7, 6, 3, 2] 0 (by decide)

/-- Joining the free ends `p.1` and `p.2` of a skeleton, whichever of the two is the end where
an edge leaves. -/
def joinEither (s : Option (Diagram Empty)) (p : ℕ × ℕ) : Option (Diagram Empty) :=
  s.bind fun x => (skeletonOperation (SkeletonOp.join p.1 p.2) [x]).orElse
    fun _ => skeletonOperation (SkeletonOp.join p.2 p.1) [x]

/-- The action of a wiring diagram on skeleta is a composite of disjoint unions and joins: the
wiring diagram, as a skeleton of bare strands, is put beside its inputs, and each of its
wires is joined to the end that it is attached to. The two generating vertices wired along
their stems are then unzipped to two strands. -/
theorem wiring_generated :
    [(9, 15), (8, 13), (7, 11), (6, 9), (5, 7), (4, 5)].foldl joinEither
      ((skeletonOperation SkeletonOp.union [vertex true, vertex false]).bind
        fun x => skeletonOperation SkeletonOp.union [ofWiring joinStems, x]) =
      some (act joinStems [vertex true, vertex false]) ∧
    skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
      [act joinStems [vertex true, vertex false]] =
      some (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []) := by
  decide

/-- The foam diagram without crossings on a skeleton. -/
def bare (s : Diagram Empty) : Diagram Bool :=
  s.skeleton

/-- On foam diagrams without crossings the operations of w-tangled foams of the same names
(`WFoamB.unzip`, `WFoamB.discUnzip`, `WFoamB.switchEdge`, the deletion of a long strand) give
the values of the operations on skeleta. -/
theorem agrees_with_foam_operations :
    (skeletonOperation (SkeletonOp.unzip (End.leg 0 0)) [stemSkeleton true false []]).map bare =
      some (unzip (End.leg 0 0) (bare (stemSkeleton true false []))) ∧
    (skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertex []]).map bare =
      some (discUnzip (End.leg 0 0) (bare (cappedVertex []))) ∧
    (skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertexRev]).map bare =
      some (discUnzip (End.leg 0 0) (bare cappedVertexRev)) ∧
    (skeletonOperation (SkeletonOp.switch (End.leg 0 0))
      [stemSkeleton true false [Mark.wen]]).map bare =
      some (switchEdge (End.leg 0 0) (bare (stemSkeleton true false [Mark.wen]))) ∧
    (skeletonOperation (SkeletonOp.delete (End.tangle 1)) [wens 3]).map bare =
      some (Diagram.delete (End.tangle 1) (bare (wens 3))) := by
  decide

/-- The numbers of the vertices and of the caps are names: on the skeleton with its two
vertices numbered the other way round, the unzip at the renamed end has the same value; the
other choice for the number of the new cap in the unzip of a capped edge gives the value with
its two caps renumbered; and the switch at a renamed end is the renumbered switch. -/
theorem renumber_values :
    skeletonOperation (SkeletonOp.unzip (End.leg 1 0))
      [(stemSkeleton true false []).renumber (Equiv.swap 0 1) id] = some twoStrands ∧
    (skeletonOperation (SkeletonOp.discUnzip (End.leg 0 0)) [cappedVertex []]).map
      (Diagram.renumber id (Equiv.swap 0 1)) =
      some (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 0),
        (End.tangle 1, [], End.cap 1)] [] []) ∧
    skeletonOperation (SkeletonOp.switch (End.leg 1 1))
      [(stemSkeleton true false []).renumber (Equiv.swap 0 1) id] =
    (skeletonOperation (SkeletonOp.switch (End.leg 0 1)) [stemSkeleton true false []]).map
      (Diagram.renumber (Equiv.swap 0 1) id) := by
  decide

end WFoamB.SkeletonOperationSanity
