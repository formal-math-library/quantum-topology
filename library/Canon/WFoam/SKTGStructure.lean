import Canon.Lemmas.WFoam.ChordRel.Graph
import Canon.Lemmas.WFoam.SKTG.Chords
import Canon.Lemmas.WFoam.SKTG.Isotopy.Operations
import Canon.WFoam.AlgStructure

/-!
# The algebraic structure of signed knotted trivalent graphs

The algebraic structure `sKTG` of signed long knotted trivalent graphs of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*, Section 4.7: one kind of objects for
each skeleton, with the orientation switches, the edge unzips, the insertions of tangles with
two ends, the disjoint unions of tangles with one end and the two stick-ons.

A knotted graph is an isotopy class of plane diagrams. Every operation sends plane diagrams to
plane diagrams and isotopic diagrams to isotopic diagrams, so it acts on the knotted graphs.

A skeleton is a trivalent graph with one or two ends without an embedding, recorded as a valid
diagram without crossings up to the order in which its edges are listed. An operation on
skeleta is the operation on these diagrams; that the skeleton of the result of an operation on
knotted graphs is the result of the operation on their skeleta is proved
(`WFoamB.SKTG.Class.skeleton_unary`, `WFoamB.SKTG.Class.skeleton_binary`).

## Main definitions

* `WFoamB.sKTGSig`, `WFoamB.sKTG`: the signature and the algebraic structure.
* `WFoamB.sKTG.noose`, `WFoamB.sKTG.rightAssociator`: two of the generators.
-/

namespace WFoamB

open WFoamB.Diagram

namespace SKTG

/-- An operation with two inputs, as an operation on valid diagrams: a diagram that is not
valid counts as the empty diagram, and when the result is not valid the first input is
returned. -/
def properBin {σ : Type} (f : Diagram σ → Diagram σ → Diagram σ) (a b : Diagram σ) :
    Diagram σ :=
  if (f a.proper b.proper).Valid then f a.proper b.proper else a.proper

/-! ### Skeleta -/

/-- Two graphs without crossings are one skeleton when they differ only in the order in which
their edges are listed and in the points at which their closed components start. -/
def SameSkeleton (g g' : Diagram Unit) : Prop :=
  IsGraph g ∧ Relisted g g'

/-- The **skeleta**: graphs without crossings, whose edges are directed and whose vertices
carry a sign, a distinguished edge and a cyclic order of their edges, with no embedding. -/
def Skeleton : Type :=
  Quot SameSkeleton

/-- The skeleton of a valid diagram: the crossings are forgotten. -/
def skeletonOf (d : Diagram Bool) : Skeleton :=
  Quot.mk _ (d.proper.skeleton)

/-- A diagram that stands for a diagram is valid. -/
theorem valid_proper' {σ : Type} (d : Diagram σ) : d.proper.Valid := by
  unfold Diagram.proper
  split_ifs with h
  · exact h
  · exact ⟨List.Perm.refl _, List.Perm.refl _⟩

/-- A valid diagram stands for itself. -/
theorem proper_eq {σ : Type} {d : Diagram σ} (h : d.Valid) : d.proper = d :=
  if_pos h

theorem SameSkeleton.isGraph_right {g g' : Diagram Unit} (h : SameSkeleton g g') : IsGraph g' :=
  ⟨valid_of_relisted h.2 h.1.1, h.2.2.2.2.1.trans h.1.2⟩

/-- An operation with one input on graphs gives a graph without chords. -/
theorem chords_graphUnary (i : Op₁) {g : Diagram Unit} (hg : g.chords = []) :
    (graphUnary i g).chords = [] := by
  have hfrom : ∀ v, (graphUnzipFrom v g).chords = [] := fun v => by
    unfold graphUnzipFrom
    split
    · split_ifs
      · rw [chords_unzipWith]
        exact hg
      · exact hg
    · exact hg
  rcases i with (ε | k) | ε
  · simp only [graphUnary, switchWith]
    cases g.strandAt ε with
    | none => exact hg
    | some s =>
      simp only [Diagram.switch]
      split
      · exact hg
      · simp [hg]
  · simp only [graphUnary, switchLoop]
    cases g.loops[k]? with
    | none => exact hg
    | some w => simp [hg]
  · simp only [graphUnary, graphUnzip]
    split
    · split_ifs
      · split
        · exact hfrom _
        · split_ifs
          · exact hfrom _
          · exact hg
        · exact hg
      · exact hg
    · exact hg

/-- A graph is its own skeleton. -/
theorem IsGraph.skeleton_eq {g : Diagram Unit} (hg : IsGraph g) :
    (g.skeleton : Diagram Unit) = g := by
  have hw : ∀ w ∈ g.words, (w.filter fun x => decide (x = Mark.wen)) = w := fun w hw =>
    List.filter_eq_self.2 fun x hx => decide_eq_true <| by
      by_contra hne
      have hm : x ∈ g.marks.filter fun x => x ≠ Mark.wen :=
        List.mem_filter.2 ⟨List.mem_flatten.2 ⟨w, hw, hx⟩, decide_eq_true hne⟩
      have hp := hg.1.2.subset hm
      rw [hg.2] at hp
      simp at hp
  conv_rhs => rw [← mk_eta g]
  simp only [Diagram.skeleton, hg.2]
  congr 1
  · refine (List.map_congr_left fun s hs => ?_).trans (List.map_id' _)
    rw [hw _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact (List.map_congr_left fun w hw' => hw _ (List.mem_append_right _ hw')).trans
      (List.map_id' _)

/-- An operation with two inputs on graphs gives a graph without chords. -/
theorem chords_glue_graph (j : Op₂) {g h : Diagram Unit} (hg : IsGraph g) (hh : IsGraph h) :
    (glue j g h).chords = [] := by
  have e := skeleton_glue j hg.1.1 h
  rw [hg.skeleton_eq, hh.skeleton_eq] at e
  rw [← e]
  rfl

/-- An operation with one input on skeleta does not depend on the order of the edges. -/
theorem sameSkeleton_graphUnary (i : Op₁) {g g' : Diagram Unit} (h : SameSkeleton g g') :
    SameSkeleton (properOp (graphUnary i) g) (properOp (graphUnary i) g') := by
  unfold properOp
  rw [proper_eq h.1.1, proper_eq h.isGraph_right.1]
  have hr := relisted_graphUnary h.1 h.2 i
  by_cases hv : (graphUnary i g).Valid
  · rw [if_pos hv, if_pos (valid_of_relisted hr hv)]
    exact ⟨⟨hv, chords_graphUnary i h.1.2⟩, hr⟩
  · rw [if_neg hv, if_neg fun e => hv (valid_of_relisted (relisted_symm' hr) e)]
    exact h

/-- An operation with two inputs on skeleta does not depend on the order of the edges. -/
theorem sameSkeleton_glue (j : Op₂) {g g' f f' : Diagram Unit} (h : SameSkeleton g g')
    (hf : IsGraph f) (hr' : Relisted f f') :
    SameSkeleton (properBin (glue j) g f) (properBin (glue j) g' f') := by
  unfold properBin
  rw [proper_eq h.1.1, proper_eq h.isGraph_right.1, proper_eq hf.1,
    proper_eq (valid_of_relisted hr' hf.1)]
  have hr := relisted_glue j h.1 hf h.2 hr'
  by_cases hv : (glue j g f).Valid
  · rw [if_pos hv, if_pos (valid_of_relisted hr hv)]
    exact ⟨⟨hv, chords_glue_graph j h.1 hf⟩, hr⟩
  · rw [if_neg hv, if_neg fun e => hv (valid_of_relisted (relisted_symm' hr) e)]
    exact h

/-- An operation with one input on a skeleton. -/
def Skeleton.unary (i : Op₁) (x : Skeleton) : Skeleton :=
  Quot.map (properOp (graphUnary i)) (fun _ _ h => sameSkeleton_graphUnary i h) x

instance (g : Diagram Unit) : Decidable (IsGraph g) := by
  unfold IsGraph
  infer_instance

/-- An operation with two inputs on skeleta, on diagrams that stand for them: a diagram that is
not a graph stands for the empty one. -/
def graphBin (j : Op₂) (g f : Diagram Unit) : Quot SameSkeleton :=
  if IsGraph g ∧ IsGraph f then Quot.mk _ (properBin (glue j) g f) else Quot.mk _ g

/-- An operation with two inputs on skeleta. -/
def Skeleton.binary (j : Op₂) (x y : Skeleton) : Skeleton :=
  Quot.lift₂ (graphBin j)
    (fun g f f' h => by
      unfold graphBin
      by_cases hg : IsGraph g
      · rw [if_pos ⟨hg, h.1⟩, if_pos ⟨hg, h.isGraph_right⟩]
        exact Quot.sound (sameSkeleton_glue j
          ⟨hg, rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩ h.1 h.2)
      · rw [if_neg fun e => hg e.1, if_neg fun e => hg e.1])
    (fun g g' f h => by
      unfold graphBin
      by_cases hf : IsGraph f
      · rw [if_pos ⟨h.1, hf⟩, if_pos ⟨h.isGraph_right, hf⟩]
        exact Quot.sound (sameSkeleton_glue j h hf ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩)
      · rw [if_neg fun e => hf e.2, if_neg fun e => hf e.2]
        exact Quot.sound h)
    x y

/-! ### Knotted graphs -/

/-- The skeleton of the result of an operation with one input on a plane diagram is the result
of the operation on its skeleton. -/
theorem skeletonOf_gaussUnary (i : Op₁) {d : Diagram Bool} (hd : IsDiagram d) :
    skeletonOf (gaussUnary i d) = Skeleton.unary i (skeletonOf d) := by
  have hv := (hd.gaussUnary i).1
  show Quot.mk _ _ = Quot.mk _ (properOp (graphUnary i) d.proper.skeleton)
  unfold properOp
  rw [proper_eq hv, proper_eq hd.1, proper_eq (isGraph_skeleton hd.1).1,
    ← skeleton_gaussUnary i hd.1.1, if_pos (isGraph_skeleton hv).1]

/-- The skeleton of the result of an operation with two inputs on plane diagrams is the result
of the operation on their skeleta. -/
theorem skeletonOf_glue (j : Op₂) {a b : Diagram Bool} (ha : IsDiagram a) (hb : IsDiagram b) :
    skeletonOf (glue j a b) = Skeleton.binary j (skeletonOf a) (skeletonOf b) := by
  have hv := (ha.glue hb j).1
  have hSa := isGraph_skeleton ha.1
  have hSb := isGraph_skeleton hb.1
  show Quot.mk _ _ = graphBin j a.proper.skeleton b.proper.skeleton
  unfold graphBin properBin
  rw [proper_eq hv, proper_eq ha.1, proper_eq hb.1, if_pos ⟨hSa, hSb⟩, proper_eq hSa.1,
    proper_eq hSb.1, ← skeleton_glue j ha.1.1 b, if_pos (isGraph_skeleton hv).1]

/-- Isotopic diagrams have the same skeleton. -/
theorem skeletonOf_eq_of_isotopic {a b : Diagram Bool} (h : Isotopic a b) :
    skeletonOf a = skeletonOf b := by
  induction h with
  | rel x y hxy =>
    unfold skeletonOf
    rw [proper_eq hxy.1.1, proper_eq hxy.2.1.1]
    exact Quot.sound ⟨isGraph_skeleton hxy.1.1, relisted_skeleton_of_move hxy⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The isotopy classes of Gauss diagrams. A Gauss diagram that is not that of a plane diagram is
alone in its class. -/
def Class : Type :=
  Quot Isotopic

/-- Two Gauss diagrams have one class exactly when they are isotopic. -/
theorem Class.mk_eq_mk_iff {a b : Diagram Bool} :
    (Quot.mk _ a : Class) = Quot.mk _ b ↔ Isotopic a b :=
  (Relation.EqvGen.is_equivalence Move).quot_mk_eq_iff a b

/-- The signed knotted trivalent graphs: the isotopy classes of the plane diagrams. -/
def IsGen (x : Class) : Prop :=
  ∃ d, IsDiagram d ∧ Quot.mk _ d = x

/-- The skeleton of a knotted graph: the crossings of its diagrams are forgotten. -/
def Class.skeleton (x : Class) : Skeleton :=
  Quot.lift skeletonOf (fun _ _ h => skeletonOf_eq_of_isotopic h) x

/-- An operation with one input on a knotted graph: the class of the operation on any of its
diagrams. -/
def Class.unary (i : Op₁) (x : Class) : Class :=
  Quot.map (gaussUnary i) (fun _ _ h => h.gaussUnary i) x

/-- An operation with two inputs on two plane diagrams. When one of the two Gauss diagrams is not
that of a plane diagram, the first is returned. -/
def planeGlue (j : Op₂) (a b : Diagram Bool) : Diagram Bool :=
  if IsDiagram a ∧ IsDiagram b then glue j a b else a

/-- An operation with two inputs respects isotopy. -/
theorem isotopic_planeGlue (j : Op₂) {a a' b b' : Diagram Bool} (h : Isotopic a a')
    (h' : Isotopic b b') : Isotopic (planeGlue j a b) (planeGlue j a' b') := by
  unfold planeGlue
  by_cases hp : IsDiagram a ∧ IsDiagram b
  · rw [if_pos hp, if_pos ⟨h.isDiagram_iff.1 hp.1, h'.isDiagram_iff.1 hp.2⟩]
    exact Isotopic.glue hp.1 hp.2 h h' j
  · rw [if_neg hp, if_neg fun e => hp ⟨h.isDiagram_iff.2 e.1, h'.isDiagram_iff.2 e.2⟩]
    exact h

/-- An operation with two inputs on two knotted graphs: the class of the operation on any of
their diagrams. -/
def Class.binary (j : Op₂) (x y : Class) : Class :=
  Quot.map₂ (planeGlue j) (fun a _ _ h => isotopic_planeGlue j (.refl a) h)
    (fun _ _ b h => isotopic_planeGlue j h (.refl b)) x y

/-- An operation with two inputs on the knotted graphs of two plane diagrams. -/
theorem Class.binary_mk (j : Op₂) {a b : Diagram Bool} (ha : IsDiagram a) (hb : IsDiagram b) :
    Class.binary j (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ (glue j a b) :=
  congrArg (Quot.mk _) (if_pos ⟨ha, hb⟩)

theorem Class.skeleton_unary (i : Op₁) {x : Class} (hx : IsGen x) :
    (x.unary i).skeleton = x.skeleton.unary i := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact skeletonOf_gaussUnary i ha

theorem Class.skeleton_binary (j : Op₂) {x y : Class} (hx : IsGen x) (hy : IsGen y) :
    (x.binary j y).skeleton = x.skeleton.binary j y.skeleton := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Class.binary_mk j ha hb]
  exact skeletonOf_glue j ha hb

theorem IsGen.unary (i : Op₁) {x : Class} (hx : IsGen x) : IsGen (x.unary i) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨gaussUnary i a, ha.gaussUnary i, rfl⟩

theorem IsGen.binary (j : Op₂) {x y : Class} (hx : IsGen x) (hy : IsGen y) :
    IsGen (x.binary j y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨glue j a b, ha.glue hb j, (Class.binary_mk j ha hb).symm⟩

/-! ### The kinds -/

/-- A skeleton of signed long knotted trivalent graphs: it is given by a graph without
crossings, with one or two tangle ends and without caps and wens. -/
def IsLongSkeleton (s : Skeleton) : Prop :=
  ∃ g : Diagram Unit, IsGraph g ∧ g.caps = 0 ∧ Mark.wen ∉ g.marks ∧ (g.ends = 1 ∨ g.ends = 2) ∧
    Quot.mk _ g = s

/-- A graph of a long skeleton is a chord diagram without chords. -/
theorem IsLongSkeleton.exists_isChordDiagram {s : Skeleton} (h : IsLongSkeleton s) :
    ∃ g : Diagram Unit, ChordRel.IsChordDiagram g ∧ g.chords = [] ∧ Quot.mk _ g = s := by
  obtain ⟨g, hg, hc, hw, he, rfl⟩ := h
  exact ⟨g, ⟨hg.1, hc, hw, he⟩, hg.2, rfl⟩

/-- An operation with one input keeps the long skeleta. -/
theorem IsLongSkeleton.unary (i : Op₁) {s : Skeleton} (h : IsLongSkeleton s) :
    IsLongSkeleton (s.unary i) := by
  obtain ⟨g, hg, hc, rfl⟩ := h.exists_isChordDiagram
  have hd := ChordRel.isChordDiagram_graphUnary i hg
  rw [IsGraph.skeleton_eq ⟨hg.1, hc⟩] at hd
  refine ⟨graphUnary i g, ⟨hd.1, chords_graphUnary i hc⟩, hd.2.1, hd.2.2.1, hd.2.2.2, ?_⟩
  show _ = Quot.mk _ (properOp (graphUnary i) g)
  unfold properOp
  rw [proper_eq hg.1, if_pos hd.1]

/-- An operation with two inputs keeps the long skeleta. -/
theorem IsLongSkeleton.binary (j : Op₂) {s t : Skeleton} (h : IsLongSkeleton s)
    (h' : IsLongSkeleton t) : IsLongSkeleton (s.binary j t) := by
  obtain ⟨g, hg, hc, rfl⟩ := h.exists_isChordDiagram
  obtain ⟨f, hf, hc', rfl⟩ := h'.exists_isChordDiagram
  have hd := ChordRel.isChordDiagram_glue_graph j hg hf
  refine ⟨glue j g f, ⟨hd.1, chords_glue_graph j ⟨hg.1, hc⟩ ⟨hf.1, hc'⟩⟩, hd.2.1, hd.2.2.1,
    hd.2.2.2, ?_⟩
  show _ = graphBin j g f
  unfold graphBin
  rw [if_pos ⟨⟨hg.1, hc⟩, ⟨hf.1, hc'⟩⟩]
  unfold properBin
  rw [proper_eq hg.1, proper_eq hf.1, if_pos hd.1]

/-- The skeleton of a plane diagram is long. -/
theorem isLongSkeleton_skeletonOf {d : Diagram Bool} (hd : IsDiagram d) :
    IsLongSkeleton (skeletonOf d) := by
  refine ⟨d.skeleton, isGraph_skeleton hd.1, hd.2.1, fun h => hd.2.2.1 ?_, hd.2.2.2.1, ?_⟩
  · rcases Diagram.mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact Diagram.mem_marks.2 (Or.inl ⟨t, ht, (List.mem_filter.1 hx).1⟩)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      exact Diagram.mem_marks.2 (Or.inr ⟨u, hu, (List.mem_filter.1 hx).1⟩)
  · rw [skeletonOf, proper_eq hd.1]

/-- The kinds of signed knotted trivalent graphs: all the skeleta with one or two ends. -/
def Kind : Type :=
  {s : Skeleton // IsLongSkeleton s}

/-- An operation with two inputs applies to the skeleta `s` and `t` when they fit it. -/
def Applies (j : Op₂) (s t : Kind) : Prop :=
  ∃ g f : Diagram Unit, IsGraph g ∧ IsGraph f ∧ Fits j g f ∧
    (Quot.mk _ g : Skeleton) = s.1 ∧ (Quot.mk _ f : Skeleton) = t.1

/-- The operation symbols of signed knotted trivalent graphs: an operation with one input
together with the skeleton of its input, or an operation with two inputs together with the
skeleta of its inputs, to which it applies. -/
def Op : Type :=
  (Op₁ × Kind) ⊕ {j : Op₂ × Kind × Kind // Applies j.1 j.2.1 j.2.2}

end SKTG

open SKTG in
/-- The **signature of signed knotted trivalent graphs**: there is one kind for each skeleton,
that is for each trivalent graph with one or two ends whose edges are directed and whose
vertices carry a sign, a distinguished edge and a cyclic order of their edges, without an
embedding. The graphs are long: a signed knotted trivalent graph is a tangle with one or two ends.
An operation is made at a specified edge, so the edges of a skeleton have names: the
vertices and the closed components are numbered, an edge is named by one of its ends and a closed
component by its number. Graphs with other numbers are isomorphic kinds: an exchange of two numbers
carries the knotted graphs and their operations to those of the other kind.
A graph is recorded as a valid diagram without crossings, up to the order in which
its edges are listed; every kind is the skeleton of a knotted graph.
An operation sends skeleta to the operation applied to these graphs.
The operations are the orientation switch of an edge or closed component and the unzip of
an edge, applied to a skeleton (`Sum.inl (Sum.inl e, s)` and `Sum.inl (Sum.inr ε, s)`), and
the insertion of a tangle with two ends into an edge or closed component, the disjoint union
of two tangles with one end and the two stick-ons of a tangle with one end onto an edge or
closed component, at a vertex of sign `sg`, applied to two skeletons (`Sum.inr` of `Sum.inl e`,
of `Sum.inr (Sum.inl ())` and of `Sum.inr (Sum.inr (e, sg))`, with the two skeleta); these
are listed only for skeleta that fit the operation. An orientation switch or an unzip where the
source has none is listed too and acts as the identity. Leaving these symbols out changes neither
the powers of the augmentation ideal nor which maps commute with the operations
(`Supplements.SignedGraphs.augPow_onSource_iff`, `Supplements.SignedGraphs.isHom_onSource_iff`).

See more: bar-natan-dancso-w-knotted-ii p.49
See more: bar-natan-dancso-w-knotted-ii p.48
Convention: inapplicable switch or unzip is identity (harmless: proved); binary symbols only where they apply; concrete skeleta: vertices, circles, ends numbered (up to isomorphism), edges named by an end; leg 0 distinguished, legs anticlockwise; unzip: other edges in at start, out at end; stick-on from right. -/
def sKTGSig : AlgSignature :=
  AlgSignature.mk Kind Op
    (fun
      | Sum.inl i => [i.2]
      | Sum.inr j => [j.1.2.1, j.1.2.2])
    (fun
      | Sum.inl i =>
        ⟨Skeleton.unary i.1 i.2.1, i.2.2.unary _⟩
      | Sum.inr j =>
        ⟨Skeleton.binary j.1.1 j.1.2.1.1 j.1.2.2.1, j.1.2.1.2.binary _ j.1.2.2.2⟩)

open SKTG in
/-- The algebraic structure **`sKTG` of signed knotted trivalent graphs**: framed trivalent
tangles with one or two ends in three-space, each vertex with a cyclic order of its three
edges, a sign and a distinguished edge, up to isotopy, graded by the skeleta. A graph is the
class of a plane diagram under the Reidemeister moves of framed knotted graphs (the spun
first move, the second, the third and the fourth move), and the objects of a kind are the
classes of the plane diagrams with that skeleton. The operations act on diagrams; they give
plane diagrams, isotopic ones for isotopic diagrams, so they act on the graphs:

* the orientation switch of an edge or closed component; it changes the sign of a vertex at
  an end of the edge unless the edge is the distinguished edge of that vertex;
* the unzip of an edge that is distinguished at both of its ends, which are vertices of
  opposite signs: the edge is doubled and the two vertices disappear;
* the insertion of a tangle with two ends into an edge or closed component;
* the disjoint union of two tangles with one end, a tangle with two ends;
* the two stick-ons of a tangle with one end onto an edge or closed component, at a new vertex
  of either sign at which the stuck-on edge is not distinguished.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: framed graphs are Gauss diagrams, vertices and components numbered to name edges, up to Reidemeister moves (isotopy in space, kept by the operations); unzip needs edges in at its start, out at its end; inapplicable switch or unzip is identity; insertion, stick-on at the edge start, from its right. -/
def sKTG : AlgStructure sKTGSig where
  Obj β := {x : Class // IsGen x ∧ x.skeleton = β.1}
  op
    | Sum.inl i, a =>
      ⟨Class.unary i.1 (a ⟨0, Nat.zero_lt_one⟩).1,
        IsGen.unary _ (a ⟨0, Nat.zero_lt_one⟩).2.1, by
        rw [Class.skeleton_unary _ (a ⟨0, Nat.zero_lt_one⟩).2.1, (a ⟨0, Nat.zero_lt_one⟩).2.2]
        rfl⟩
    | Sum.inr j, a =>
      ⟨Class.binary j.1.1 (a ⟨0, Nat.zero_lt_two⟩).1 (a ⟨1, Nat.one_lt_two⟩).1,
        IsGen.binary _ (a ⟨0, Nat.zero_lt_two⟩).2.1 (a ⟨1, Nat.one_lt_two⟩).2.1, by
        rw [Class.skeleton_binary _ (a ⟨0, Nat.zero_lt_two⟩).2.1 (a ⟨1, Nat.one_lt_two⟩).2.1,
          (a ⟨0, Nat.zero_lt_two⟩).2.2, (a ⟨1, Nat.one_lt_two⟩).2.2]
        rfl⟩

namespace SKTG

/-- The signed knotted trivalent graph of a plane diagram, with its skeleton. -/
def ofDiagram (d : Diagram Bool) (h : IsDiagram d) : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨⟨SKTG.skeletonOf d, isLongSkeleton_skeletonOf h⟩, Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩

/-- The diagram of the noose, without crossings, for chords of any sort: a tangle with one
end and one negative vertex, whose distinguished edge runs from the vertex to the tangle end
and whose two other legs are joined by a loop, which leaves the vertex at the leg `1` and
returns at the leg `2`. -/
def nooseDiagram {σ : Type} : Diagram σ :=
  Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, [], End.leg 0 2)] [] []

/-- The diagram of the right associator, without crossings, for chords of any sort: a tangle
with two ends and four vertices, all edges directed from the end `0` at the bottom to the end
`1` at the top. The bottom edge splits at the negative vertex `0` into a left edge and the
strand `3`; the left edge splits at the negative vertex `1` into the strands `1` and `2`; the
strands `2` and `3` merge at the positive vertex `2`; and the strand `1` merges with their
union at the positive vertex `3` into the top edge. At each vertex the single edge on the
other side is distinguished. The edges are listed in the order: the bottom edge, the left
edge, the strands `3`, `1`, `2`, the right edge, the top edge. -/
def associatorDiagram {σ : Type} : Diagram σ :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [], End.leg 2 2), (End.leg 1 2, [], End.leg 3 1),
      (End.leg 1 1, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
      (End.leg 3 0, [], End.tangle 1)] [] []

/-- The noose is a plane diagram. -/
theorem isDiagram_nooseDiagram : IsDiagram (nooseDiagram : Diagram Bool) := by
  decide

/-- The right associator is a plane diagram. -/
theorem isDiagram_associatorDiagram : IsDiagram (associatorDiagram : Diagram Bool) := by
  decide

end SKTG

/-- The **noose**, a generator of `sKTG`, with its skeleton: the tangle with one end in which
a strand that hangs down from the end closes up to a loop at a negative vertex. The strand is
the distinguished edge of the vertex and points away from it, and the loop leaves the vertex
on the left and returns to it on the right.

See more: bar-natan-dancso-w-knotted-ii p.49
See more: bar-natan-dancso-w-knotted-ii p.55
Convention: the source draws the generators without edge directions; the directions here are those of the w-foam vertex with its first strand reversed, which the source assigns to the noose (p.55): the loop runs down on the left and up on the right. -/
def sKTG.noose : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  SKTG.ofDiagram SKTG.nooseDiagram SKTG.isDiagram_nooseDiagram

/-- The **right associator**, a generator of `sKTG`, with its skeleton: the tangle with two
ends in which a strand splits into a left strand and a third strand, the left strand splits
into a first and a second strand, the second and the third strand merge, and the first strand
merges with their union. All edges are directed upwards; the two vertices at which an edge
splits are negative, the two at which edges merge are positive, and at each vertex the single
edge below, respectively above, is distinguished.

See more: bar-natan-dancso-w-knotted-ii p.49
See more: bar-natan-dancso-w-knotted-ii p.54
Convention: the source draws the generators without edge directions; here all edges point up, so that the vertices are those of the source's pictorial convention and the graph is read from bottom to top as in its Figure 21: the splits (12)3 and 12, then the merges 23 and 1(23). -/
def sKTG.rightAssociator : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  SKTG.ofDiagram SKTG.associatorDiagram SKTG.isDiagram_associatorDiagram

end WFoamB
