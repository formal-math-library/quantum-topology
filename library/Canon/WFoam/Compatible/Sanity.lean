import Canon.WFoam.Compatible
import Canon.WFoam.ChordSKTG.Sanity
import Canon.WFoam.SKTGStructure.Sanity
import Canon.WFoam.SignedKTG.Sanity
import Canon.WFoam.Foam.Sanity
import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.TwistEquation
import Canon.Lemmas.WFoam.Translate.AssociatorEquation
import Canon.Lemmas.WFoam.Translate.NormalisedSolution
import Canon.Lemmas.WFoam.Translate.ProductOrder
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.WFoam.ArrowFlowRel
import Canon.Lemmas.WFoam.LoopCode
import Canon.Lemmas.WFoam.UnknotInvariant
import Canon.Lemmas.WFoam.OrientRelation
import Canon.Lemmas.WFoam.Symbol.Generated
import Canon.Lemmas.WFoam.ToFoamMove
import Canon.Lemmas.WFoam.SKTG.ToFoamSwitch
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.StatementNotions.WFoam.FoamKind
import Canon.Lemmas.WFoam.SKTG.ToFoamIsotopy
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.ChordDiagram.ExpTheta.Sanity

/-!
# Tests for the compatibility of expansions of knotted graphs and of w-foams

The map `a` is computed on the bubble, the right twist, the noose and the right associator;
on tangles without vertices it changes nothing, and it keeps diagrams valid. It carries the
orientation switches and the unzip of knotted graphs to those of foams, and the Reidemeister
moves to the relations of foams: the fourth move across the distinguished edge becomes the
fourth move of foams, for every direction of the edges and both types of vertices. The image
of the noose is a foam, the vertex at which two edges merge with its outer edge joined to its
inner edge, and a foam with an even number of tangle ends is not its image; every graph given
by a planar diagram has a foam as its image.

The map `α` sends a chord to the sum of its two orientations and preserves the augmentation,
so compatible families agree in degree zero: the family that vanishes everywhere is not
compatible with a homomorphic expansion. The chords of a word on the right associator and of
a Gauss code on the noose are computed; a series of horizontal chords that is the value of a
homomorphic expansion has constant term `1`, and a chord with both ends on one strand is no such
series. The series `e^{-c/4} ν^{1/2}` is computed for
`ν = 1` and `ν = e^{c/2}` and in degree one, and it exists and is unique; families with this
value on the noose exist, they have the skeleton of the noose in degree zero and `-1/4` times
the chord on the loop in degree one, and the family that vanishes does not have it. The
associator equation says, for a horizontal chord associator `Φ`, that `Φ` is the operator `Φ_G`
of Alekseev and Torossian for `G = F^{2,1}`, and every such associator has a solution; with the
factors in the opposite order no solution of the Kashiwara–Vergne equations would satisfy it. With
`F = 1` it forces the term of degree one of `Φ` to vanish, and the trivial series satisfies it
with the conjugations `F = e^{ct}`. The twist equation gives in
degree two the same condition as the first Kashiwara–Vergne equation, the trivial automorphism
and the conjugations `e^{ct}` do not satisfy it, for the solutions of the first equation it is
the symmetry `τ(F) = F`, and a solution of the Kashiwara–Vergne problem satisfies it.
-/

namespace WFoamB

namespace CompatibleSanity

open WFoamB.Diagram SKTG SKTGSanity IsFoamOf IsCompatible

open SKTGStructureSanity (strandGraph ends_eq_of_mk_eq)

open ChordSKTGSanity (cstrand)

open IsHorizontalSeries (strandWord)

open IsNooseValue (codeMarks expChord IsRoot IsUnknotInvariant)

/-! ### Diagrams of knotted graphs read as foam diagrams -/

/-- The diagrams obtained from `d` by reversing some of the three edges at its vertex `0` and
of the distinguished edge of its vertex `1`. -/
def orientations (d : Diagram Bool) : List (Diagram Bool) :=
  [End.leg 0 0, End.leg 0 1, End.leg 0 2, End.leg 1 0].sublists.map fun l =>
    l.foldl (fun d ε => SKTG.switch ε d) d

/-- The end of the foam diagram that an end of a diagram of a knotted graph becomes: the two
legs of a vertex that are not distinguished exchange their numbers when the foam vertex is
of type `true`. -/
def foamEnd (d : Diagram Bool) : End → End
  | End.leg v l => End.leg v (if foamType d v then -l else l)
  | ε => ε

/-- The type of the foam vertex. At the lower vertex of the bubble the two edges that are not
distinguished point away from the vertex, at the upper vertex towards it, and at both the
type is the sign of the vertex. Reversing edges changes the signs of the vertices, by the
rule of the knotted graphs, and not the types. The vertex of the noose is negative, and one
of its two edges that are not distinguished points each way: its type is `true`. -/
theorem foamType_values (s t : Bool) :
    foamType (bubble s t [] [] []) 0 = s ∧ foamType (bubble s t [] [] []) 1 = t ∧
    (∀ d ∈ orientations (bubble s t [] [] []), foamType d 0 = s ∧ foamType d 1 = t) ∧
    ((orientations (bubble s t [] [] [])).map fun d => d.vertices).dedup.length = 2 ∧
    foamType (nooseDiagram : Diagram Bool) 0 = true := by
  revert s t
  decide

/-- The map `a` on diagrams. The bubble with a negative vertex below and a positive vertex
above becomes the foam bubble: a vertex at which an edge splits and a vertex at which two
edges merge, the inner edges joined to each other and the outer edges to each other. The
right twist, in which the left edge passes over the right one, becomes the foam in which the
outer edge of the splitting vertex passes over its inner edge and ends as the inner edge of
the merging vertex. The noose becomes the vertex of type `true` whose stem is the tangle end
and whose outer edge runs into its inner edge. At the right associator the two legs that are
not distinguished exchange their numbers at the two positive vertices. Diagrams without
vertices do not change. -/
theorem toFoam_values (s : Bool) :
    toFoam (bubble false true [] [] []) =
      Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 1), (End.leg 0 2, [], End.leg 1 2),
        (End.leg 1 0, [], End.tangle 1)] [] [] ∧
    toFoam (twisted [Mark.under 0] [Mark.over 0] [true]) =
      Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [Mark.under 0], End.leg 1 2), (End.leg 0 2, [Mark.over 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [true] ∧
    toFoam (nooseDiagram : Diagram Bool) =
      Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 2, [], End.leg 0 1)] [] [] ∧
    toFoam (associatorDiagram : Diagram Bool) =
      Diagram.mk 2 [false, false, true, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 2, [], End.leg 1 0), (End.leg 0 1, [], End.leg 2 1),
        (End.leg 1 2, [], End.leg 3 2), (End.leg 1 1, [], End.leg 2 2),
        (End.leg 2 0, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] [] ∧
    toFoam strand = strand ∧ toFoam (trefoil s s s) = trefoil s s s ∧
    toFoam (hopf s s) = hopf s s := by
  revert s
  decide

/-- The map `a` carries the orientation switch of a knotted graph to the orientation switch
of foams at the corresponding end: on the bubble with any signs of its vertices, on two
bubbles, on the noose and on the right associator, at every end of the skeleton. -/
theorem toFoam_switch (s t : Bool) :
    ∀ d ∈ [bubble s t [] [] [], twoBubbles [] [] [], nooseDiagram, associatorDiagram,
        twisted [Mark.under 0] [Mark.over 0] [true]],
      ∀ ε ∈ d.skeletonEnds, toFoam (SKTG.switch ε d) = switchEdge (foamEnd d ε) (toFoam d) := by
  revert s t
  decide

/-- The map `a` carries the unzip of a knotted graph to the unzip of foams: for two bubbles
joined by an edge that is bare, or carries a kink, or is linked with a circle, or lies over
or under a circle, the unzip of this edge read as a foam is the unzip of the foam, as
diagrams on a skeleton. -/
theorem toFoam_unzip :
    ∀ d ∈ [twoBubbles [] [] [], twoBubbles [Mark.over 0, Mark.under 0] [true] [],
        twoBubbles [Mark.under 0, Mark.over 0] [false] [],
        twoBubbles [Mark.over 0, Mark.under 1] [true, true] [[Mark.under 0, Mark.over 1]],
        twoBubbles [Mark.over 0, Mark.under 1] [false, false] [[Mark.under 0, Mark.over 1]],
        twoBubbles [Mark.over 0, Mark.over 1] [true, false] [[Mark.under 1, Mark.under 0]],
        twoBubbles [Mark.under 0, Mark.under 1] [true, false] [[Mark.over 1, Mark.over 0]]],
      IsDiagram d ∧ ∀ ε ∈ [End.leg 1 0, End.leg 2 0],
        Same (toFoam (SKTG.unzip ε d)) (WFoamB.unzip ε (toFoam d)) := by
  decide +kernel

/-! ### General properties of the map on diagrams -/

/-- The marks of a diagram of a knotted graph read as a foam diagram are those of the
diagram. -/
theorem marks_toFoam {σ : Type} (d : Diagram σ) : (toFoam d).marks = d.marks := by
  unfold toFoam
  rw [marks_setVertices, marks_mapEnds]

/-- The tangle ends, the chords and the number of vertices do not change. -/
theorem toFoam_fields {σ : Type} (d : Diagram σ) :
    (toFoam d).ends = d.ends ∧ (toFoam d).chords = d.chords ∧ (toFoam d).caps = d.caps ∧
      (toFoam d).loops = d.loops ∧ (toFoam d).vertices.length = d.vertices.length :=
  ⟨rfl, rfl, rfl, rfl, by
    change ((List.range d.vertices.length).map (foamType d)).length = _
    rw [List.length_map, List.length_range]⟩

/-- Reading as a foam is the exchange of the legs at the vertices of type `true`. -/
theorem toFoam_eq_relabel {σ : Type} (d : Diagram σ) :
    toFoam d = SKTG.relabel (foamType d) d :=
  rfl

/-- A valid diagram read as a foam diagram is valid. -/
theorem valid_toFoam {σ : Type} {d : Diagram σ} (h : d.Valid) : (toFoam d).Valid :=
  SKTG.valid_toFoam h

/-- The bubble with a circle that crosses the edge above the vertex `1` twice, over it when
`up` is true and under it otherwise. -/
def ringTop (up : Bool) (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 1 2),
      (End.leg 0 2, [], End.leg 1 1),
      (End.leg 1 0, if up then [Mark.under 0, Mark.under 1] else [Mark.over 0, Mark.over 1],
        End.tangle 1)]
    [if up then [Mark.over 0, Mark.over 1] else [Mark.under 0, Mark.under 1]] [a, b]

/-- The map `a` carries the first three Reidemeister moves of knotted graphs to relations of
foams: the two kinks of one sign, a strand over a circle and the strand beside the circle,
the bubble with a circle over an edge and beside it, and the closures of the two braids. -/
theorem toFoam_rel (s : Bool) :
    ORel (toFoam (kink [Mark.over 0, Mark.under 0] s))
      (toFoam (kink [Mark.under 0, Mark.over 0] s)) ∧
    ORel (toFoam (overlap true false))
      (toFoam (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [])) ∧
    ORel (toFoam (ring true true false))
      (toFoam (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [[]] [])) ∧
    ORel (toFoam braidA) (toFoam braidB) := by
  revert s
  decide

/-- The map `a` carries the fourth move across the distinguished edge of a vertex to the
fourth move of foams. A circle under the edge below the lower vertex of the bubble, or under
the edge above its upper vertex, is moved under the vertex: for both signs of its crossing
next to the vertex and all directions of the edges, the result read as a foam is the result
of the fourth move of foams, in which the circle meets the inner and the outer edge in the
order that the type of the vertex prescribes; at the upper vertex, where the legs `1` and
`2` exchange their numbers, the two crossings with these legs are numbered the other way. -/
theorem toFoam_slide_under (s : Bool) :
    (∀ d ∈ orientations (ring false s !s), Slide d (slide false 0 0 1 d) ∧
      toFoam (slide false 0 0 1 d) = moveR4 false 0 1 (toFoam d) ∧
      ORel (toFoam d) (toFoam (slide false 0 0 1 d))) ∧
    ∀ d ∈ orientations (ringTop false s !s), Slide d (slide false 1 0 0 d) ∧
      toFoam (slide false 1 0 0 d) = (moveR4 false 1 0 (toFoam d)).swapChords 0 2 := by
  revert s
  decide +kernel

/-- A circle over the edge below the lower vertex of the bubble, or over the edge above its
upper vertex, is moved over the vertex: the result read as a foam is the result of the fourth
move of foams, up to the order of the two consecutive passages of the circle over the two
other edges, which commute in foams, and up to the numbering of the two crossings at the
upper vertex. -/
theorem toFoam_slide_over :
    (∀ d ∈ orientations (ring true true false),
      toFoam (slide true 0 0 1 d) = moveR4 true 0 1 (toFoam d)) ∧
    (∀ d ∈ orientations (ring true false true),
      MoveOC (moveR4 true 0 1 (toFoam d)) (toFoam (slide true 0 0 1 d))) ∧
    (∀ d ∈ orientations (ringTop true false true),
      toFoam (slide true 1 0 0 d) = (moveR4 true 1 0 (toFoam d)).swapChords 0 2) ∧
    ∀ d ∈ orientations (ringTop true true false),
      MoveOC ((moveR4 true 1 0 (toFoam d)).swapChords 0 2) (toFoam (slide true 1 0 0 d)) := by
  decide +kernel

/-! ### The images of the noose and of the strand -/

/-- The wiring diagram that joins the second and the third end of its input and keeps the
first. -/
def closeLoop : WiringDiagram [[true, false, true]] [true] :=
  WiringDiagram.ofList [3, 2, 1, 0] 0 (by decide)

/-- The foam vertex of type `true` whose outer edge runs into its inner edge. -/
def nooseFoam : Σ β : oSkeletonSig.Kind, wTFo.Obj β :=
  ⟨_, wTFo.op (Sum.inl (⟨_, _, closeLoop⟩,
      [(wTFo.gen (Sum.inr (Sum.inl (true, true, false, true)))).1]))
    (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inl (true, true, false, true)))).2)⟩

/-- The wiring diagram without inputs that is a single strand. -/
def oneStrand : WiringDiagram [] [false, true] :=
  WiringDiagram.ofList [1, 0] 0 (by decide)

/-- The foam of the bare strand. -/
def strandFoam : Σ β : oSkeletonSig.Kind, wTFo.Obj β :=
  ⟨_, wTFo.op (Sum.inl (⟨_, _, oneStrand⟩, [])) (fun i => i.elim0)⟩

/-- The image of the noose is a foam: the vertex at which two edges merge, with its stem
pointing away from it, its inner edge towards it and its outer edge away from it, whose
outer edge is joined to its inner edge by a wiring diagram. The image of the bare strand is
the strand of foams. -/
theorem isFoamOf_examples : IsFoamOf sKTG.noose nooseFoam ∧ IsFoamOf strandGraph strandFoam := by
  refine ⟨⟨nooseDiagram, rfl, ?_⟩, ⟨strand, rfl, ?_⟩⟩
  · refine (congrArg (Quot.mk _) (show properOp (rewire closeLoop)
      (properJuxt (vertexOf true true false true) empty) = Diagram.mk 1 [true] 0
        [(End.leg 0 2, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 0)] [] [] by decide)).trans ?_
    exact Quot.sound (Cong.of _ _ (by decide))
  · exact congrArg (Quot.mk _) (show properOp (rewire oneStrand) empty = toFoam strand by decide)

/-- A Reidemeister move of knotted graphs keeps the foam types of the vertices. -/
theorem foamType_move {d d' : Diagram Bool} (h : SKTG.Move d d') : foamType d' = foamType d :=
  foamType_eq_of_move h

/-- Isotopic knotted graphs have the same image: their diagrams, read as foam diagrams, are
congruent by the relations of orientable foams. -/
theorem cong_toFoam_of_isotopic {d d' : Diagram Bool} (h : SKTG.Isotopic d d') :
    WFoamB.Cong ORel ofoamAux (toFoam d) (toFoam d') :=
  SKTG.cong_toFoam_of_isotopic h

/-- The image does not depend on the diagram: isotopic diagrams give one foam, with one
skeleton. -/
theorem image_unique_of_isotopic {d d' : Diagram Bool}
    {y y' : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (h : SKTG.Isotopic d d')
    (hy : y.2.1 = Quot.mk _ (toFoam d)) (hy' : y'.2.1 = Quot.mk _ (toFoam d')) : y = y' := by
  obtain ⟨⟨s, hs⟩, ⟨a, ha, has⟩⟩ := y
  obtain ⟨⟨s', hs'⟩, ⟨a', ha', has'⟩⟩ := y'
  obtain rfl : a = a' := hy.trans ((Quot.sound (cong_toFoam_of_isotopic h)).trans hy'.symm)
  obtain rfl : s = s' := has.symm.trans has'
  rfl

/-- Every graph given by a planar diagram has an image, so the twists, the associators, the
balloon and the other generators have. -/
theorem exists_isFoamOf {d : Diagram Bool} (h : SKTG.IsDiagram d) :
    ∃ y, IsFoamOf (SKTG.ofDiagram d h) y := by
  have hg := isGenerated_toFoam h
  exact ⟨⟨⟨_, _, hg, rfl⟩, ⟨_, hg, rfl⟩⟩, d, rfl, rfl⟩

/-- The image of a knotted graph has as many tangle ends as the graph, modulo two. -/
theorem ends_of_isFoamOf {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (h : IsFoamOf x y) {d e : Diagram Bool}
    (hd : x.2.1 = Quot.mk _ d) (he : y.2.1 = Quot.mk _ e) (h0 : d.proper.ends ≠ 0) :
    e.ends % 2 = d.proper.ends % 2 := by
  obtain ⟨d₀, h1, h2⟩ := h
  have e1 : d₀.proper.ends = d.proper.ends := ends_eq_of_mk_eq (h1.symm.trans hd)
  have hv : d₀.Valid := by
    by_contra hv
    have : d₀.proper = empty := if_neg hv
    rw [this] at e1
    exact h0 e1.symm
  rw [Diagram.proper_of_valid hv] at e1
  have e2 : (toFoam d₀).ends % 2 = e.ends % 2 :=
    FoamSanity.ends_mod_two_of_mk_eq
      (fun a b hab => ⟨hab.1, hab.2.1, FoamSanity.ends_eq_of_rel.1 hab⟩)
      (fun i a => (FoamSanity.ends_aux_mod_two a).2 i) (h2.symm.trans he)
  rw [← e2, ← e1]
  rfl

/-- The strand of foams and the crossings are not the image of the noose, and the image of
the noose is not the image of the bare strand. -/
theorem not_isFoamOf (s : Bool) :
    ¬ IsFoamOf sKTG.noose strandFoam ∧ ¬ IsFoamOf sKTG.noose (wTFo.gen (Sum.inl s)) ∧
    ¬ IsFoamOf strandGraph nooseFoam := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ends_of_isFoamOf h (d := nooseDiagram) (e := strand) rfl
      (congrArg (Quot.mk _) (show properOp (rewire oneStrand) empty = strand by decide))
      (by decide)
    revert this
    decide
  · have := ends_of_isFoamOf h (d := nooseDiagram) (e := crossing s) rfl rfl (by decide)
    revert this
    cases s <;> decide
  · have := ends_of_isFoamOf h (d := strand) (e := properOp (rewire closeLoop)
      (properJuxt (vertexOf true true false true) empty)) rfl rfl (by decide)
    revert this
    decide

/-- The map `a` carries the switch of every edge and of every closed component of every diagram
to the switch of foams at the same place. -/
theorem toFoam_switch_all (d : Diagram Bool) (hd : d.HasSkeleton) (k : ℕ) :
    (∀ ε, toFoam (SKTG.switch ε d) = switchEdge (SKTG.flipEnd (foamType d) ε) (toFoam d)) ∧
      toFoam (SKTG.switchLoop not k d) = SKTG.switchLoop not k (toFoam d) :=
  ⟨fun ε => SKTG.toFoam_switchWith not ε hd, SKTG.toFoam_switchLoop not k d⟩

/-! ### The map `α` and compatible families -/

section Alpha

variable (K : Type*) [Field K]

/-- The value of `α` on a chord diagram: the sum over the sets `T` of chords of the diagram
read on the skeleton of foams, with the chords in `T` directed from their second end to their
first and the others from their first end to their second. -/
theorem alphaLin_single (d : ChordRel.Diag) :
    alphaLin K (Finsupp.single d 1) =
      ∑ T ∈ (Finset.range d.1.chords.length).powerset,
        Finsupp.single ((toFoam d.1).mapMarks (flipMark T)) 1 := by
  unfold alphaLin
  rw [Finsupp.linearCombination_single, one_smul]

/-- The values of `α`. A chord on the strand goes to the sum of the two arrows on the strand:
the arrow from the first end of the chord to its second end and the arrow from the second
end to the first. The chord on the loop of the noose goes to the sum of the two arrows on the
edge of the foam that runs from the outer leg of its vertex to the inner leg. A diagram
without chords goes to itself, read as a foam diagram. -/
theorem alphaLin_values :
    alphaLin K (Finsupp.single ⟨cstrand [Mark.over 0, Mark.under 0] 1, by decide⟩ 1) =
      Finsupp.single (cstrand [Mark.over 0, Mark.under 0] 1) 1 +
        Finsupp.single (cstrand [Mark.under 0, Mark.over 0] 1) 1 ∧
    alphaLin K (Finsupp.single ⟨IsNooseValue.codeDiagram [0, 0], by decide⟩ 1) =
      Finsupp.single (Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 2, [Mark.over 0, Mark.under 0], End.leg 0 1)] [] [()]) 1 +
      Finsupp.single (Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 2, [Mark.under 0, Mark.over 0], End.leg 0 1)] [] [()]) 1 ∧
    alphaLin K (Finsupp.single ⟨nooseDiagram, by decide⟩ 1) =
      Finsupp.single (toFoam nooseDiagram) 1 := by
  have hp : (Finset.range 1).powerset = {∅, {0}} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [alphaLin_single]
    change ∑ T ∈ (Finset.range 1).powerset, _ = _
    rw [hp, Finset.sum_pair (by decide)]
    exact congrArg₂ (fun a b : Diagram Unit => Finsupp.single a (1 : K) + Finsupp.single b 1)
      (by decide) (by decide)
  · rw [alphaLin_single]
    change ∑ T ∈ (Finset.range 1).powerset, _ = _
    rw [hp, Finset.sum_pair (by decide)]
    exact congrArg₂ (fun a b : Diagram Unit => Finsupp.single a (1 : K) + Finsupp.single b 1)
      (by decide) (by decide)
  · rw [alphaLin_single]
    change ∑ T ∈ (Finset.range 0).powerset, _ = _
    rw [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton]
    exact congrArg (fun a : Diagram Unit => Finsupp.single a (1 : K)) (by decide)

/-- A term of the value of `α` on a chord diagram has no chord ends exactly when the diagram
has none. -/
theorem bare_term (T : Finset ℕ) (d : Diagram Unit) :
    ((toFoam d).mapMarks (flipMark T)).Bare ↔ d.Bare := by
  unfold Bare
  rw [marks_mapMarks, marks_toFoam, List.forall_mem_map]
  exact forall₂_congr fun m _ => ⟨fun h => not_not.1 fun hm =>
    Orientation.flipMark_ne_wen T hm h, fun h => by rw [h]; rfl⟩

/-- `α` sends the relations of chord diagrams, the 4T and VI relations and the identifications
of the ways to write one chord diagram, to relations of arrow diagrams. -/
theorem mk_alphaLin_relation {r : ChordRel.Diag →₀ K} (hr : r ∈ ChordRel K) :
    ArrowSpace.mk K true (alphaLin K r) = 0 := by
  have h := (Orientation.respects_orientSum (K := K) (o := true) foamType fun d d' hv hs => by
    funext v
    unfold foamType
    rw [hv, hs, hs]).map_eq_zero (fun d : ChordRel.Diag => ArrowSpace.mk K true
      (Orientation.orientSum K (SKTG.relabel (foamType d.1) d.1))) (fun _ => rfl) hr
  rw [← h, ← LinearMap.comp_apply]
  refine DFunLike.congr_fun (Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_) r
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul, alphaLin_single, toFoam_eq_relabel]
  rfl

/-- Compatibility does not depend on the combination that represents the value of `Zᵘ`: one of
them has the value of `Zʷ` as its image exactly when all have. -/
theorem isCompatible_iff_forall
    (Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    IsCompatible K Zu Zw ↔
      ∀ (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β),
        IsFoamOf x y → ∀ (m : ℕ) (c : ChordRel.Diag →₀ K),
          ChordSpace.mk K c = (Zu x.1 x.2 m).1 →
            ArrowSpace.mk K true (alphaLin K c) = (Zw y.1 y.2 m).1 := by
  refine ⟨fun h x y hxy m c hc => ?_, fun h x y hxy m => ?_⟩
  · obtain ⟨c', h1, h2⟩ := h x y hxy m
    rw [← h2, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact mk_alphaLin_relation K ((Submodule.Quotient.eq _).1 (hc.trans h1.symm))
  · obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (ChordRel K) (Zu x.1 x.2 m).1
    exact ⟨c, hc, h x y hxy m c hc⟩

/-- A family compatible with `Zᵘ` has one value on all images of one knotted graph in one kind:
no choice of the diagram of the graph changes it. -/
theorem isCompatible_image_unique
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y y' : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (hy : IsFoamOf x y) (hy' : IsFoamOf x y')
    (m : ℕ) : (Zw y.1 y.2 m).1 = (Zw y'.1 y'.2 m).1 := by
  obtain ⟨c, hc, hz⟩ := h x y hy m
  rw [← hz, (isCompatible_iff_forall K Zu Zw).1 h x y' hy' m c hc]

/-- All images of one knotted graph have one kind, whatever diagrams of the graph are read as
foams: the skeleton of the graph read as a skeleton of foams. -/
theorem isFoamOf_kind_unique {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y y' : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (hy : IsFoamOf x y) (hy' : IsFoamOf x y') :
    y.1 = y'.1 :=
  hy.kind_unique hy'

/-- The kind of an image is the skeleton of the graph read as a skeleton of foams. -/
theorem isFoamOf_skeleton {d : Diagram Bool} (hd : SKTG.IsDiagram d)
    {y : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (h : IsFoamOf (SKTG.ofDiagram d hd) y) :
    y.1.1 = Quot.mk _ ((toFoam (d.skeleton : Diagram Unit)).skeleton : Diagram Bool) :=
  h.skeleton_eq (show Quot.mk _ (d.skeleton : Diagram Unit) = SKTG.skeletonOf d by
      unfold SKTG.skeletonOf
      rw [SKTG.proper_eq hd.1])
    (fun hw => hd.2.2.1 (by
      obtain ⟨w, hw', hxw⟩ := List.mem_flatten.1 hw
      simp only [Diagram.words, Diagram.skeleton, strands_mk, loops_mk, List.map_map,
        List.mem_append, List.mem_map, Function.comp_apply] at hw'
      rcases hw' with ⟨s, hs, rfl⟩ | ⟨v, hv, rfl⟩
      · exact List.mem_flatten.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩),
          (List.mem_filter.1 hxw).1⟩
      · exact List.mem_flatten.2 ⟨_, List.mem_append_right _ hv, (List.mem_filter.1 hxw).1⟩))

/-- Every knotted graph has exactly one image, so `IsFoamOf` is the graph of a map on the knotted
graphs. -/
theorem existsUnique_isFoamOf (x : Σ β : sKTGSig.Kind, sKTG.Obj β) :
    ∃! y : Σ β : oSkeletonSig.Kind, wTFo.Obj β, IsFoamOf x y :=
  IsFoamOf.existsUnique x

/-- It is enough to ask for compatibility at the knotted graphs of the plane diagrams: there are no
others. -/
theorem isCompatible_iff_isDiagram
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsCompatible K Zu Zw ↔
      ∀ (d : Diagram Bool) (hd : SKTG.IsDiagram d) (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β),
        IsFoamOf (SKTG.ofDiagram d hd) y → ∀ m, ∃ c : ChordRel.Diag →₀ K,
          ChordSpace.mk K c = (Zu (SKTG.ofDiagram d hd).1 (SKTG.ofDiagram d hd).2 m).1 ∧
            ArrowSpace.mk K true (alphaLin K c) = (Zw y.1 y.2 m).1 := by
  refine ⟨fun h _ _ y hy => h _ y hy, fun h x y hy => ?_⟩
  obtain ⟨d, hd, rfl⟩ := SKTGStructureSanity.obj_values.1 x
  exact h d hd y hy

/-- The augmentation of the classes of arrow diagrams on skeleta of orientable foams. -/
noncomputable def augW : ArrowSpace.Raw K true →ₗ[K] K :=
  (ArrowSpace.ideal K true).liftQ (ArrowSpace.augmentation K)
    (sInf_le ⟨ArrowSpace.rel_subset_ker_augmentation K true,
      ArrowSpace.stable_ker_augmentation K⟩)

/-- The augmentation of a class of a diagram. -/
theorem augW_of (d : Diagram Unit) :
    augW K (ArrowSpace.of K true d) = if d.Valid ∧ d.Bare then 1 else 0 :=
  ArrowSpace.augmentation_single K d 1

/-- On a chord diagram `α` preserves the augmentation: it is `1` without chords and `0`
with chords. -/
theorem augmentation_alphaLin (d : ChordRel.Diag) :
    augW K (ArrowSpace.mk K true (alphaLin K (Finsupp.single d 1))) =
      if d.1.Bare then 1 else 0 := by
  show ArrowSpace.augmentation K (alphaLin K (Finsupp.single d 1)) = _
  rw [alphaLin_single, map_sum]
  by_cases hb : d.1.Bare
  · rw [if_pos hb, d.2.1.bare_iff.1 hb, List.length_nil, Finset.range_zero,
      Finset.powerset_empty, Finset.sum_singleton, ArrowSpace.augmentation_single,
      if_pos ⟨Orientation.valid_flip (valid_toFoam d.2.1) ∅, (bare_term ∅ d.1).2 hb⟩]
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [ArrowSpace.augmentation_single, if_neg fun h => hb ((bare_term T d.1).1 h.2)]

/-- Compatibility computes the terms of degree zero: on the graph of a plane diagram without
crossings the value of `Zʷ` begins with its skeleton read on the skeleton of foams. The strand
gives the strand, the noose the vertex with its outer edge joined to its inner edge, and a
bubble the two foam vertices of the types of `foamType`. -/
theorem compatible_degree_zero {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Zu)
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) :
    (∀ (s t : Bool) (hb : IsDiagram (bubble s t [] [] []))
      (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β), IsFoamOf (ofDiagram _ hb) y →
        (Zw y.1 y.2 0).1 =
          ArrowSpace.of K true (toFoam ((bubble s t [] [] []).skeleton : Diagram Unit))) ∧
    (Zw strandFoam.1 strandFoam.2 0).1 = ArrowSpace.of K true (cstrand [] 0) ∧
    (Zw nooseFoam.1 nooseFoam.2 0).1 = ArrowSpace.of K true (toFoam nooseDiagram) := by
  have key : ∀ (e : Diagram Bool) (he : IsDiagram e)
      (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β), IsFoamOf (ofDiagram e he) y →
      (∀ T, IsHomomorphicExpansionU.resolve e T = e) →
      ∀ d : ChordRel.Diag, IsHomomorphicExpansionU.chords e ∅ = d.1 → d.1.chords = [] →
        toFoam d.1 = (toFoam d.1).mapMarks (flipMark ∅) →
        (Zw y.1 y.2 0).1 = ArrowSpace.of K true (toFoam d.1) := by
    intro e he y hy hr d hd hc hf
    have h1 := (isCompatible_iff_forall K Zu Zw).1 h _ y hy 0 (Finsupp.single d 1) ?_
    · rw [← h1, alphaLin_single, hc, List.length_nil, Finset.range_zero, Finset.powerset_empty,
        Finset.sum_singleton, ← hf]
      rfl
    · rw [ChordSKTGSanity.expansion_degree_zero K hZ e he hr, hd, ChordSpace.of,
        ChordRel.chordSum_singleton]
  refine ⟨fun s t hb y hy => ?_, ?_, ?_⟩
  · let d : Diagram Unit := (bubble s t [] [] []).skeleton
    have hd : ChordRel.IsChordDiagram d := by
      show ChordRel.IsChordDiagram (Diagram.mk 2 [s, t] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [])
      cases s <;> cases t <;> decide
    have hc : IsHomomorphicExpansionU.chords (bubble s t [] [] []) ∅ = d := rfl
    exact key _ hb y hy (fun _ => rfl) ⟨d, hd⟩ hc rfl rfl
  · have := key strand (by decide) strandFoam isFoamOf_examples.2 (fun _ => rfl)
      ⟨cstrand [] 0, by decide⟩ (by decide) rfl (by decide)
    exact this
  · exact key nooseDiagram isDiagram_nooseDiagram nooseFoam isFoamOf_examples.1 (fun _ => rfl)
      ⟨nooseDiagram, by decide⟩ (by decide) rfl (by decide)

/-- Compatibility in degree one: the images of the positive and of the negative kink on the
strand differ by the sum of the two arrows on the strand, the two orientations of the chord. -/
theorem compatible_kink {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Zu)
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) {y y' : Σ β : oSkeletonSig.Kind, wTFo.Obj β}
    (hy : IsFoamOf ⟨_, ChordSKTGSanity.onStrand (kink [Mark.over 0, Mark.under 0] true)
      (by decide) (by decide)⟩ y)
    (hy' : IsFoamOf ⟨_, ChordSKTGSanity.onStrand (kink [Mark.under 0, Mark.over 0] false)
      (by decide) (by decide)⟩ y') :
    (Zw y.1 y.2 1).1 - (Zw y'.1 y'.2 1).1 =
      ArrowSpace.of K true (cstrand [Mark.over 0, Mark.under 0] 1) +
        ArrowSpace.of K true (cstrand [Mark.under 0, Mark.over 0] 1) := by
  obtain ⟨a, ha, ha'⟩ := h _ y hy 1
  obtain ⟨b, hb, hb'⟩ := h _ y' hy' 1
  have e : ChordSpace.mk K (a - b) =
      ChordSpace.mk K (Finsupp.single ⟨cstrand [Mark.over 0, Mark.under 0] 1, by decide⟩ 1) := by
    rw [map_sub, ha, hb, ← ChordRel.chordSum_singleton]
    exact ChordSKTGSanity.expansion_kink K hZ
  have := mk_alphaLin_relation K ((Submodule.Quotient.eq _).1 e)
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [← ha', ← hb', ← map_sub, ← map_sub, this, (alphaLin_values K).1, map_add]
  rfl

/-- The family that vanishes everywhere is compatible with the family that vanishes everywhere,
and with no homomorphic expansion of the knotted graphs. -/
theorem compatible_zero :
    IsCompatible K (fun _ _ _ => 0) (fun _ _ _ => 0) ∧
      ∀ {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m},
        IsHomomorphicExpansionU K Zu → ¬ IsCompatible K Zu (fun _ _ _ => 0) := by
  refine ⟨fun _ _ _ _ => ⟨0, map_zero _, by rw [map_zero, map_zero]; rfl⟩, fun hZ h => ?_⟩
  have h0 := congrArg (augW K) (compatible_degree_zero K hZ h).2.2
  rw [augW_of, if_pos (by decide)] at h0
  change augW K 0 = 1 at h0
  rw [map_zero] at h0
  exact zero_ne_one h0

end Alpha

/-! ### The values on the right associator and on the noose -/

section Values

variable (K : Type*) [Field K]

/-- The chords of a word on the three strands. In the word `t¹² t¹³ t²³` the first strand
carries the first ends of the chords `0` and `1`, the second strand the second end of the
chord `0` and then the first end of the chord `2`, the third strand the second ends of the
chords `1` and `2`. -/
theorem strandWord_values :
    strandWord 0 [0, 1, 2] = [Mark.over 0, Mark.over 1] ∧
    strandWord 1 [0, 1, 2] = [Mark.under 0, Mark.over 2] ∧
    strandWord 2 [0, 1, 2] = [Mark.under 1, Mark.under 2] := by
  decide

/-- The chord diagrams of the words on the right associator. The empty word gives the
skeleton; in the word `t²³ t¹²` the chord `0` joins the middle strand to the right one, and
the chord `1`, above it, the left strand to the middle one. For every word of length at most
two the diagram is a valid chord diagram on the skeleton of the right associator. -/
theorem wordDiagram_values :
    IsHorizontalSeries.wordDiagram [] = associatorDiagram ∧
    IsHorizontalSeries.wordDiagram [2, 0] = Diagram.mk 2 [false, false, true, true] 0
      [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
        (End.leg 0 1, [Mark.under 0], End.leg 2 2), (End.leg 1 2, [Mark.over 1], End.leg 3 1),
        (End.leg 1 1, [Mark.over 0, Mark.under 1], End.leg 2 1),
        (End.leg 2 0, [], End.leg 3 2), (End.leg 3 0, [], End.tangle 1)] [] [(), ()] ∧
    (∀ a : Fin 3, (IsHorizontalSeries.wordDiagram [a]).Valid ∧
      ((IsHorizontalSeries.wordDiagram [a]).skeleton : Diagram Bool) = associatorDiagram) ∧
    (∀ a b : Fin 3, (IsHorizontalSeries.wordDiagram [a, b]).Valid ∧
      ((IsHorizontalSeries.wordDiagram [a, b]).skeleton : Diagram Bool) = associatorDiagram) := by
  decide

/-- The chord diagram of a word on the right associator has as many chords as the word has
letters. -/
theorem length_wordDiagram (w : List (Fin 3)) :
    (IsHorizontalSeries.wordDiagram w).chords.length = w.length :=
  List.length_replicate

/-- Stacking: the chords of a product of two words are those of the first word and, above
them, those of the second with their numbers moved up. -/
theorem strandWord_append (k : Fin 3) (u v : List (Fin 3)) :
    strandWord k (u ++ v) = strandWord k u ++ (strandWord k v).map (Mark.map (u.length + ·)) := by
  have e : ∀ (n : ℕ) (v : List (Fin 3)), ((v.zipIdx n).filterMap fun a =>
      if (![0, 0, 1] : Fin 3 → Fin 3) a.1 = k then some (Mark.over a.2)
      else if (![1, 2, 2] : Fin 3 → Fin 3) a.1 = k then some (Mark.under a.2) else none) =
      (strandWord k v).map (Mark.map (n + ·)) := fun n v => by
    unfold IsHorizontalSeries.strandWord
    rw [List.map_filterMap, List.zipIdx_eq_map_add, List.filterMap_map]
    refine List.filterMap_congr fun a _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [← e]
  unfold IsHorizontalSeries.strandWord
  rw [List.zipIdx_append, List.filterMap_append, Nat.zero_add]

/-- The chord diagram of the word `w` on the middle strands of the left associator, which splits
`1(23)` and merges `(12)3`, the chord of the first letter lowest. -/
def leftWordDiagram (w : List (Fin 3)) : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 1 0),
      (End.leg 0 2, strandWord 0 w, End.leg 2 1), (End.leg 1 1, strandWord 2 w, End.leg 3 2),
      (End.leg 1 2, strandWord 1 w, End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate w.length ())

/-- The chord diagram of the word `w` on three strands that split as `(12)3` and merge in the
same way, the chord of the first letter lowest. -/
def pairWordDiagram (w : List (Fin 3)) : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, strandWord 2 w, End.leg 3 2), (End.leg 1 2, strandWord 0 w, End.leg 2 1),
      (End.leg 1 1, strandWord 1 w, End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate w.length ())

/-- The terms of the vertical composite, in the operations of chord diagrams: the left associator
with the word `v` is inserted above the right associator with the word `u`, and the two edges
between them are unzipped. -/
def verticalComposite (u v : List (Fin 3)) : List (ℤ × Diagram Unit) :=
  (ChordSpace.chordBinary (Sum.inl (Sum.inl (End.tangle 1)))
      (IsHorizontalSeries.wordDiagram u) (leftWordDiagram v)).flatMap fun t =>
    (ChordSpace.chordUnary (Sum.inr (End.leg 3 0)) t.2).flatMap
      (ChordSpace.chordUnary (Sum.inr (End.leg 2 0)) ·.2)

/-- The product of words is vertical composition: one chord on the right associator and one on
the left associator stacked on it give, after the two unzips between them, the diagram of the
product in which the lower chord is the left factor; for two different chords that is not the
diagram of the product in the other order. -/
theorem wordDiagram_stack : ∀ a b : Fin 3,
    (verticalComposite [a] [b]).length = 1 ∧
    ∀ t ∈ verticalComposite [a] [b], t.1 = 1 ∧ Relisted t.2 (pairWordDiagram [a, b]) ∧
      (a ≠ b → ¬ Relisted t.2 (pairWordDiagram [b, a])) := by
  decide +kernel

/-- The words below a letter: it puts its chord at the bottom of its two strands. -/
theorem strandWord_cons (k a : Fin 3) (w : List (Fin 3)) :
    strandWord k (a :: w) = strandWord k [a] ++ (strandWord k w).map (Mark.map Nat.succ) := by
  rw [show a :: w = [a] ++ w from rfl, strandWord_append]
  refine congrArg (fun f => strandWord k [a] ++ List.map (Mark.map f) (strandWord k w)) ?_
  exact funext fun n => Nat.add_comm 1 n

/-- The chord diagram of every word is a chord diagram on the skeleton of the right associator,
and that of every code a chord diagram on the skeleton of the noose. -/
theorem isOn_wordDiagram (w : List (Fin 3)) :
    ChordSpace.IsOn sKTG.rightAssociator.1 (IsHorizontalSeries.wordDiagram w) ∧
      ∀ u : List ℕ, (∀ a ∈ u, u.count a = 2) →
        ChordSpace.IsOn sKTG.noose.1 (IsNooseValue.codeDiagram u) := by
  have hlost : ∀ ms : List Mark, Mark.wen ∉ ms → ms.filter (fun x => x = Mark.wen) = [] :=
    fun ms h => List.filter_eq_nil_iff.2 fun z hz e => h (of_decide_eq_true e ▸ hz)
  have hwen : ∀ k, Mark.wen ∉ strandWord k w := fun k h => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 h
    split_ifs at ha <;> cases ha
  have hperm : ∀ w : List (Fin 3),
      (strandWord 2 w ++ strandWord 0 w ++ strandWord 1 w).Perm (SKTG.allMarks w.length) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact List.Perm.refl _
    | append_singleton u a ih =>
      simp only [strandWord_append, List.length_append, List.length_singleton, SKTG.allMarks_succ]
      rw [List.perm_iff_count] at ih ⊢
      intro z
      have := ih z
      have hs : ∀ a, (strandWord 2 [a] ++ strandWord 0 [a] ++ strandWord 1 [a]).Perm
          [Mark.over 0, Mark.under 0] := by decide
      have := ((hs a).map (Mark.map (u.length + ·))).count_eq z
      simp only [List.map_append, List.count_append, List.map_cons, List.map_nil] at this ⊢
      rename_i h
      simp only [List.count_append] at h
      change _ = List.count z [Mark.over (u.length + 0), Mark.under (u.length + 0)] at this
      rw [Nat.add_zero] at this
      omega
  have hends : (IsHorizontalSeries.wordDiagram []).strandEnds.Perm
      (IsHorizontalSeries.wordDiagram []).skeletonEnds := by decide
  refine ⟨ChordSKTGSanity.isOn_ofDiagram (d := IsHorizontalSeries.wordDiagram w)
    ⟨⟨hends, ?_⟩, rfl, ?_, Or.inr rfl⟩ isDiagram_associatorDiagram ?_, fun u hu => ?_⟩
  · have hm : (IsHorizontalSeries.wordDiagram w).marks =
        strandWord 2 w ++ strandWord 0 w ++ strandWord 1 w := by
      simp [IsHorizontalSeries.wordDiagram, Diagram.marks, Diagram.words, Diagram.mk,
        Diagram.strands, Diagram.loops]
    rw [List.filter_eq_self.2 fun z hz => ?_, hm, length_wordDiagram]
    · exact hperm w
    · rw [hm] at hz
      simp only [List.mem_append] at hz
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl
      exact hz.elim (fun h => h.elim (hwen 2) (hwen 0)) (hwen 1)
  · intro h
    simp [IsHorizontalSeries.wordDiagram, Diagram.marks, Diagram.words, Diagram.mk,
      Diagram.strands, Diagram.loops, hwen] at h
  · simp [IsHorizontalSeries.wordDiagram, SKTG.associatorDiagram, Diagram.skeleton, Diagram.mk,
      Diagram.strands, Diagram.loops,
      hlost _ (hwen 0), hlost _ (hwen 1), hlost _ (hwen 2)]
    rfl
  · have h1 : ChordRel.IsChordDiagram (IsNooseValue.codeDiagram u) :=
      LoopCode.isChordDiagram_loopDiag (LoopCode.firstMarks_perm hu)
    refine ChordSKTGSanity.isOn_ofDiagram h1 isDiagram_nooseDiagram ?_
    have h2 : (codeMarks u).filter (fun x => x = Mark.wen) = [] := hlost _ fun h => by
      have h3 := h1.2.2.1
      exact h3 (by simpa [IsNooseValue.codeDiagram, Diagram.marks, Diagram.words, Diagram.mk,
        Diagram.strands, Diagram.loops] using h)
    simp [IsNooseValue.codeDiagram, SKTG.nooseDiagram, Diagram.skeleton, Diagram.mk,
      Diagram.strands, Diagram.loops, h2]
    rfl

/-- The parenthesization fixes the strands and the order of a word. Below the first letter the
first two strands are one edge, split at the vertex `1`: a chord from this edge to the third
strand, moved past the vertex, is `t¹³` or `t²³` before the other letters. Above the last
letter the last two strands merge at the vertex `2`: a chord from their edge to the first
strand is `t¹²` or `t¹³` after the other letters. These are the VI relations at the two
vertices. -/
theorem wordDiagram_vi (w : List (Fin 3)) :
    ArrowRel.viTerms (IsHorizontalSeries.wordDiagram (1 :: w)) 1 (Mark.over 0) =
      [(1, Diagram.insertAt (End.leg 1 0) (Mark.over 0)
          ((IsHorizontalSeries.wordDiagram (1 :: w)).bindMarks
            fun e => if e = Mark.over 0 then [] else [e])),
        (-1, IsHorizontalSeries.wordDiagram (2 :: w)),
        (-1, IsHorizontalSeries.wordDiagram (1 :: w))] ∧
    ArrowRel.viTerms (IsHorizontalSeries.wordDiagram (w ++ [1])) 2 (Mark.under w.length) =
      [(-1, Diagram.insertAt (End.leg 2 0) (Mark.under w.length)
          ((IsHorizontalSeries.wordDiagram (w ++ [1])).bindMarks
            fun e => if e = Mark.under w.length then [] else [e])),
        (1, IsHorizontalSeries.wordDiagram (w ++ [0])),
        (1, IsHorizontalSeries.wordDiagram (w ++ [1]))] := by
  have hover : ∀ k, ∀ z ∈ (strandWord k w).map (Mark.map Nat.succ), z ≠ Mark.over 0 := by
    intro k z hz e
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    rcases y with (c | c) | _
    · exact Nat.succ_ne_zero c (SKTG.over_inj e)
    · exact SKTG.over_ne _ _ e.symm
    · cases e
  have hunder : ∀ k, ∀ z ∈ strandWord k w, z ≠ Mark.under w.length := by
    intro k z hz e
    subst e
    obtain ⟨a, ha, hv⟩ := List.mem_filterMap.1 hz
    have hlt : a.2 < w.length := by simpa using List.snd_lt_of_mem_zipIdx ha
    split_ifs at hv
    · exact SKTG.over_ne _ _ (Option.some.inj hv)
    · exact hlt.ne (SKTG.under_inj (Option.some.inj hv))
  have hid : ∀ (x : Mark) (l : List Mark), (∀ z ∈ l, z ≠ x) →
      (l.flatMap fun e => if e = x then [] else [e]) = l := fun x l hl => by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [List.flatMap_cons, if_neg (hl c List.mem_cons_self),
        ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
      rfl
  have s1 : ∀ k a, strandWord k (w ++ [a]) =
      strandWord k w ++ (strandWord k [a]).map (Mark.map (w.length + ·)) :=
    fun k a => strandWord_append k w [a]
  have g : ∀ k, strandWord k [(0 : Fin 3)] =
      if k = 0 then [Mark.over 0] else if k = 1 then [Mark.under 0] else [] := by decide
  have g' : ∀ k, strandWord k [(1 : Fin 3)] =
      if k = 0 then [Mark.over 0] else if k = 2 then [Mark.under 0] else [] := by decide
  have g'' : ∀ k, strandWord k [(2 : Fin 3)] =
      if k = 1 then [Mark.over 0] else if k = 2 then [Mark.under 0] else [] := by decide
  have ho : ∀ x l, ((IsHorizontalSeries.wordDiagram (1 :: x)).isOut (End.leg 1 l) =
      decide (l = 0)) ∧ ((IsHorizontalSeries.wordDiagram x).isOut (End.leg 2 l) =
      decide (l ≠ 0)) := fun x l => by fin_cases l <;> exact ⟨rfl, rfl⟩
  constructor <;>
    simp only [ArrowRel.viTerms, show List.finRange 3 = [(0 : Fin 3), 1, 2] from by decide,
      List.map_cons, List.map_nil, (ho _ _).1, (ho _ _).2] <;>
    simp [IsHorizontalSeries.wordDiagram, Diagram.insertAt, Diagram.bindMarks, Diagram.setStrands,
      Diagram.setLoops, Diagram.mk, Diagram.strands, Diagram.loops, Diagram.ends,
      Diagram.vertices, Diagram.caps, Diagram.chords, strandWord_cons, s1, g, g', g'', Mark.map,
      List.flatMap_append, hid _ _ (hover _), hid _ _ (hunder _), End.leg, SKTG.over_ne] <;>
    refine ⟨?_, ?_⟩ <;> rfl

/-- Modulo the relations a chord from the lower edge of the first two strands to the third
strand, below the other letters, is `t¹³ + t²³` before them, and a chord from the first strand
to the upper edge of the last two is `t¹² + t¹³` after them. -/
theorem of_lower_edge (w : List (Fin 3)) :
    ChordSpace.of K (Diagram.insertAt (End.leg 1 0) (Mark.over 0)
        ((IsHorizontalSeries.wordDiagram (1 :: w)).bindMarks
          fun e => if e = Mark.over 0 then [] else [e])) =
      ChordSpace.of K (IsHorizontalSeries.wordDiagram (1 :: w)) +
        ChordSpace.of K (IsHorizontalSeries.wordDiagram (2 :: w)) ∧
    ChordSpace.of K (Diagram.insertAt (End.leg 2 0) (Mark.under w.length)
        ((IsHorizontalSeries.wordDiagram (w ++ [1])).bindMarks
          fun e => if e = Mark.under w.length then [] else [e])) =
      ChordSpace.of K (IsHorizontalSeries.wordDiagram (w ++ [0])) +
        ChordSpace.of K (IsHorizontalSeries.wordDiagram (w ++ [1])) := by
  have h1 := (ChordRel.respects_cls K).vi _ 1 (Mark.over 0) trivial
    (isOn_wordDiagram (1 :: w)).1.1 (show 1 < 4 by decide)
    (by simp [IsHorizontalSeries.wordDiagram, Diagram.marks, Diagram.words, Diagram.mk,
      Diagram.strands, Diagram.loops, IsHorizontalSeries.strandWord])
  have h2 := (ChordRel.respects_cls K).vi _ 2 (Mark.under w.length) trivial
    (isOn_wordDiagram (w ++ [1])).1.1 (show 2 < 4 by decide)
    (by simp [IsHorizontalSeries.wordDiagram, Diagram.marks, Diagram.words, Diagram.mk,
      Diagram.strands, Diagram.loops, IsHorizontalSeries.strandWord, List.zipIdx_append])
  rw [(wordDiagram_vi w).1] at h1
  rw [(wordDiagram_vi w).2] at h2
  simp only [ChordRel.evalTerms_cons, ChordRel.evalTerms_nil, Int.cast_one, Int.cast_neg,
    one_smul, neg_smul, add_zero] at h1 h2
  constructor
  · rw [← sub_eq_zero, ← h1]
    show _ = ChordSpace.of K _ + (-ChordSpace.of K _ + -ChordSpace.of K _)
    abel
  · rw [← sub_eq_zero, ← neg_inj, neg_zero, ← h2]
    show _ = -ChordSpace.of K _ + (ChordSpace.of K _ + ChordSpace.of K _)
    abel

/-- A homomorphic expansion whose value on the right associator is the series `Φ` of
horizontal chords: the constant term of `Φ` is `1`. -/
theorem coeff_nil_of_isHorizontalSeries
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) {Φ : KV.Ass K (Fin 3)}
    (hΦ : IsHorizontalSeries K (Z _ sKTG.rightAssociator.2) Φ) :
    KV.Ass.coeff [] Φ = 1 := by
  have h0 := hΦ 0
  rw [(ChordSKTGSanity.expansion_generators_zero K hZ).2] at h0
  rw [Fintype.sum_unique] at h0
  change ChordSpace.of K associatorDiagram =
    KV.Ass.coeff [] Φ • ChordSpace.of K associatorDiagram at h0
  have h2 : (1 - KV.Ass.coeff [] Φ) • ChordSpace.of K (associatorDiagram : Diagram Unit) = 0 := by
    rw [sub_smul, one_smul, ← h0, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact (sub_eq_zero.1 h3).symm
  · exact absurd h3 (ChordSKTGSanity.of_skeleton_ne_zero K (by decide) rfl)

/-- The zero series is not the value of a homomorphic expansion on the right associator. -/
theorem not_isHorizontalSeries_zero
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) :
    ¬ IsHorizontalSeries K (Z _ sKTG.rightAssociator.2) 0 := by
  intro h
  have := coeff_nil_of_isHorizontalSeries K hZ h
  rw [map_zero] at this
  exact zero_ne_one this

/-- The element of `𝒜ᵘ` that is the diagram of the word `w` in degree `w.length` and zero in the
other degrees. -/
noncomputable def wordElement (w : List (Fin 3)) :
    ∀ m, ChordSpace K sKTG.rightAssociator.1 m :=
  fun m => ⟨if m = w.length then
      ChordSpace.of K (IsHorizontalSeries.wordDiagram w) else 0, by
    split_ifs with h
    · exact Submodule.subset_span
        ⟨_, (isOn_wordDiagram w).1, (length_wordDiagram w).trans h.symm, rfl⟩
    · exact Submodule.zero_mem _⟩

/-- The bare right associator is the series `1`, and a single horizontal chord is the series of
its letter; the bare associator is not the zero series. -/
theorem isHorizontalSeries_examples :
    IsHorizontalSeries K (wordElement K []) 1 ∧
      (∀ a : Fin 3, IsHorizontalSeries K (wordElement K [a]) (KV.Ass.gen a)) ∧
      ¬ IsHorizontalSeries K (wordElement K []) 0 := by
  refine ⟨fun m => ?_, fun a m => ?_, fun h => ?_⟩
  · rcases m with _ | m
    · rw [Fintype.sum_unique]
      simp [wordElement, KV.Ass.coeff_one]
    · rw [Finset.sum_eq_zero fun w _ => ?_]
      · simp [wordElement]
      · rw [KV.Ass.coeff_one, if_neg (by simp), zero_smul]
  · rcases m with _ | _ | m
    · rw [Fintype.sum_unique]
      simp [wordElement, KV.Ass.coeff_gen]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
      · simp [wordElement, KV.Ass.coeff_gen]
      · intro w _ hw
        rw [KV.Ass.coeff_gen, if_neg, zero_smul]
        intro e
        refine hw (funext fun i => ?_)
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa using e
      · intro e
        exact absurd (Finset.mem_univ _) e
    · rw [Finset.sum_eq_zero fun w _ => ?_]
      · simp [wordElement]
      · rw [KV.Ass.coeff_gen, if_neg (fun e => by simpa using congrArg List.length e), zero_smul]
  · refine ChordSKTGSanity.of_skeleton_ne_zero K
      (d := IsHorizontalSeries.wordDiagram []) (by decide) rfl ?_
    have h0 := h 0
    simpa [wordElement] using h0

/-- The right associator read as a foam, with the words `a`, `b`, `c` on its three strands. -/
def foamWords (a b c : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, c, End.leg 2 1), (End.leg 1 2, a, End.leg 3 2),
      (End.leg 1 1, b, End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate n ())

/-- The flow through the first strand of the right associator, read as a foam: the value `1` on
the edges below and above it and on it, and `0` on the other edges. -/
def firstFlow (ε : End) : ℤ × ℤ :=
  if ε ∈ [End.tangle 0, End.tangle 1, End.leg 3 0, End.leg 3 2] then (1, 1)
  else if ε ∈ [End.leg 0 0, End.leg 0 2, End.leg 1 0, End.leg 1 2] then (-1, 1) else (0, 0)

/-- The weight of the flow through the first strand, on an arrow diagram on the right associator: a
product over the arrow ends, `1` on the first strand and `0` on the two others. -/
theorem V_foamWords (a b c : List Mark) (n : ℕ) (h : (foamWords a b c n).Valid)
    (ha : wenCount a = 0) (hb : wenCount b = 0) (hc : wenCount c = 0) :
    ArrowFlow.V ((Int.castAddHom K).prodMap (Int.castAddHom K) ∘ firstFlow) (foamWords a b c n) =
      ArrowFlow.wordWt (1 : K) 1 a * ArrowFlow.wordWt 0 0 b * ArrowFlow.wordWt 0 0 c := by
  have t : ∀ v l, ArrowFlow.tau K (foamWords a b c n).vertices (End.leg v l) =
      if v = 0 ∨ v = 1 then -1 else 1 := fun v l => by
    rw [ArrowFlow.tau_leg]
    rcases v with _ | _ | _ | _ | v <;> simp [foamWords, Diagram.mk, Diagram.vertices]
  have f : ∀ p ∈ [(End.tangle 0, ((1 : ℤ), (1 : ℤ))), (End.leg 0 0, (-1, 1)),
      (End.leg 0 2, (-1, 1)), (End.leg 1 0, (-1, 1)), (End.leg 1 2, (-1, 1)), (End.leg 3 2, (1, 1)),
      (End.leg 3 0, (1, 1)), (End.tangle 1, (1, 1)), (End.leg 0 1, (0, 0)), (End.leg 2 1, (0, 0)),
      (End.leg 1 1, (0, 0)), (End.leg 2 2, (0, 0)), (End.leg 2 0, (0, 0)), (End.leg 3 1, (0, 0))],
      firstFlow p.1 = p.2 := by decide
  simp only [List.forall_mem_cons] at f
  unfold ArrowFlow.V
  rw [if_pos]
  · change ([ArrowFlow.wordWt _ _ [], ArrowFlow.wordWt _ _ [], ArrowFlow.wordWt _ _ c,
      ArrowFlow.wordWt _ _ a, ArrowFlow.wordWt _ _ b, ArrowFlow.wordWt _ _ [],
      ArrowFlow.wordWt _ _ []] : List K).prod = _
    simp only [List.prod_cons, List.prod_nil, ArrowFlow.wordWt_nil, Function.comp_apply, f, t,
      AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero]
    simp [mul_comm, mul_left_comm]
  · refine ⟨h, rfl, rfl, fun v hv => ?_, ?_⟩
    · have key : ∀ v < 4, ∑ l : Fin 3, (if End.leg v l ∈ [End.leg 0 0, End.leg 1 0, End.leg 2 1,
          End.leg 3 2, End.leg 2 2, End.leg 3 1, End.tangle 1] then (1 : ℤ) else -1) •
            firstFlow (End.leg v l) = 0 := by decide
      have k1 := congrArg ((Int.castAddHom K).prodMap (Int.castAddHom K)) (key v hv)
      rw [map_sum, map_zero] at k1
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) k1
      rw [map_zsmul]
      change (if End.leg v l ∈ [End.leg 0 0, End.leg 1 0, End.leg 2 1,
          End.leg 3 2, End.leg 2 2, End.leg 3 1, End.tangle 1] then (1 : K) else -1) • _ = _
      split_ifs <;> simp
    · change ∀ s ∈ [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
        (End.leg 0 1, c, End.leg 2 1), (End.leg 1 2, a, End.leg 3 2),
        (End.leg 1 1, b, End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
        (End.leg 3 0, [], End.tangle 1)], _
      simp only [List.forall_mem_cons, ArrowFlow.chi, t, ha, hb, hc, pow_zero, Function.comp_apply,
        f, AddMonoidHom.coe_prodMap, Prod.map_apply, ArrowFlow.tau_tangle]
      simp [wenCount]

/-- The right associator with one chord, both ends of which lie on the first of the three
strands. -/
def selfChord : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [], End.leg 2 2), (End.leg 1 2, [Mark.over 0, Mark.under 0], End.leg 3 1),
      (End.leg 1 1, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
      (End.leg 3 0, [], End.tangle 1)] [] [()]

/-- Over a field in which `2 ≠ 0` there is a linear functional on `𝒜ᵘ` that does not vanish on the
chord with both ends on the first strand of the right associator and vanishes on the three
horizontal chords. -/
theorem exists_functional_selfChord (h2 : (2 : K) ≠ 0) : ∃ L : ChordSpace.Raw K →ₗ[K] K,
    L (ChordSpace.of K selfChord) ≠ 0 ∧
      ∀ i : Fin 3, L (ChordSpace.of K (IsHorizontalSeries.wordDiagram [i])) = 0 := by
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight h2 true
    ((Int.castAddHom K).prodMap (Int.castAddHom K) ∘ firstFlow)
    (ArrowFlow.cls K (foamWords [Mark.over 0, Mark.under 0] [] [] 1))
  have hker : ChordRel K ≤ LinearMap.ker (φ ∘ₗ ArrowSpace.mk K true ∘ₗ alphaLin K) :=
    fun r hr => by simp [mk_alphaLin_relation K hr]
  have val : ∀ (d : ChordRel.Diag) (a b c a' b' c' : List Mark), d.1.chords.length = 1 →
      (toFoam d.1).mapMarks (flipMark ∅) = foamWords a b c 1 →
      (toFoam d.1).mapMarks (flipMark {0}) = foamWords a' b' c' 1 →
      (foamWords a b c 1).Valid → (foamWords a' b' c' 1).Valid →
      (∀ w ∈ [a, b, c, a', b', c'], wenCount w = 0) →
      (ChordRel K).liftQ _ hker (ChordSpace.of K d.1) =
        ArrowFlow.wordWt (1 : K) 1 a * ArrowFlow.wordWt 0 0 b * ArrowFlow.wordWt 0 0 c +
          ArrowFlow.wordWt (1 : K) 1 a' * ArrowFlow.wordWt 0 0 b' * ArrowFlow.wordWt 0 0 c' := by
    intro d a b c a' b' c' hn h1 h2 v v' hw
    simp only [List.forall_mem_cons] at hw
    have e : ChordSpace.of K d.1 = ChordSpace.mk K (Finsupp.single d 1) :=
      congrArg _ (ChordRel.chordSum_singleton d)
    rw [e]
    change φ (ArrowSpace.mk K true (alphaLin K (Finsupp.single d 1))) = _
    have c1 : ∀ a b c : List Mark, wenCount a = 0 → wenCount b = 0 → wenCount c = 0 →
        ArrowFlow.cls K (foamWords a b c 1) =
          ArrowFlow.cls K (foamWords [Mark.over 0, Mark.under 0] [] [] 1) := by
      intro a b c ha hb hc
      simp only [ArrowFlow.cls, foamWords, Diagram.mk, Diagram.strands, List.map_cons,
        ArrowFlow.key, ArrowFlow.chi, ha, hb, hc]
      rfl
    rw [alphaLin_single, hn, show (Finset.range 1).powerset = {∅, {0}} from by decide,
      Finset.sum_pair (by decide), h1, h2, map_add, map_add]
    refine congrArg₂ (· + ·) ((hφ _).trans ?_) ((hφ _).trans ?_)
    · rw [if_pos (c1 _ _ _ hw.1 hw.2.1 hw.2.2.1), V_foamWords K _ _ _ _ v hw.1 hw.2.1 hw.2.2.1]
    · rw [if_pos (c1 _ _ _ hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1),
        V_foamWords K _ _ _ _ v' hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1]
  refine ⟨(ChordRel K).liftQ _ hker, ?_, fun i => ?_⟩
  · rw [val ⟨selfChord, by decide⟩ [Mark.over 0, Mark.under 0] [] [] [Mark.under 0, Mark.over 0] []
      [] rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa [one_add_one_eq_two] using h2
  · fin_cases i
    · refine (val ⟨IsHorizontalSeries.wordDiagram [0], by decide⟩ [Mark.over 0] [Mark.under 0] []
        [Mark.under 0] [Mark.over 0] [] rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ?_
      simp
    · refine (val ⟨IsHorizontalSeries.wordDiagram [1], by decide⟩ [Mark.over 0] [] [Mark.under 0]
        [Mark.under 0] [] [Mark.over 0] rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ?_
      simp
    · refine (val ⟨IsHorizontalSeries.wordDiagram [2], by decide⟩ [] [Mark.over 0] [Mark.under 0]
        [] [Mark.under 0] [Mark.over 0] rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ?_
      simp

/-- Not every element on the right associator consists of horizontal chords: a chord with both ends
on one strand is no series in `t¹²`, `t¹³`, `t²³`. -/
theorem exists_forall_not_isHorizontalSeries (h2 : (2 : K) ≠ 0) :
    ∃ a : ∀ m, ChordSpace K sKTG.rightAssociator.1 m, ∀ Φ, ¬ IsHorizontalSeries K a Φ := by
  obtain ⟨L, hL, h0⟩ := exists_functional_selfChord K h2
  refine ⟨fun m => ⟨if m = 1 then ChordSpace.of K selfChord else 0, ?_⟩, fun Φ h => hL ?_⟩
  · split_ifs with h
    · exact Submodule.subset_span ⟨selfChord, ⟨by decide, (isOn_wordDiagram []).1.2⟩, h.symm, rfl⟩
    · exact Submodule.zero_mem _
  · have h1 := congrArg L (h 1)
    rw [map_sum] at h1
    refine h1.trans (Finset.sum_eq_zero fun w _ => ?_)
    rw [map_smul, List.ofFn_succ, List.ofFn_zero, h0, smul_zero]

/-- The marks of a Gauss code on the loop of the noose, and the chord diagrams on the noose:
the empty code gives the skeleton, the code of one chord gives the chord with both ends on
the loop, and the chords are numbered in the order of their last ends. -/
theorem codeDiagram_values :
    codeMarks [0, 0] = [Mark.over 0, Mark.under 0] ∧
    codeMarks [0, 1, 0, 1] = [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] ∧
    codeMarks [5, 7, 7, 5] = [Mark.over 1, Mark.over 0, Mark.under 0, Mark.under 1] ∧
    IsNooseValue.codeDiagram [] = nooseDiagram ∧
    IsNooseValue.codeDiagram [0, 0] = Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0),
      (End.leg 0 1, [Mark.over 0, Mark.under 0], End.leg 0 2)] [] [()] ∧
    (∀ w ∈ [[0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [3, 3, 2, 2], [0, 1, 2, 0, 1, 2]],
      (IsNooseValue.codeDiagram w).Valid ∧
        ((IsNooseValue.codeDiagram w).skeleton : Diagram Bool) = nooseDiagram ∧
        2 * (IsNooseValue.codeDiagram w).chords.length = w.length) := by
  decide

variable [CharZero K]

/-- The class of the chord diagram `Θ` with one chord is not zero: its image among the closed
Jacobi diagrams is the circle with one chord. -/
theorem theta_ne_zero : ChordDiagram.Space.of K ChordDiagram.theta ≠ 0 := by
  intro h
  have h1 := Jacobi.ofChordSpace_of_theta K
  rw [show ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide)) =
    ChordDiagram.Space.of K ChordDiagram.theta from rfl, h, map_zero] at h1
  exact Jacobi.TangleSpace.of_ne_zero_of_card_eq_zero K _ Jacobi.SmallDiagram.strut rfl h1.symm

/-- The terms of the series `exp (z Θ)`: the term of degree `d` is `z ^ d / d! • Θ ^ d`. -/
theorem expChord_apply (z : K) (d : ℕ) :
    (expChord K z d : ChordDiagram.Space K 1) =
      (z ^ d / (d.factorial : K)) • ChordDiagram.Space.of K ChordDiagram.theta ^ d := by
  have h1 : (expChord K z d : ChordDiagram.Space K 1) =
      GradedCompletion.component (ChordDiagram.Space.degree K 1) d (ChordDiagram.expTheta K z) := by
    rw [← ChordDiagram.Space.Completed.component_equivGradedCompletion, expChord,
      AlgEquiv.apply_symm_apply]
  have h2 := GradedCompletion.component_exp_ofHomogeneous_one
    (𝒜 := ChordDiagram.Space.degree K 1) ⟨z • ChordDiagram.Space.of K ChordDiagram.theta,
      Submodule.smul_mem _ z (ChordDiagram.Space.of_mem_degree K ChordDiagram.theta)⟩ d
  rw [h1]
  refine h2.trans ?_
  rw [smul_pow, smul_smul, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]



/-- The first terms of the series `exp (z Θ)`: the diagram without chords, `z Θ` and
`z² / 2 • Θ²`. -/
theorem expChord_values (z : K) :
    (expChord K z 0 : ChordDiagram.Space K 1) = 1 ∧
    (expChord K z 1 : ChordDiagram.Space K 1) = z • ChordDiagram.Space.of K ChordDiagram.theta ∧
    (expChord K z 2 : ChordDiagram.Space K 1) =
      (z ^ 2 / 2) • ChordDiagram.Space.of K ChordDiagram.theta ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [expChord_apply] <;> simp [Nat.factorial]

/-- In a Gauss code on a circle every chord is named twice: the word has twice as many
letters as the diagram has chords, and as many different letters as it has chords. -/
theorem length_code {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) :
    (w 0).length = 2 * (ChordDiagram.OnCircles.mk w hw).order ∧
      (w 0).dedup.length = (ChordDiagram.OnCircles.mk w hw).order := by
  have hc : ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
    have := hw 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hl : (w 0).length = 2 * (w 0).dedup.length := by
    rw [← List.sum_map_count_dedup_eq_length (w 0)]
    have h : (w 0).dedup.map (fun x => (w 0).count x) = (w 0).dedup.map fun _ => 2 :=
      List.map_congr_left fun a ha => hc a (List.mem_dedup.mp ha)
    rw [h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have ho : (ChordDiagram.OnCircles.mk w hw).order = (w 0).length / 2 := by
    rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one]
  constructor <;> omega

/-- The Gauss code of a diagram with one chord names the chord twice, and the diagram on the
noose is the chord with both ends on the loop. -/
theorem codeDiagram_of_order_one {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w)
    (h : (ChordDiagram.OnCircles.mk w hw).order = 1) :
    IsNooseValue.codeDiagram (w 0) = IsNooseValue.codeDiagram [0, 0] := by
  have hl := (length_code hw).1
  rw [h] at hl
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hl
  have hc := hw 0 a (by rw [hab]; exact List.mem_cons_self)
  rw [Fin.sum_univ_one, hab] at hc
  have hba : b = a := by
    by_contra hne
    simp [hne] at hc
  rw [hab, hba]
  simp [IsNooseValue.codeDiagram, IsNooseValue.codeMarks, List.zipIdx, List.idxOf_cons]


/-- The addition formula `exp ((a + b) Θ) = exp (a Θ) exp (b Θ)`, and `exp (0 Θ) = 1`. -/
theorem expChord_add (a b : K) :
    expChord K (a + b) = expChord K a * expChord K b ∧ expChord K 0 = 1 := by
  unfold expChord
  rw [ChordDiagram.ExpThetaSanity.expTheta_add, map_mul,
    ChordDiagram.ExpThetaSanity.expTheta_zero, map_one]
  exact ⟨rfl, rfl⟩

/-- The series `e^{-c/4} ν^{1/2}` for two series `ν`. For `ν = e^{c/2}` it is the diagram
without chords, and for `ν = 1` it is `e^{-c/4}`; the diagram without chords is not
`e^{-c/4} ν^{1/2}` for `ν = 1`. -/
theorem isRoot_examples :
    IsRoot K (expChord K (1 / 2)) 1 ∧ IsRoot K 1 (expChord K (-(1 / 4))) ∧ ¬ IsRoot K 1 1 := by
  have h1 : ((1 : ChordDiagram.Space.Completed K 1) 0 : ChordDiagram.Space K 1) = 1 := by
    rw [ChordDiagram.Space.Completed.one_apply, if_pos rfl]
  refine ⟨⟨h1, by rw [mul_one, one_mul]⟩, ⟨(expChord_values K _).1, ?_⟩, ?_⟩
  · rw [← (expChord_add K _ _).1, ← (expChord_add K _ _).1,
      show (-(1 / 4) + -(1 / 4) + 1 / 2 : K) = 0 by ring, (expChord_add K 0 0).2]
  · rintro ⟨-, h⟩
    rw [mul_one, one_mul] at h
    have h2 := congrArg (fun x : ChordDiagram.Space.Completed K 1 =>
      (x 1 : ChordDiagram.Space K 1)) h
    simp only [(expChord_values K (1 / 2)).2.1, ChordDiagram.Space.Completed.one_apply] at h2
    rw [if_neg one_ne_zero] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact theta_ne_zero K h3

/-- The term of degree one of `n = e^{-c/4} ν^{1/2}`: half the term of degree one of `ν`,
minus a quarter of the diagram with one chord. -/
theorem isRoot_degree_one {ν n : ChordDiagram.Space.Completed K 1} (h : IsRoot K ν n) :
    (n 1 : ChordDiagram.Space K 1) =
      (1 / 2 : K) • (ν 1 : ChordDiagram.Space K 1) -
        (1 / 4 : K) • ChordDiagram.Space.of K ChordDiagram.theta := by
  obtain ⟨h0, hν⟩ := h
  have e0 : Finset.HasAntidiagonal.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have e1 : Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  have hnn0 : ((n * n) 0 : ChordDiagram.Space K 1) = 1 := by
    rw [ChordDiagram.Space.Completed.mul_apply, e0, Finset.sum_singleton]
    dsimp only
    rw [h0, mul_one]
  have hnn1 : ((n * n) 1 : ChordDiagram.Space K 1) =
      (n 1 : ChordDiagram.Space K 1) + n 1 := by
    rw [ChordDiagram.Space.Completed.mul_apply, e1, Finset.sum_pair (by decide)]
    dsimp only
    rw [h0, one_mul, mul_one]
  have hL : ((n * n * expChord K (1 / 2)) 1 : ChordDiagram.Space K 1) =
      (1 / 2 : K) • ChordDiagram.Space.of K ChordDiagram.theta +
        ((n 1 : ChordDiagram.Space K 1) + n 1) := by
    rw [ChordDiagram.Space.Completed.mul_apply, e1, Finset.sum_pair (by decide)]
    dsimp only
    rw [hnn0, hnn1, (expChord_values K _).1, (expChord_values K _).2.1, one_mul, mul_one]
  rw [hν] at hL
  rw [hL, smul_add, smul_add, smul_smul, ← add_smul]
  have e : ((1 / 2 : K) * (1 / 2)) = 1 / 4 := by norm_num
  have e' : ((1 / 2 : K) + 1 / 2) = 1 := by norm_num
  rw [e, e', one_smul, add_sub_cancel_left]


/-- The series `e^{-c/4} ν^{1/2}` is unique: two series that begin with the diagram without
chords and have the same square are equal. -/
theorem isRoot_unique {ν n n' : ChordDiagram.Space.Completed K 1} (h : IsRoot K ν n)
    (h' : IsRoot K ν n') : n = n' := by
  obtain ⟨h0, hν⟩ := h
  obtain ⟨h0', hν'⟩ := h'
  have hE : IsUnit (expChord K (1 / 2)) :=
    ChordDiagram.Space.Completed.isUnit_of_apply_zero _ (expChord_values K _).1
  have hsq : n * n = n' * n' := hE.mul_right_cancel (hν.trans hν'.symm)
  have hx : IsUnit ((1 / 2 : K) • (n + n')) := by
    refine ChordDiagram.Space.Completed.isUnit_of_apply_zero _ ?_
    change (1 / 2 : K) • ((n 0 : ChordDiagram.Space K 1) + n' 0) = 1
    rw [h0, h0', ← two_smul K (1 : ChordDiagram.Space K 1), smul_smul]
    norm_num
  have hz : (n - n') * ((1 / 2 : K) • (n + n')) = 0 := by
    rw [mul_smul_comm, show (n - n') * (n + n') = n * n - n' * n' by ring, hsq, sub_self,
      smul_zero]
  exact sub_eq_zero.mp (hx.mul_left_eq_zero.mp hz)

/-- The invariant `ν` of the unknot over `K` exists and is unique: it does not depend on the
rational combinations that are chosen for the terms of the Kontsevich integral. -/
theorem unknotInvariant_existsUnique :
    ∃! ν : ChordDiagram.Space.Completed K 1, IsUnknotInvariant K ν :=
  Kontsevich.RationalHump.existsUnique

/-- The first terms of the invariant of the unknot: the diagram without chords, no term of
degree one, and `1/24` times the two side by side chords minus the two crossing chords. -/
theorem unknotInvariant_values {ν : ChordDiagram.Space.Completed K 1}
    (h : IsUnknotInvariant K ν) :
    (ν 0 : ChordDiagram.Space K 1) = 1 ∧ (ν 1 : ChordDiagram.Space K 1) = 0 ∧
      (ν 2 : ChordDiagram.Space K 1) = (1 / 24 : K) •
        (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide)) -
          ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :=
  ⟨Kontsevich.RationalHump.apply_zero h, Kontsevich.RationalHump.apply_one h,
    Kontsevich.RationalHump.apply_two h⟩

/-- Over the complex numbers the image of the invariant of the unknot among the closed Jacobi
diagrams is `χ(Ω)`, the symmetrization of the wheels element. -/
theorem unknotInvariant_wheels {ν : ChordDiagram.Space.Completed ℂ 1}
    (h : IsUnknotInvariant ℂ ν) :
    Jacobi.ofCompletedChordSpace ℂ ν =
      Jacobi.completedSymmetrization ℂ (Jacobi.wheelsElement ℂ) :=
  Kontsevich.RationalHump.ofCompletedChordSpace_eq h

/-- The value of the balloon: for `n = e^{-c/4} ν^{1/2}` the series `b = n e^{c/2}` is
`e^{c/4} ν^{1/2}`, so `b² e^{-c/2} = ν`, and the product `n b` is `ν`. -/
theorem isRoot_balloon {ν n : ChordDiagram.Space.Completed K 1} (h : IsRoot K ν n) :
    n * (n * expChord K (1 / 2)) = ν ∧
      n * expChord K (1 / 2) * (n * expChord K (1 / 2)) * expChord K (-(1 / 2)) = ν ∧
      ((n * expChord K (1 / 2)) 0 : ChordDiagram.Space K 1) = 1 := by
  have e : expChord K (1 / 2) * expChord K (-(1 / 2)) = 1 := by
    rw [← (expChord_add K _ _).1, add_neg_cancel, (expChord_add K 0 0).2]
  refine ⟨by rw [← mul_assoc]; exact h.2, ?_, ?_⟩
  · calc n * expChord K (1 / 2) * (n * expChord K (1 / 2)) * expChord K (-(1 / 2))
        = n * n * expChord K (1 / 2) * (expChord K (1 / 2) * expChord K (-(1 / 2))) := by ring
      _ = ν := by rw [e, mul_one, h.2]
  · rw [ChordDiagram.Space.Completed.mul_apply]
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    rw [h.1, (expChord_values K _).1, one_mul]

/-- A series that begins with the diagram without chords has a series `e^{-c/4} ν^{1/2}`:
the exponential of half the logarithm of `ν e^{-c/2}`. -/
theorem isRoot_exists {ν : ChordDiagram.Space.Completed K 1}
    (h : (ν 0 : ChordDiagram.Space K 1) = 1) : ∃ n, IsRoot K ν n := by
  let e := ChordDiagram.Space.Completed.equivGradedCompletion (R := K)
  let g := e (ν * expChord K (-(1 / 2)))
  let l := (1 / 2 : K) • GradedCompletion.log g
  have hl : GradedCompletion.component (ChordDiagram.Space.degree K 1) 0 l = 0 := by
    rw [map_smul, GradedCompletion.component_zero_log, smul_zero]
  have hg : GradedCompletion.component (ChordDiagram.Space.degree K 1) 0 g = 1 := by
    rw [ChordDiagram.Space.Completed.component_equivGradedCompletion,
      ChordDiagram.Space.Completed.mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    rw [h, (expChord_values K _).1, one_mul]
  refine ⟨e.symm (GradedCompletion.exp l), ?_, ?_⟩
  · rw [← ChordDiagram.Space.Completed.component_equivGradedCompletion, AlgEquiv.apply_symm_apply,
      GradedCompletion.component_zero_exp]
  · have h2 : l + l = GradedCompletion.log g := by
      rw [← add_smul, show (1 / 2 + 1 / 2 : K) = 1 by norm_num, one_smul]
    rw [← map_mul, ← GradedCompletion.exp_add hl hl (Commute.refl l), h2,
      GradedCompletion.exp_log hg, AlgEquiv.symm_apply_apply, mul_assoc,
      ← (expChord_add K _ _).1, neg_add_cancel, (expChord_add K 0 0).2, mul_one]

/-- A family with the value `e^{-c/4} ν^{1/2}` on the noose has, in degree zero, the class of
the skeleton of the noose without chords as its value on the noose: the series begins with
the diagram without chords. -/
theorem noose_degree_zero {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hn : IsNooseValue K Z) :
    (Z sKTG.noose.1 sKTG.noose.2 0).1 = ChordSpace.of K nooseDiagram := by
  obtain ⟨ν, n, -, ⟨h0, -⟩, hterm⟩ := hn
  obtain ⟨c, hsupp, hn0, hZ⟩ := hterm 0
  let e : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} :=
    ⟨fun _ => [], ChordDiagram.isCode_empty⟩
  have hsub : c.support ⊆ {e} := by
    intro w hw
    rw [Finset.mem_singleton]
    refine Subtype.ext (funext fun i => ?_)
    have hi : i = 0 := Subsingleton.elim i 0
    have hl := (length_code w.2).1
    rw [hsupp w hw] at hl
    rw [hi]
    exact List.eq_nil_of_length_eq_zero hl
  have hc : c = Finsupp.single e (c e) := by
    refine Finsupp.ext fun w => ?_
    by_cases hw : w = e
    · rw [hw, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hw]
      by_contra h
      exact hw (Finset.mem_singleton.1 (hsub (Finsupp.mem_support_iff.2 h)))
  have hce : c e = 1 := by
    have key := congrArg (fun f : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} →₀ K =>
      f.sum fun w a => a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) hc
    have key2 : (Finsupp.single e (c e)).sum (fun w a =>
        a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) =
        c e • (1 : ChordDiagram.Space K 1) :=
      Finsupp.sum_single_index (zero_smul K _)
    have hn1 : (1 : ChordDiagram.Space K 1) = c e • (1 : ChordDiagram.Space K 1) :=
      h0.symm.trans (hn0.trans (key.trans key2))
    have h2 : (1 - c e) • (1 : ChordDiagram.Space K 1) = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.2 hn1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (sub_eq_zero.1 h3).symm
    · exact absurd h3 (ChordDiagram.Space.of_empty_ne_zero K)
  rw [hZ, hc, hce, Finsupp.sum_single_index (by simp), one_smul]
  rfl

/-- A family with the value `e^{-c/4} ν^{1/2}` on the noose has, in degree one, the value
`-1/4` times the chord with both ends on the loop of the noose: the invariant `ν` of the
unknot has no term of degree one, so this is the term of degree one of `e^{-c/4}`. -/
theorem noose_degree_one {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hn : IsNooseValue K Z) :
    (Z sKTG.noose.1 sKTG.noose.2 1).1 =
      -(1 / 4 : K) • ChordSpace.of K (IsNooseValue.codeDiagram [0, 0]) := by
  obtain ⟨ν, n, hν, hroot, hterm⟩ := hn
  have hn1 : (n 1 : ChordDiagram.Space K 1) =
      -(1 / 4 : K) • ChordDiagram.Space.of K ChordDiagram.theta := by
    rw [isRoot_degree_one K hroot, Kontsevich.RationalHump.apply_one hν, smul_zero, zero_sub,
      neg_smul]
  obtain ⟨c, hsupp, hnc, hZ⟩ := hterm 1
  have h1 : (c.sum fun w a => a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) =
      (c.sum fun _ a => a) • ChordDiagram.Space.of K ChordDiagram.theta := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(ChordDiagram.OnCircles.order_eq_one_iff _).1 (hsupp w hw)]
    rfl
  have h2 : (c.sum fun w a => a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0))) =
      (c.sum fun _ a => a) • ChordSpace.of K (IsNooseValue.codeDiagram [0, 0]) := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [codeDiagram_of_order_one w.2 (hsupp w hw)]
  have hs : (c.sum fun _ a => a) = -(1 / 4 : K) := by
    have h3 : ((c.sum fun _ a => a) + 1 / 4) • ChordDiagram.Space.of K ChordDiagram.theta = 0 := by
      rw [add_smul, ← h1, ← hnc, hn1, neg_smul, neg_add_cancel]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linear_combination h4
    · exact absurd h4 (theta_ne_zero K)
  rw [hZ, h2, hs]

omit [CharZero K] in
/-- A chord diagram on a circle may be cut open at any point: rotating a Gauss code does not
change the class of its diagram on the noose. And two combinations of codes that are equal as
combinations of chord diagrams on a circle modulo 4T give one class on the noose. -/
theorem codeDiagram_respects :
    (∀ (w : Fin 1 → List ℕ), ChordDiagram.IsCode w → ∀ r : ℕ,
      ChordSpace.of K (IsNooseValue.codeDiagram ((w 0).rotate r)) =
        ChordSpace.of K (IsNooseValue.codeDiagram (w 0))) ∧
    ∀ c c' : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} →₀ K,
      c.sum (fun w a => a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) =
        c'.sum (fun w a => a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) →
      c.sum (fun w a => a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0))) =
        c'.sum (fun w a => a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0))) := by
  obtain ⟨L, hL⟩ := LoopCode.exists_linearMap K
  have hL' : ∀ w : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w},
      L (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) =
        ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)) := fun w => hL w.1 w.2
  refine ⟨fun w hw r => ?_, fun c c' h => ?_⟩
  · have hr : ChordDiagram.IsCode fun c => (w c).rotate r := hw.rotate fun _ => r
    rw [← hL' ⟨w, hw⟩, ← hL' ⟨_, hr⟩]
    refine congrArg (fun D => L (ChordDiagram.Space.of K D))
      ((ChordDiagram.OnCircles.mk_eq_mk_iff hw hr).2 ⟨fun _ => r, id, ?_, fun c => ?_⟩)
    · exact fun a _ b _ e => e
    · exact (List.map_id _).symm
  · have := congrArg L h
    simpa only [map_finsuppSum, map_smul, hL'] using this

/-- The value on the noose is determined: two families with the value `e^{-c/4} ν^{1/2}` agree
on the noose in every degree, whatever combinations of codes represent the series. -/
theorem nooseValue_unique
    {Z Z' : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (h : IsNooseValue K Z) (h' : IsNooseValue K Z') (m : ℕ) :
    Z sKTG.noose.1 sKTG.noose.2 m = Z' sKTG.noose.1 sKTG.noose.2 m := by
  obtain ⟨ν, n, hν, hn, ht⟩ := h
  obtain ⟨ν', n', hν', hn', ht'⟩ := h'
  obtain rfl := (unknotInvariant_existsUnique K).unique hν hν'
  obtain rfl := isRoot_unique K hn hn'
  obtain ⟨c, -, h1, h2⟩ := ht m
  obtain ⟨c', -, h1', h2'⟩ := ht' m
  refine Subtype.ext ?_
  rw [h2, h2']
  exact (codeDiagram_respects K).2 c c' (h1.symm.trans h1')

/-- Families with the value `e^{-c/4} ν^{1/2}` on the noose exist: the value is a combination
of chord diagrams on the skeleton of the noose in every degree. -/
theorem isNooseValue_exists :
    ∃ Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m, IsNooseValue K Z := by
  classical
  obtain ⟨ν, hν, -⟩ := unknotInvariant_existsUnique K
  obtain ⟨n, hn⟩ := isRoot_exists K (unknotInvariant_values K hν).1
  have hc : ∀ m, ∃ c : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} →₀ K,
      (∀ w ∈ c.support, (ChordDiagram.OnCircles.mk w.1 w.2).order = m) ∧
        (n m : ChordDiagram.Space K 1) = c.sum fun w a =>
          a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2) := by
    intro m
    obtain ⟨l, hl, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 (n m).2
    let code : ChordDiagram.OnCircles 1 → {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} :=
      fun D => ⟨(ChordDiagram.OnCircles.exists_mk D).choose,
        (ChordDiagram.OnCircles.exists_mk D).choose_spec.choose⟩
    have hcode : ∀ D, ChordDiagram.OnCircles.mk (code D).1 (code D).2 = D := fun D =>
      (ChordDiagram.OnCircles.exists_mk D).choose_spec.choose_spec.symm
    refine ⟨l.mapDomain code, fun w hw => ?_, ?_⟩
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
      rw [hcode]
      exact hl hD
    · have e := Finsupp.linearCombination_mapDomain (R := K)
        (v' := fun w : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} =>
          ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) (f := code) l
      simp only [Function.comp_def, hcode] at e
      rw [Finsupp.linearCombination_apply] at e
      exact hl'.symm.trans e.symm
  choose c hsupp hsum using hc
  let v : ℕ → ChordSpace.Raw K := fun m =>
    (c m).sum fun w a => a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0))
  have hmem : ∀ m, v m ∈ ChordSpace K sKTG.noose.1 m := fun m =>
    Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (isOn_wordDiagram []).2 (w.1 0) (fun a ha => by
          have := w.2 0 a ha
          rwa [Fin.sum_univ_one] at this),
        by
          have := (length_code w.2).2
          rw [hsupp m w hw] at this
          simpa [IsNooseValue.codeDiagram, Diagram.chords, Diagram.mk] using this, rfl⟩)
  refine ⟨fun α _ m => ⟨if α = sKTG.noose.1 then v m else 0, ?_⟩,
    ν, n, hν, hn, fun m => ⟨c m, hsupp m, hsum m, if_pos rfl⟩⟩
  split_ifs with hα
  · exact hα ▸ hmem m
  · exact Submodule.zero_mem _

/-- The family that vanishes everywhere does not have the value `e^{-c/4} ν^{1/2}` on the
noose. -/
theorem not_isNooseValue_zero : ¬ IsNooseValue K (fun _ _ _ => 0) := by
  intro h
  have h0 := noose_degree_zero K h
  exact ChordSKTGSanity.of_skeleton_ne_zero K (by decide) rfl h0.symm

end Values

/-! ### The twist equation and the associator equation -/

section Equations

open KV KV.Ass

variable {K : Type*} [Field K]

/-- The associator equation says that the series `Φ`, evaluated at the derivations of the
infinitesimal braids, is the operator `Φ_G = (G^{12,3})⁻¹ (G^{1,2})⁻¹ G^{2,3} G^{1,23}` of
Alekseev and Torossian for `G = F^{2,1}`, the automorphism `F` with its two strands
exchanged. -/
theorem isAssociatorSolution_iff [CharZero K] {Φ : KV.Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) (u : KV.tder K 2) :
    IsAssociatorSolution Φ u ↔
      KV.Ass.opEval Φ ![KV.tupleDer (KV.infBraid K 3 0 1), KV.tupleDer (KV.infBraid K 3 0 2),
        KV.tupleDer (KV.infBraid K 3 1 2)] =
      KV.pentagonSolution (KV.ins ![some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) := by
  rw [hA.isAssociatorSolution_iff]
  unfold KV.pentagonSolution
  rw [KV.ins_ins, KV.ins_ins, KV.ins_ins, KV.ins_ins]
  have e1 : (fun i => ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) i).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 1, some 0] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) i).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, none] := by
    funext i; fin_cases i <;> rfl
  have e3 : (fun i => ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) i).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![none, some 1, some 0] := by
    funext i; fin_cases i <;> rfl
  have e4 : (fun i => ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) i).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, some 0] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3, e4]

/-- The coefficient of `x_i x_j` in the value `[x_i, a_i]` on `x_i` of the tangential
derivation of a tuple `a` is the coefficient of `x_j` in `a_i`, for `i ≠ j`. -/
theorem coeff_tupleDer_gen {n : ℕ} (a : Fin n → KV.Ass K (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    KV.Ass.coeff [i, j] (KV.tupleDer a (KV.Ass.gen i)) = KV.Ass.coeff [j] (a i) := by
  rw [KV.tupleDer_gen, map_sub, KV.Ass.coeff_mul, KV.Ass.coeff_mul]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, List.take, List.drop, KV.Ass.coeff_gen]
  simp [hij.symm]

/-- With the trivial automorphism `F = 1` the right side of the associator equation is the
identity. -/
theorem opEval_eq_one_of_isAssociatorSolution_zero [CharZero K] {Φ : KV.Ass K (Fin 3)}
    (h : IsAssociatorSolution Φ (0 : KV.tder K 2)) :
    KV.Ass.opEval Φ ![KV.tupleDer (KV.infBraid K 3 0 1), KV.tupleDer (KV.infBraid K 3 0 2),
        KV.tupleDer (KV.infBraid K 3 1 2)] = 1 := by
  simpa [KV.ins_zero, KV.tanExp_zero] using h.opEval_eq

/-- The trivial series `Φ = e^0` solves the equation with every automorphism for which the right
side is the identity. -/
theorem isAssociatorSolution_one [CharZero K] {u : KV.tder K 2}
    (h : KV.tanExp (-KV.ins ![some 1, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (-KV.ins ![some 1, some 0, none] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![none, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![some 1, some 0, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) = 1) :
    IsAssociatorSolution (1 : KV.Ass K (Fin 3)) u := by
  refine ⟨0, zero_mem _, 0, zero_mem _, fun d => by rw [GradedCompletion.exp_zero],
    by simp [KV.tupleDer_zero], ?_, by rw [KV.tanExp_zero, h]⟩
  rw [KV.tupleDer_zero]
  refine LinearMap.ext fun f => KV.Ass.ext fun w => ?_
  rw [KV.Ass.coeff_opEval (fun y => by fin_cases y <;> exact KV.Ass.raisesDegree_tupleDer _)]
  simp

/-- The trivial series `Φ = 1` and the trivial automorphism `F = 1` satisfy the associator
equation; with `F = 1` the series `Φ = 0` does not, and neither does the series `1 + t` for
a single chord `t` among `t¹²`, `t¹³`, `t²³`: none of the three derivations is zero. -/
theorem isAssociatorSolution_examples [CharZero K] :
    IsAssociatorSolution (1 : KV.Ass K (Fin 3)) (0 : KV.tder K 2) ∧
    ¬ IsAssociatorSolution (0 : KV.Ass K (Fin 3)) (0 : KV.tder K 2) ∧
    ∀ a : Fin 3, ¬ IsAssociatorSolution (1 + KV.Ass.gen a : KV.Ass K (Fin 3))
      (0 : KV.tder K 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isAssociatorSolution_one (by simp [KV.ins_zero, KV.tanExp_zero])
  · intro h
    replace h := opEval_eq_one_of_isAssociatorSolution_zero h
    have h1 := congrArg (fun T : Module.End K (KV.Ass K (Fin 3)) => T 1) h
    have h2 : KV.Ass.opEval (0 : KV.Ass K (Fin 3)) ![KV.tupleDer (KV.infBraid K 3 0 1),
        KV.tupleDer (KV.infBraid K 3 0 2), KV.tupleDer (KV.infBraid K 3 1 2)] = 0 := by
      refine LinearMap.ext fun f => KV.Ass.ext fun w => ?_
      rw [KV.Ass.coeff_opEval (fun y => by fin_cases y <;> exact KV.Ass.raisesDegree_tupleDer _)]
      simp
    rw [h2] at h1
    simp at h1
  · intro a h
    replace h := opEval_eq_one_of_isAssociatorSolution_zero h
    revert h
    rw [KV.Ass.opEval_add (fun y => by fin_cases y <;> exact KV.Ass.raisesDegree_tupleDer _),
      KV.Ass.opEval_one, KV.Ass.opEval_gen]
    intro h
    have h1 : ∀ f : KV.Ass K (Fin 3), (![KV.tupleDer (KV.infBraid K 3 0 1),
        KV.tupleDer (KV.infBraid K 3 0 2), KV.tupleDer (KV.infBraid K 3 1 2)] :
          Fin 3 → Module.End K (KV.Ass K (Fin 3))) a f = 0 := fun f => by
      have h2 := LinearMap.congr_fun h f
      rwa [LinearMap.add_apply, Module.End.one_apply, add_eq_left] at h2
    fin_cases a
    · have h2 := congrArg (KV.Ass.coeff [0, 1]) (h1 (KV.Ass.gen 0))
      simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
    · have h2 := congrArg (KV.Ass.coeff [0, 2]) (h1 (KV.Ass.gen 0))
      simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
    · have h2 := congrArg (KV.Ass.coeff [1, 2]) (h1 (KV.Ass.gen 1))
      simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2

/-- With `F = 1`, the trivial series plus the difference of two of the chords `t¹²`, `t¹³`,
`t²³` does not satisfy the associator equation: the three chords act by three different
derivations. -/
theorem not_isAssociatorSolution_sub [CharZero K] {a b : Fin 3} (hab : a ≠ b) :
    ¬ IsAssociatorSolution (1 + KV.Ass.gen a - KV.Ass.gen b : KV.Ass K (Fin 3))
      (0 : KV.tder K 2) := by
  have hN : ∀ y : Fin 3, KV.Ass.RaisesDegree ((![KV.tupleDer (KV.infBraid K 3 0 1),
      KV.tupleDer (KV.infBraid K 3 0 2), KV.tupleDer (KV.infBraid K 3 1 2)] :
        Fin 3 → Module.End K (KV.Ass K (Fin 3))) y) := fun y => by
    fin_cases y <;> exact KV.Ass.raisesDegree_tupleDer _
  intro h
  replace h := opEval_eq_one_of_isAssociatorSolution_zero h
  revert h
  rw [KV.Ass.opEval_sub hN, KV.Ass.opEval_add hN,
    KV.Ass.opEval_one, KV.Ass.opEval_gen, KV.Ass.opEval_gen]
  intro h
  have h1 : ∀ f : KV.Ass K (Fin 3), (![KV.tupleDer (KV.infBraid K 3 0 1),
      KV.tupleDer (KV.infBraid K 3 0 2), KV.tupleDer (KV.infBraid K 3 1 2)] :
        Fin 3 → Module.End K (KV.Ass K (Fin 3))) a f =
      (![KV.tupleDer (KV.infBraid K 3 0 1),
      KV.tupleDer (KV.infBraid K 3 0 2), KV.tupleDer (KV.infBraid K 3 1 2)] :
        Fin 3 → Module.End K (KV.Ass K (Fin 3))) b f := fun f => by
    have h2 := LinearMap.congr_fun h f
    rwa [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, add_sub_assoc,
      add_eq_left, sub_eq_zero] at h2
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · have h2 := congrArg (KV.Ass.coeff [1, 0]) (h1 (KV.Ass.gen 1))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · have h2 := congrArg (KV.Ass.coeff [0, 1]) (h1 (KV.Ass.gen 0))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · have h2 := congrArg (KV.Ass.coeff [1, 0]) (h1 (KV.Ass.gen 1))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · exact hab rfl
  · have h2 := congrArg (KV.Ass.coeff [0, 2]) (h1 (KV.Ass.gen 0))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · have h2 := congrArg (KV.Ass.coeff [0, 1]) (h1 (KV.Ass.gen 0))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · have h2 := congrArg (KV.Ass.coeff [0, 2]) (h1 (KV.Ass.gen 0))
    simp [coeff_tupleDer_gen, KV.infBraid, KV.Ass.coeff_gen] at h2
  · exact hab rfl

/-- The part of degree one of a series is the combination of the letters with its coefficients. -/
theorem component_one_eq_sum (Φ : KV.Ass K (Fin 3)) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 3)) 1 Φ = ∑ y, coeff [y] Φ • FreeAlgebra.ι K y := by
  have h := component_one_eq_zero_of_coeff (Φ := Φ - ∑ y, coeff [y] Φ • gen y) fun z => by
    fin_cases z <;> simp [Fin.sum_univ_three, coeff_gen]
  rw [map_sub, sub_eq_zero, map_sum] at h
  simpa [gen, PowerSeries.coeff_monomial] using h

/-- In degree two, the value on a letter of a series at operators that raise degrees is given
by its part of degree one. -/
theorem coeff_pair_opEval {N : Fin 3 → Module.End K (KV.Ass K (Fin 3))}
    (hN : ∀ y, RaisesDegree (N y)) (Φ : KV.Ass K (Fin 3)) (i j : Fin 3) :
    coeff [i, j] (opEval Φ N (gen i)) = ∑ y, coeff [y] Φ * coeff [i, j] (N y (gen i)) := by
  rw [coeff_opEval hN]
  have h2 : coeff [i, j] (FreeAlgebra.lift K N (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 3)) 2 Φ) (gen i)) = 0 :=
    mem_degreeGE_iff_coeff.mp (lift_apply_mem_degreeGE hN (component_mem 2 Φ)
      (gen_mem_degreeGE_one i)) _ (by simp)
  have h0 : ∀ P ∈ FreeAlgebra.gradedPart K (Fin 3) 0,
      coeff [i, j] (FreeAlgebra.lift K N P (gen i)) = 0 := by
    intro P hP
    rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨w, hw, rfl⟩ := hP
      obtain rfl : w = 1 := List.length_eq_zero_iff.mp hw
      simp [FreeAlgebra.basisFreeMonoid_apply, coeff_gen]
    | zero => simp
    | add P Q _ _ hp hq => simp [hp, hq]
    | smul r P _ hp => simp [hp]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, h0 _ (component_mem 0 Φ), h2, add_zero, component_one_eq_sum]
  simp [map_sum]

/-- The derivations of the three infinitesimal braids are independent: each letter of a series
is read off from one coefficient of its value. -/
theorem coeff_pair_piAlpha (Φ : KV.Ass K (Fin 3)) :
    coeff [0, 1] (opEval Φ (IsAssociatorSolution.piAlpha K) (gen 0)) = coeff [0] Φ ∧
    coeff [0, 2] (opEval Φ (IsAssociatorSolution.piAlpha K) (gen 0)) = coeff [1] Φ ∧
    coeff [1, 2] (opEval Φ (IsAssociatorSolution.piAlpha K) (gen 1)) = coeff [2] Φ := by
  have hN : ∀ y, RaisesDegree (IsAssociatorSolution.piAlpha K y) := fun y => by
    fin_cases y <;> exact raisesDegree_tupleDer _
  simp only [coeff_pair_opEval hN, Fin.sum_univ_three]
  simp [IsAssociatorSolution.piAlpha, coeff_tupleDer_gen, KV.infBraid, coeff_gen]

/-- With `F = 1` the associator equation forces the series to have no term of degree one: a
series such as `e^{t¹³}` or `e^{t¹³ - t¹²}` does not satisfy it. -/
theorem coeff_of_isAssociatorSolution_zero [CharZero K] {Φ : KV.Ass K (Fin 3)}
    (h : IsAssociatorSolution Φ (0 : KV.tder K 2)) (y : Fin 3) : coeff [y] Φ = 0 := by
  have e : opEval Φ (IsAssociatorSolution.piAlpha K) = 1 :=
    opEval_eq_one_of_isAssociatorSolution_zero h
  obtain ⟨h0, h1, h2⟩ := coeff_pair_piAlpha Φ
  rw [e, Module.End.one_apply, coeff_gen] at h0 h1 h2
  fin_cases y <;> simp_all

/-- The associator equation depends only on the class of the series modulo the relations of
horizontal chords. -/
theorem isAssociatorSolution_congr_class [CharZero K] {Φ Φ' : KV.Ass K (Fin 3)} {u : KV.tder K 2}
    (h : IsAssociatorSolution Φ u)
    (e : ∀ d, IsAssociatorSolution.chordClass d Φ = IsAssociatorSolution.chordClass d Φ') :
    IsAssociatorSolution Φ' u := by
  obtain ⟨φ, hφ, D, hD, hclass, hrest⟩ := h
  exact ⟨φ, hφ, D, hD, fun d => (hclass d).trans (e d), hrest⟩

/-- The two sides of a solved equation lie in `SAut_3`: the value of the series at the derivations
of the infinitesimal braids fixes `x₁ + x₂ + x₃`. -/
theorem opEval_fixes_sum_of_isAssociatorSolution [CharZero K] {Φ : KV.Ass K (Fin 3)}
    {u : KV.tder K 2} (h : IsAssociatorSolution Φ u) :
    KV.Ass.opEval Φ ![KV.tupleDer (KV.infBraid K 3 0 1), KV.tupleDer (KV.infBraid K 3 0 2),
        KV.tupleDer (KV.infBraid K 3 1 2)] (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 := by
  rw [h.opEval_eq]
  obtain ⟨φ, -, D, -, -, hD, -, hexp⟩ := h
  rw [← hexp]
  exact KV.tanExp_apply_of_tupleDer_eq_zero D hD

/-- The series of a solved equation is group-like: in degree zero its class is `1`. So no multiple
`c Φ` with `c ≠ 1` of a solution solves the equation. -/
theorem chordClass_zero_of_isAssociatorSolution [CharZero K] {Φ : KV.Ass K (Fin 3)}
    {u : KV.tder K 2} (h : IsAssociatorSolution Φ u) :
    IsAssociatorSolution.chordClass 0 Φ = 1 := by
  obtain ⟨φ, -, D, -, hclass, -⟩ := h
  rw [← hclass 0]
  unfold IsAssociatorSolution.chordClass
  rw [GradedCompletion.component_zero_exp, map_one]

/-- The tangential derivation `c t` in two variables, for a scalar `c` and `t = a₁₂ + a₂₁`,
the tuple `(y, x)`: its automorphism `e^{ct}` is the conjugation by `e^{c(x + y)}`. -/
noncomputable def central (K : Type*) [Field K] (c : K) : KV.tder K 2 :=
  c • ⟨KV.infBraid K 2 0 1, KV.infBraid_mem_tder (by decide)⟩

/-- The conjugations `F = e^{ct}` and the trivial series `Φ = 1` satisfy the associator
equation. Here `F^{3(12)} = e^{c(t¹³ + t²³)}`, `F²¹ = e^{c t¹²}`, `F³² = e^{c t²³}` and
`F^{(23)1} = e^{c(t¹² + t¹³)}`; `t¹²` commutes with `t¹³ + t²³` and `t²³` with `t¹² + t¹³`, so
the right side is `e^{-c(t¹² + t¹³ + t²³)} e^{c(t¹² + t¹³ + t²³)} = 1`. -/
theorem isAssociatorSolution_central [CharZero K] (c : K) :
    IsAssociatorSolution (1 : KV.Ass K (Fin 3)) (central K c) := by
  have e1 : KV.ins ![some 1, some 1, some 0] (KV.infBraid K 2 0 1) =
      KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2 := by
    rw [KV.ins_infBraid]; funext p; fin_cases p <;>
      simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
  have e2 : KV.ins ![some 1, some 0, none] (KV.infBraid K 2 0 1) = KV.infBraid K 3 0 1 := by
    rw [KV.ins_infBraid]; funext p; fin_cases p <;>
      simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
  have e3 : KV.ins ![none, some 1, some 0] (KV.infBraid K 2 0 1) = KV.infBraid K 3 1 2 := by
    rw [KV.ins_infBraid]; funext p; fin_cases p <;>
      simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
  have e4 : KV.ins ![some 1, some 0, some 0] (KV.infBraid K 2 0 1) =
      KV.infBraid K 3 0 1 + KV.infBraid K 3 0 2 := by
    rw [KV.ins_infBraid]; funext p; fin_cases p <;>
      simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
  have h1 : Commute (KV.tupleDer (KV.infBraid K 3 0 1))
      (KV.tupleDer (KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2)) :=
    KV.commute_tupleDer_infBraid_add (by decide) (by decide) (by decide)
  have h2 : Commute (KV.tupleDer (KV.infBraid K 3 1 2))
      (KV.tupleDer (KV.infBraid K 3 0 1 + KV.infBraid K 3 0 2)) := by
    have h := KV.commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 1) (j := 2) (l := 0)
      (by decide) (by decide) (by decide)
    rwa [KV.infBraid_comm 3 1 0, KV.infBraid_comm 3 2 0] at h
  have c1 : Commute (KV.tupleDer ((-c) • (KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2)))
      (KV.tupleDer ((-c) • KV.infBraid K 3 0 1)) := by
    rw [KV.tupleDer_smul, KV.tupleDer_smul]
    exact (h1.symm.smul_left (-c)).smul_right (-c)
  have c2 : Commute (KV.tupleDer (c • KV.infBraid K 3 1 2))
      (KV.tupleDer (c • (KV.infBraid K 3 0 1 + KV.infBraid K 3 0 2))) := by
    rw [KV.tupleDer_smul, KV.tupleDer_smul]
    exact (h2.smul_left c).smul_right c
  have n1 : -(c • (KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2)) =
      (-c) • (KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2) := (neg_smul c _).symm
  have n2 : -(c • KV.infBraid K 3 0 1) = (-c) • KV.infBraid K 3 0 1 := (neg_smul c _).symm
  have e : (-c) • (KV.infBraid K 3 0 2 + KV.infBraid K 3 1 2) + (-c) • KV.infBraid K 3 0 1 =
      -(c • KV.infBraid K 3 1 2 + c • (KV.infBraid K 3 0 1 + KV.infBraid K 3 0 2)) := by
    module
  refine isAssociatorSolution_one ?_
  unfold central
  rw [Submodule.coe_smul, KV.ins_smul, KV.ins_smul, KV.ins_smul, KV.ins_smul,
    e1, e2, e3, e4, n1, n2, ← KV.tanExp_add_of_commute _ _ c1, mul_assoc,
    ← KV.tanExp_add_of_commute _ _ c2, e, KV.tanExp_neg_mul_tanExp]

/-- The equation `e^{c t} = (F²¹)⁻¹ e^{a₁₂} F` in degree two, for `F = exp u` and a scalar
`c`: the coefficient of `y` in the first member of `u` minus the coefficient of `x` in its
second member is `c`, by the values on `x`, and `1 - c`, by the values on `y`. -/
theorem coeff_of_twist (c : K) (u : Fin 2 → KV.Ass K (Fin 2))
    (h : KV.tanExp (c • KV.infBraid K 2 0 1) =
      KV.tanExp (-KV.ins ![some 1, some 0] u) * KV.tanExp ![0, KV.Ass.gen 0] * KV.tanExp u) :
    KV.Ass.coeff [1] (u 0) - KV.Ass.coeff [0] (u 1) = c ∧
      KV.Ass.coeff [1] (u 0) - KV.Ass.coeff [0] (u 1) = 1 - c := by
  have key : ∀ i j : Fin 2, i ≠ j →
      KV.Ass.coeff [j] ((c • KV.infBraid K 2 0 1) i) =
        KV.Ass.coeff [j] (u i) + KV.Ass.coeff [j] ((![0, KV.Ass.gen 0] :
          Fin 2 → KV.Ass K (Fin 2)) i) +
          KV.Ass.coeff [j] ((-KV.ins ![some 1, some 0] u) i) := by
    intro i j hij
    have hL := KV.coeff_tanExp_four_gen (0 : Fin 2 → KV.Ass K (Fin 2)) 0 0
      (c • KV.infBraid K 2 0 1) i (w := [i, j]) (by simp)
    have hR := KV.coeff_tanExp_four_gen (0 : Fin 2 → KV.Ass K (Fin 2))
      (-KV.ins ![some 1, some 0] u) ![0, KV.Ass.gen 0] u i (w := [i, j]) (by simp)
    rw [KV.tanExp_zero, one_mul, one_mul, one_mul] at hL
    rw [KV.tanExp_zero, one_mul] at hR
    rw [h, hR] at hL
    simpa only [map_add, coeff_tupleDer_gen _ hij, KV.tupleDer_zero, LinearMap.zero_apply,
      add_zero, zero_add, add_right_inj] using hL.symm
  have e3 : ∀ i j : Fin 2, i ≠ j → KV.Ass.coeff [j] ((-KV.ins ![some 1, some 0] u) i) =
      -KV.Ass.coeff [i] (u j) := by
    intro i j hij
    have hs : (![some 1, some 0] : Fin 2 → Option (Fin 2)) i = some j := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij
    rw [Pi.neg_apply, map_neg, KV.ins_apply_of_eq_some _ hs, KV.Ass.coeff_subst_strandSum]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  have k0 := key 0 1 (by decide)
  have k1 := key 1 0 (by decide)
  rw [e3 0 1 (by decide)] at k0
  rw [e3 1 0 (by decide)] at k1
  have a0 : KV.Ass.coeff [1] ((c • KV.infBraid K 2 0 1) 0) = c := by
    simp [KV.infBraid, KV.Ass.coeff_gen]
  have a1 : KV.Ass.coeff [0] ((c • KV.infBraid K 2 0 1) 1) = c := by
    simp [KV.infBraid, KV.Ass.coeff_gen]
  have b0 : KV.Ass.coeff [1] ((![0, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) 0) = 0 := by
    simp
  have b1 : KV.Ass.coeff [0] ((![0, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) 1) = 1 := by
    simp [KV.Ass.coeff_gen]
  rw [a0, b0] at k0
  rw [a1, b1] at k1
  exact ⟨by linear_combination -k0, by linear_combination k1⟩

/-- The twist equation in degree two. If `F = exp u` satisfies the twist equation, then the
coefficient of `y` in the first member of `u` minus the coefficient of `x` in its second
member is `1 / 2`: the same condition that the first Kashiwara–Vergne equation
`F (x + y) = ch(x, y)` gives in this degree. -/
theorem twist_degree_two [CharZero K] {u : KV.tder K 2} (h : IsTwistSolution u) :
    KV.Ass.coeff [1] ((u : Fin 2 → KV.Ass K (Fin 2)) 0) -
      KV.Ass.coeff [0] ((u : Fin 2 → KV.Ass K (Fin 2)) 1) = 1 / 2 :=
  (coeff_of_twist (1 / 2) _ h).1

/-- The trivial automorphism `F = 1` does not satisfy the twist equation. -/
theorem not_isTwistSolution_zero [CharZero K] : ¬ IsTwistSolution (0 : KV.tder K 2) := by
  intro h
  have := twist_degree_two h
  simp at this

/-- The conjugations `F = e^{ct}` do not satisfy the twist equation: the two coefficients
that it compares in degree two are both `c`. -/
theorem not_isTwistSolution_central [CharZero K] (c : K) : ¬ IsTwistSolution (central K c) := by
  intro h
  have h1 := twist_degree_two h
  have h2 : KV.Ass.coeff [1] (((central K c : KV.tder K 2) : Fin 2 → KV.Ass K (Fin 2)) 0) =
      c := by
    simp [central, KV.infBraid, KV.Ass.coeff_gen]
  have h3 : KV.Ass.coeff [0] (((central K c : KV.tder K 2) : Fin 2 → KV.Ass K (Fin 2)) 1) =
      c := by
    simp [central, KV.infBraid, KV.Ass.coeff_gen]
  rw [h2, h3, sub_self] at h1
  simp at h1

/-- A Kashiwara–Vergne solution for every horizontal chord associator: there is an automorphism
`F = exp u` with `u = (y/2, 0) + ⋯`, which is not a conjugation `e^{ct}`, that solves the first
Kashiwara–Vergne equation, the twist equation and the associator equation. -/
theorem exists_isAssociatorSolution [CharZero K] {Φ : KV.Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) :
    ∃ u : KV.tder K 2, KV.IsSolution u ∧ IsAssociatorSolution Φ u ∧
      ∀ c : K, u ≠ central K c := by
  obtain ⟨u, hs, htw, hass, -⟩ := exists_normalised_isSolution hA
  exact ⟨u, hs, hass, fun c e => not_isTwistSolution_central c (e ▸ htw)⟩

/-- **The order of the factors.** For `F` with `F (x + y) = ch(x, y)` the right side of the
associator equation, the right factor acting first, fixes `x₁ + x₂ + x₃`, as the exponential of a
special derivation has to. With the left factor acting first it is the exponential of no special
derivation: in that order no solution of the Kashiwara–Vergne equations satisfies the equation. -/
theorem associator_order [CharZero K] {u : KV.tder K 2} (hu : KV.IsSolution u) :
    (KV.tanExp (-KV.ins ![some 1, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (-KV.ins ![some 1, some 0, none] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![none, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![some 1, some 0, some 0] (u : Fin 2 → KV.Ass K (Fin 2))))
      (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 ∧
    ∀ D : Fin 3 → KV.Ass K (Fin 3), KV.tupleDer D (gen 0 + gen 1 + gen 2) = 0 →
      KV.tanExp D ≠
        KV.tanExp (KV.ins ![some 1, some 0, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![none, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (-KV.ins ![some 1, some 0, none] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (-KV.ins ![some 1, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) :=
  ⟨FurtherNotions.associator_rightFirst_apply_sum hu.1, fun _ hD e =>
    FurtherNotions.associator_leftFirst_apply_sum_ne u.2 hu.1
      (e ▸ KV.tanExp_apply_of_tupleDer_eq_zero _ hD)⟩

/-- The associator equation in the group `TAut_3` of `KV.TAut`, whose product is that of right
actions, the left factor acting first: the four factors stand in the opposite order. -/
theorem isAssociatorSolution_iff_TAut [CharZero K] {Φ : KV.Ass K (Fin 3)} {u : KV.tder K 2} :
    IsAssociatorSolution Φ u ↔ ∃ φ ∈ KV.lie K (Fin 3), ∃ D : KV.tder K 3,
      (∀ d, IsAssociatorSolution.chordClass d (GradedCompletion.exp φ) =
        IsAssociatorSolution.chordClass d Φ) ∧
      KV.tupleDer (D : Fin 3 → KV.Ass K (Fin 3)) (gen 0 + gen 1 + gen 2) = 0 ∧
      KV.tupleDer (D : Fin 3 → KV.Ass K (Fin 3)) = opEval φ (IsAssociatorSolution.piAlpha K) ∧
      FurtherNotions.expTAut D =
        FurtherNotions.expTAut ⟨_, KV.ins_mem_tder ![some 1, some 0, some 0] u.2⟩ *
        FurtherNotions.expTAut ⟨_, KV.ins_mem_tder ![none, some 1, some 0] u.2⟩ *
        (FurtherNotions.expTAut ⟨_, KV.ins_mem_tder ![some 1, some 0, none] u.2⟩)⁻¹ *
        (FurtherNotions.expTAut ⟨_, KV.ins_mem_tder ![some 1, some 1, some 0] u.2⟩)⁻¹ :=
  FurtherNotions.isAssociatorSolution_iff_expTAut

/-- For an automorphism `F = exp u` with `F (x + y) = ch(x, y)`, the first Kashiwara–Vergne
equation, the twist equation says that `F` is fixed by the involution `τ` of Alekseev and
Torossian: these are their symmetric solutions. -/
theorem isTwistSolution_iff_tau [CharZero K] {u : KV.tder K 2}
    (h : KV.tanExp (u : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 0 + KV.Ass.gen 1) =
      KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1)) :
    IsTwistSolution u ↔ KV.tau (KV.tanExp (u : Fin 2 → KV.Ass K (Fin 2))) =
      KV.tanExp (u : Fin 2 → KV.Ass K (Fin 2)) :=
  KV.twist_iff_tau_tanExp_eq h

/-- Over every field of characteristic zero a solution of the generalized Kashiwara–Vergne
problem satisfies the twist equation. -/
theorem exists_isTwistSolution (K : Type*) [Field K] [CharZero K] :
    ∃ u : KV.tder K 2, KV.IsSolution u ∧ IsTwistSolution u :=
  KV.exists_isSolution_twist K

end Equations

end CompatibleSanity

end WFoamB
