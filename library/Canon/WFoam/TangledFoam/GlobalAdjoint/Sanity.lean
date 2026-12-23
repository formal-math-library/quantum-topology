import Canon.WFoam.TangledFoam.GlobalAdjoint
import Canon.Lemmas.WFoam.CongParity
import Mathlib.Tactic

/-!
# Tests for the w-tangled foams with the circuit algebra of the orientable ones

The foams are those of `WFoamB.wTF`; the generators and their skeleta; instances of the
relations and a foam that the relations do not trivialise; the operations on one edge; the
orientable foams: they are the smallest set of foams with the crossings, the vertices and the
caps that is closed under disjoint union and wiring diagrams, and the foams without wens; the
wen is not orientable; the operations on them are those of `wTF`; the global adjoint on the
generators and on a diagram with a closed component, its agreement with the orientation switches
of the edges, and the adjoint of the adjoint, which is the foam itself.
-/

namespace WFoamB.TangledFoamSanity

open WFoamB.Diagram

/-! ### The circuit algebra, its generators and their skeleta -/

/-- The circuit algebra of the w-tangled foams. -/
abbrev foams : AlgStructure skeletonSig :=
  tangledFoams.1

/-- The generators of the w-tangled foams, each with its skeleton. -/
abbrev gens : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit →
    Σ β : skeletonSig.Kind, foams.Obj β :=
  tangledFoams.2.1

/-- The circuit algebra of the orientable foams. -/
abbrev orientable : AlgStructure orientableSig :=
  tangledFoams.2.2

/-- The foams, with their operations and their skeleta, are those of the circuit algebra
`wTF`, and the generators are its generators. -/
theorem foams_eq : foams = wTF ∧ gens = wTF.gen :=
  ⟨rfl, rfl⟩

/-- A bare strand. -/
def strand : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- Two bare parallel strands. -/
def twoStrands : Diagram Bool :=
  Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []

/-- A strand with `n` wens. -/
def wens (n : ℕ) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, List.replicate n Mark.wen, End.tangle 1)] [] []

/-- One object as the input of an operation with one input. -/
def single {β : skeletonSig.Kind} (x : foams.Obj β) :
    ∀ i : Fin [β].length, foams.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- Each generator is the class of its diagram, and its kind is the class of this diagram
among the skeleta. The two crossings have two incoming and two outgoing ends, the cap one
incoming end, the wen is a strand with one wen, and the vertex of kind `t` with the flags
`a`, `b`, `c` has one vertex of type `t` and three ends, outgoing exactly where the flag
of the edge holds: the generating vertices come in all combinations of the directions of
their edges. -/
theorem gen_values :
    (∀ g, (gens g).2.1 = Quot.mk _ (foamGen g) ∧
      (gens g).1.1 = Quot.mk _ (foamGen g)) ∧
    (∀ s, foamGen (Sum.inl (Sum.inl s)) = crossing s ∧
      (crossing s : Diagram Bool).boundary = [false, false, true, true]) ∧
    foamGen (Sum.inl (Sum.inr (Sum.inr ()))) = cap ∧ (cap : Diagram Bool).boundary = [false] ∧
    foamGen (Sum.inr ()) = wens 1 ∧
    ∀ t a b c, (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).vertices = [t] ∧
      (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).boundary =
        if t then [c, b, a] else [a, b, c] := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun s => ⟨rfl, by cases s <;> decide⟩, rfl, by decide, rfl, ?_⟩
  intro t a b c
  refine ⟨rfl, ?_⟩
  cases t <;> cases a <;> cases b <;> cases c <;> decide

/-- The skeleton map forgets the crossings: both crossings have the skeleton of two bare
strands. The skeleton of the wen is not that of the bare strand. -/
theorem skeleton_values :
    (∀ s, (gens (Sum.inl (Sum.inl s))).1.1 = Quot.mk _ twoStrands) ∧
    (gens (Sum.inr ())).1.1 ≠ Quot.mk _ strand := by
  refine ⟨fun s => Quot.sound (Cong.of _ _ (Or.inr ⟨by cases s <;> decide, by
    cases s <;> decide⟩)), ?_⟩
  intro h
  have hp := Cong.edgeParities_perm_of_forget
    ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h))
  revert hp
  decide

/-! ### The relations -/

/-- Two wens next to each other cancel (the relation W²), and one wen does not: the strand
with one wen and the bare strand are different foams. -/
theorem wens_values :
    (Quot.mk _ (wens 2) : FoamClass WRel foamAux) = Quot.mk _ strand ∧
    (gens (Sum.inr ())).2.1 ≠ Quot.mk _ strand := by
  refine ⟨Quot.sound (Cong.of _ _ (by decide)), fun h => ?_⟩
  have hp := Cong.edgeParities_perm (Cong.of_mk_eq h)
  revert hp
  decide

/-- Instances of four more relations, as equalities of foams. R2: a strand that passes twice
over another, with crossings of opposite signs, is the pair of parallel strands. CP: a capped
strand is pulled out from under a strand. CW: a wen next to a cap disappears. TV: the vertex
at which two edges merge, with a wen on each of its three edges, is the vertex of the other
kind with the same directions of its edges. -/
theorem relations_values :
    (Quot.mk _ (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 2),
        (End.tangle 1, [Mark.under 0, Mark.under 1], End.tangle 3)] [] [true, false]) :
      FoamClass WRel foamAux) = Quot.mk _ twoStrands ∧
    (Quot.mk _ (Diagram.mk 3 [] 1 [(End.tangle 0, [Mark.under 0], End.cap 0),
        (End.tangle 1, [Mark.over 0], End.tangle 2)] [] [true]) : FoamClass WRel foamAux) =
      Quot.mk _ (Diagram.mk 3 [] 1 [(End.tangle 0, [], End.cap 0),
        (End.tangle 1, [], End.tangle 2)] [] []) ∧
    (Quot.mk _ (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.wen], End.cap 0)] [] []) :
      FoamClass WRel foamAux) = (gens (Sum.inl (Sum.inr (Sum.inr ())))).2.1 ∧
    (Quot.mk _ (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.wen], End.leg 0 2),
        (End.tangle 1, [Mark.wen], End.leg 0 1), (End.leg 0 0, [Mark.wen], End.tangle 2)]
        [] []) : FoamClass WRel foamAux) =
      Quot.mk _ (Diagram.mk 3 [false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] []) :=
  ⟨Quot.sound (Cong.of _ _ (by decide)), Quot.sound (Cong.of _ _ (by decide)),
    Quot.sound (Cong.of _ _ (by decide)), Quot.sound (Cong.of _ _ (by decide))⟩

/-! ### The operations on one edge -/

/-- Two objects as the inputs of an operation with two inputs. -/
def pair {β₁ β₂ : skeletonSig.Kind} (x : foams.Obj β₁)
    (y : foams.Obj β₂) :
    ∀ i : Fin [β₁, β₂].length, foams.Obj ([β₁, β₂].get i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- The orientation switch of the over strand of the positive crossing: the strand is
reversed and the crossing becomes negative. -/
theorem switch_crossing :
    (foams.op
      (Sum.inr (Sum.inl (End.tangle 0), (gens (Sum.inl (Sum.inl true))).1))
      (single (gens (Sum.inl (Sum.inl true))).2)).1 =
    Quot.mk _ (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
      (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [false]) :=
  congrArg (Quot.mk _) (show properOp (foamAux (Sum.inl (End.tangle 0))) (crossing true) = _ by
    decide)

/-- The deletion removes a long strand: the strand of the wen is deleted and nothing is left.
The edge of the cap is not a long strand, and its deletion leaves the cap as it is. -/
theorem delete_values :
    (foams.op
      (Sum.inr (Sum.inr (Sum.inr (End.tangle 0)), (gens (Sum.inr ())).1))
      (single (gens (Sum.inr ())).2)).1 = Quot.mk _ empty ∧
    (foams.op (Sum.inr (Sum.inr (Sum.inr (End.tangle 0)),
        (gens (Sum.inl (Sum.inr (Sum.inr ())))).1))
      (single (gens (Sum.inl (Sum.inr (Sum.inr ())))).2)).1 =
      (gens (Sum.inl (Sum.inr (Sum.inr ())))).2.1 :=
  ⟨congrArg (Quot.mk _) (show properOp (foamAux (Sum.inr (Sum.inr (End.tangle 0)))) wen = _ by
      decide),
    congrArg (Quot.mk _) (show properOp (foamAux (Sum.inr (Sum.inr (End.tangle 0)))) cap = _ by
      decide)⟩

/-- The wiring diagram that closes the stem of a vertex by a cap: the first two ends of the
vertex are the ends of the result, and its third end is joined to the end of the cap. -/
def capStem : WiringDiagram [[false, false, true], [false]] [false, false] :=
  WiringDiagram.ofList [2, 3, 0, 1, 5, 4] 0 (by decide)

/-- The vertex at which two edges merge, with its stem closed by a cap, as an operation
symbol applied to the kinds of the vertex and of the cap. -/
def capStemOp : skeletonSig.Op :=
  Sum.inl (⟨_, _, capStem⟩, [(gens (Sum.inl (Sum.inr (Sum.inl
    (true, true, false, false))))).1, (gens (Sum.inl (Sum.inr (Sum.inr ())))).1])

/-- The vertex at which two edges merge, with its stem closed by a cap. -/
def cappedVertex : foams.Obj (skeletonSig.cod capStemOp) :=
  foams.op capStemOp
    (pair (gens (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))).2
      (gens (Sum.inl (Sum.inr (Sum.inr ())))).2)

/-- The capped stem of a vertex is an edge from the stem to the cap, and its unzip gives two
capped strands: the vertex has disappeared, the inner edge keeps the cap and the outer edge
ends at a new cap. The unzip at an end of the bare crossing, where there is no stem, changes
nothing. -/
theorem unzip_values :
    cappedVertex.1 = Quot.mk _ (Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2),
      (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.cap 0)] [] []) ∧
    (foams.op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), skeletonSig.cod capStemOp))
      (single cappedVertex)).1 =
      Quot.mk _ (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [], End.cap 0)] [] []) ∧
    (foams.op (Sum.inr (Sum.inr (Sum.inl (End.tangle 0)),
        (gens (Sum.inl (Sum.inl true))).1))
      (single (gens (Sum.inl (Sum.inl true))).2)).1 =
      (gens (Sum.inl (Sum.inl true))).2.1 :=
  ⟨congrArg (Quot.mk _) (show properOp (rewire capStem)
      (properJuxt (vertexOf true true false false) (properJuxt cap empty)) = _ by decide),
    congrArg (Quot.mk _) (show properOp (foamAux (Sum.inr (Sum.inl (End.leg 0 0))))
      (properOp (rewire capStem)
        (properJuxt (vertexOf true true false false) (properJuxt cap empty))) = _ by decide),
    congrArg (Quot.mk _) (show properOp (foamAux (Sum.inr (Sum.inl (End.tangle 0))))
      (crossing true) = _ by decide)⟩

/-! ### The orientable foams -/

/-- One orientable foam as the input of an operation with one input. -/
def one {β : skeletonSig.Kind} (x : orientable.Obj β) :
    ∀ i : Fin [β].length, orientable.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- The inclusion of the orientable foams into `wTF`. -/
def incl {β : skeletonSig.Kind} (x : orientable.Obj β) : foams.Obj β :=
  x.1

/-- A foam is orientable when it is an object of the circuit algebra of the orientable foams. -/
def Orientable {β : skeletonSig.Kind} (x : foams.Obj β) : Prop :=
  ∃ y, incl y = x

/-- The orientable foams are the sub-circuit algebra generated by the crossings, the vertices and
the cap in both directions: an object of `wTF` is orientable exactly when it lies in every set of
foams that contains these generators and the empty foam and is closed under disjoint union and
under the wiring diagrams. -/
theorem orientable_iff_forall {β : skeletonSig.Kind} (x : foams.Obj β) :
    Orientable x ↔ ∀ P : FoamClass WRel foamAux → Prop,
      (∀ g, P (gens (Sum.inl g)).2.1) →
      P (Quot.mk _ (Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] [])) →
      P (Quot.mk _ empty) → (∀ y z, P y → P z → P (y.juxt z)) →
      (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out) (y),
        P y → P (y.rewire D)) → P x.1 := by
  constructor
  · rintro ⟨⟨x, d, hd, h⟩, rfl⟩ P hg hc he hj hw
    change P x.1
    rw [← h]
    refine hd (fun d => P (Quot.mk _ d)) (fun g => ?_) he (fun a b => hj _ _)
      (fun ins out D a => hw ins out D _) (fun i => i.elim)
    rcases g with g | u
    · exact hg g
    · have e : orientableGen (Sum.inr u) =
          Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] [] := by
        cases u
        decide
      rwa [e]
  · intro h
    refine ⟨⟨x, h FoamClass.IsOrientable (fun g => ⟨_, Generated.gen (Sum.inl g), rfl⟩) ?_
      ⟨_, fun _ _ he _ _ _ => he, rfl⟩ ?_ fun _ _ D y hy => hy.rewire D⟩, rfl⟩
    · exact ⟨_, Generated.gen (Sum.inr ()), congrArg (Quot.mk _) (by decide)⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨_, ha.juxt hb, rfl⟩

/-- The generators other than the wen are orientable: the two crossings, the vertices of
both kinds with all directions of their edges, and the cap. -/
theorem orientable_gen (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    Orientable (gens (Sum.inl g)).2 :=
  ⟨⟨_, _, Generated.gen (Sum.inl g), rfl⟩, rfl⟩

/-- The orientable foams are the foams without wens: an object of `wTF` is orientable exactly
when it is the class of a valid diagram without wens. -/
theorem orientable_iff_wenFree {β : skeletonSig.Kind} (x : foams.Obj β) :
    Orientable x ↔ ∃ d : Diagram Bool, d.Valid ∧ Mark.wen ∉ d.marks ∧ Quot.mk _ d = x.1 := by
  refine Iff.trans ?_ (FoamClass.isOrientable_iff (x := x.1))
  exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The wen is not orientable, and no orientable foam has its skeleton: no diagram without wens
has the skeleton of the strand with one wen. -/
theorem isEmpty_orientable_wen : IsEmpty (orientable.Obj (gens (Sum.inr ())).1) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨d, -, hw, hq⟩ := (orientable_iff_wenFree (incl y)).1 ⟨y, rfl⟩
  have hs : FoamClass.skeleton (Quot.mk _ d) = (gens (Sum.inr ())).1.1 := hq ▸ (incl y).2.2
  have hp := Cong.edgeParities_perm_of_forget
    ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact hs))
  have h1 : d.edgeParities = [(End.tangle 0, true, End.tangle 1)] :=
    List.perm_singleton.1 hp.symm
  obtain ⟨s, hs, hse⟩ := List.map_eq_singleton_iff.1 h1
  have hc : wenCount s.2.1 = 0 := List.count_eq_zero.2 fun hm =>
    hw (mem_marks.2 (Or.inl ⟨s, by rw [hs]; exact List.mem_singleton_self _, hm⟩))
  have h2 : s.1 = End.tangle 0 := congrArg Prod.fst hse
  have h3 : s.2.2 = End.tangle 1 := congrArg (fun e => e.2.2) hse
  have h4 := congrArg (fun e => e.2.1) hse
  simp only [hc, h2, h3] at h4
  revert h4
  simp [edgeParity, End.twist, End.isCap]

/-- The inclusion of the orientable foams into `wTF` commutes with the wiring diagrams, the
orientation switches, the unzips and the deletions. -/
theorem incl_op :
    (∀ D (a : ∀ i : Fin (orientableSig.dom (Sum.inl D)).length,
        orientable.Obj ((orientableSig.dom (Sum.inl D)).get i)),
      (incl (orientable.op (Sum.inl D) a)).1 = (foams.op (Sum.inl D) fun i => incl (a i)).1) ∧
    ∀ (i : End ⊕ End ⊕ End) (β : skeletonSig.Kind) (x : orientable.Obj β),
      (incl (orientable.op (Sum.inr (Sum.inl (i, β))) (one x))).1 =
        (foams.op (Sum.inr (i, β)) (single (incl x))).1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The generators other than the wen, as orientable foams. -/
def oGens (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    orientable.Obj (gens (Sum.inl g)).1 :=
  ⟨(gens (Sum.inl g)).2, _, Generated.gen (Sum.inl g), rfl⟩

/-- The unzips and the deletions on orientable foams. The vertex with its stem closed by a cap is
orientable, and its unzip at the stem is two caps next to each other. The deletion of the over
strand of a crossing is the bare strand, and the unzip at a tangle end changes nothing. -/
theorem orientable_unzip_delete :
    Orientable cappedVertex ∧
    (∀ x, incl x = cappedVertex → (incl (orientable.op (Sum.inr (Sum.inl
      (Sum.inr (Sum.inl (End.leg 0 0)), skeletonSig.cod capStemOp))) (one x))).1 =
      Quot.mk _ (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [], End.cap 0)] [] [])) ∧
    (incl (orientable.op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)), _)))
      (one (oGens (Sum.inl true))))).1 = Quot.mk _ strand ∧
    (incl (orientable.op (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.tangle 0)), _)))
      (one (oGens (Sum.inl true))))).1 = Quot.mk _ (crossing true) := by
  refine ⟨(orientable_iff_wenFree _).2 ⟨_, by decide, by decide, unzip_values.1.symm⟩, ?_, ?_,
    unzip_values.2.2⟩
  · intro x hx
    refine Eq.trans ?_ unzip_values.2.1
    change FoamClass.aux _ (incl x).1 = _
    rw [hx]
    rfl
  · exact congrArg (Quot.mk _) (show properOp (foamAux (Sum.inr (Sum.inr (End.tangle 0))))
      (crossing true) = _ by decide)

/-- The orientation switch of a single edge is an operation on orientable foams: the switch at the
over strand of the positive crossing reverses this strand and not the other one, and the crossing
becomes negative. The foam is another one than before. -/
theorem orientable_switch :
    (incl (orientable.op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0), _)))
      (one (oGens (Sum.inl true))))).1 =
        Quot.mk _ (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
          (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [false]) ∧
    (incl (orientable.op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0), _)))
      (one (oGens (Sum.inl true))))).1 ≠ (incl (oGens (Sum.inl true))).1 := by
  refine ⟨switch_crossing, fun h => ?_⟩
  have hp := Cong.edgeParities_perm (Cong.of_mk_eq (switch_crossing.symm.trans h))
  revert hp
  decide

/-! ### The global adjoint -/

/-- The global adjoint of an orientable foam. -/
def adj {β : skeletonSig.Kind} (x : orientable.Obj β) : orientable.Obj (adjointKind β) :=
  orientable.op (Sum.inr (Sum.inr β)) (one x)

/-- The adjoint of a crossing, of a vertex and of the cap: every edge is reversed and gets a wen
next to each of its tangle ends, two wens on each strand of a crossing, whose sign is kept, and
one wen on each edge of a vertex and on the edge of the cap. -/
theorem adjoint_wens :
    (∀ s, (incl (adj (oGens (Sum.inl s)))).1 = Quot.mk _ (Diagram.mk 4 [] 0
      [(End.tangle 2, [Mark.wen, Mark.over 0, Mark.wen], End.tangle 0),
        (End.tangle 3, [Mark.wen, Mark.under 0, Mark.wen], End.tangle 1)] [] [s])) ∧
    (incl (adj (oGens (Sum.inr (Sum.inl (true, true, false, false)))))).1 =
      Quot.mk _ (Diagram.mk 3 [true] 0 [(End.leg 0 2, [Mark.wen], End.tangle 0),
        (End.leg 0 1, [Mark.wen], End.tangle 1), (End.tangle 2, [Mark.wen], End.leg 0 0)]
        [] []) ∧
    (incl (adj (oGens (Sum.inr (Sum.inr ()))))).1 =
      Quot.mk _ (Diagram.mk 1 [] 1 [(End.cap 0, [Mark.wen], End.tangle 0)] [] []) :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- The wens that the adjoint introduces cancel: the adjoint of an orientable foam, given by any
valid diagram `d`, is the class of the diagram with every edge and every closed component of `d`
reversed, every crossing of the other sign and every vertex of the other kind. -/
theorem adjoint_eq {β : skeletonSig.Kind} (x : orientable.Obj β) {d : Diagram Bool}
    (hd : d.Valid) (h : Quot.mk _ d = (incl x).1) :
    (incl (adj x)).1 = Quot.mk _ (wenjugate d.reverseAll) := by
  change FoamClass.adjoint (incl x).1 = _
  rw [← h]
  exact Quot.sound (cong_wenAtEnds_wenjugate ((valid_reverseAll d).2 hd))

/-- So the adjoint of a crossing is the crossing of the other sign with both strands reversed,
the adjoint of the vertex at which two edges merge is the vertex of the other kind with its three
edges reversed, and the adjoint of the cap is the cap with its edge reversed. -/
theorem adjoint_values :
    (∀ s, (incl (adj (oGens (Sum.inl s)))).1 = Quot.mk _ (Diagram.mk 4 [] 0
      [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 3, [Mark.under 0], End.tangle 1)] [] [!s])) ∧
    (incl (adj (oGens (Sum.inr (Sum.inl (true, true, false, false)))))).1 =
      Quot.mk _ (Diagram.mk 3 [false] 0 [(End.leg 0 2, [], End.tangle 0),
        (End.leg 0 1, [], End.tangle 1), (End.tangle 2, [], End.leg 0 0)] [] []) ∧
    (incl (adj (oGens (Sum.inr (Sum.inr ()))))).1 =
      Quot.mk _ (Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] []) :=
  ⟨fun s => adjoint_eq _ (d := crossing s) (by cases s <;> decide) rfl,
    adjoint_eq _ (d := vertexOf true true false false) (by decide) rfl,
    adjoint_eq _ (d := cap) (by decide) rfl⟩

/-- The adjoint of the adjoint of an orientable foam is the foam itself. -/
theorem adjoint_adjoint {β : skeletonSig.Kind} (x : orientable.Obj β) :
    (incl (adj (adj x))).1 = (incl x).1 := by
  obtain ⟨d, hd, -, h⟩ := (orientable_iff_wenFree (incl x)).1 ⟨x, rfl⟩
  have hv : (wenjugate d.reverseAll).Valid := (valid_wenjugate _).2 ((valid_reverseAll d).2 hd)
  rw [adjoint_eq (adj x) hv (adjoint_eq x hd h).symm, ← h]
  refine congrArg (Quot.mk _) ?_
  change wenjugate (wenjugate d.reverseAll.reverseAll) = d
  rw [wenjugate_wenjugate, Diagram.reverseAll_reverseAll]

/-- The adjoint of a disjoint union is the disjoint union of the adjoints. -/
theorem adjoint_juxt {β γ δ : skeletonSig.Kind} (x : orientable.Obj β) (y : orientable.Obj γ)
    (z : orientable.Obj δ) (h : (incl z).1 = (incl x).1.juxt (incl y).1) :
    (incl (adj z)).1 = (incl (adj x)).1.juxt (incl (adj y)).1 := by
  obtain ⟨a, ha, -, ea⟩ := (orientable_iff_wenFree (incl x)).1 ⟨x, rfl⟩
  obtain ⟨b, hb, -, eb⟩ := (orientable_iff_wenFree (incl y)).1 ⟨y, rfl⟩
  have hv : ∀ {d : Diagram Bool}, d.Valid → (wenjugate d.reverseAll).Valid := fun {d} hd =>
    (valid_wenjugate _).2 ((valid_reverseAll d).2 hd)
  have hz : Quot.mk _ (juxt a b) = (incl z).1 := by
    rw [h, ← ea, ← eb]
    exact (congrArg (Quot.mk _) (properJuxt_of_valid ha hb)).symm
  rw [adjoint_eq z (ha.juxt hb) hz, adjoint_eq x ha ea, adjoint_eq y hb eb, reverseAll_juxt,
    wenjugate_juxt]
  exact (congrArg (Quot.mk _) (properJuxt_of_valid (hv ha) (hv hb))).symm

/-- The adjoint of a strand that passes three times over a closed component, as an orientable
foam: the closed component has no end and gets no wen, and it is reversed as well, so its three
crossings with the strand are met in the opposite cyclic order. -/
theorem adjoint_loop {β : skeletonSig.Kind} (x : orientable.Obj β)
    (hx : (incl x).1 = Quot.mk _ (Diagram.mk 2 [] 0
      [(End.tangle 0, [Mark.over 0, Mark.over 1, Mark.over 2], End.tangle 1)]
      [[Mark.under 0, Mark.under 1, Mark.under 2]] [true, false, true])) :
    (incl (adj x)).1 = Quot.mk _ (Diagram.mk 2 [] 0
      [(End.tangle 1, [Mark.wen, Mark.over 2, Mark.over 1, Mark.over 0, Mark.wen], End.tangle 0)]
      [[Mark.under 2, Mark.under 1, Mark.under 0]] [true, false, true]) := by
  change FoamClass.adjoint (incl x).1 = _
  rw [hx]
  rfl

/-- On the generators, which have no closed component, reversing everything is the composite
of the orientation switches of all the edges, one after the other: on the two crossings, on
the vertices of both kinds with all directions of their edges, on the cap and on the wen.
The same holds for a strand that passes twice over another strand and once over itself. -/
theorem reverseAll_eq_switches :
    (∀ g, (foamGen g).reverseAll =
      (foamGen g).strands.foldl (fun e s => switchEdge s.1 e) (foamGen g)) ∧
    (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 2, Mark.over 1, Mark.under 2],
        End.tangle 2), (End.tangle 1, [Mark.under 0, Mark.under 1], End.tangle 3)] []
        [true, false, true]).reverseAll =
      switchEdge (End.tangle 1) (switchEdge (End.tangle 0)
        (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 2, Mark.over 1,
          Mark.under 2], End.tangle 2), (End.tangle 1, [Mark.under 0, Mark.under 1],
          End.tangle 3)] [] [true, false, true])) := by
  refine ⟨?_, by decide⟩
  rintro ((s | ⟨t, a, b, c⟩ | u) | u)
  · cases s <;> decide
  · cases t <;> cases a <;> cases b <;> cases c <;> decide
  · cases u
    decide
  · cases u
    decide

/-- The adjoint of the cap is its orientation switch in `wTF`, the cap with its edge reversed. -/
theorem adjoint_cap :
    (incl (adj (oGens (Sum.inr (Sum.inr ()))))).1 = (foams.op
      (Sum.inr (Sum.inl (End.tangle 0), (gens (Sum.inl (Sum.inr (Sum.inr ())))).1))
      (single (gens (Sum.inl (Sum.inr (Sum.inr ())))).2)).1 :=
  adjoint_values.2.2.trans (congrArg (Quot.mk _)
    (show _ = properOp (foamAux (Sum.inl (End.tangle 0))) cap by decide))

/-- The kind of the adjoint: the skeleton of the adjoint of the cap is the cap with its edge
reversed, and the skeleton of the adjoint of a crossing is two bare strands that run the other
way. -/
theorem adjointKind_values :
    (adjointKind (gens (Sum.inl (Sum.inr (Sum.inr ())))).1).1 =
      Quot.mk _ (Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] []) ∧
    ∀ s, (adjointKind (gens (Sum.inl (Sum.inl s))).1).1 = Quot.mk _ twoStrands.reverseAll := by
  refine ⟨(incl (adj (oGens (Sum.inr (Sum.inr ()))))).2.2.symm.trans
    (congrArg FoamClass.skeleton adjoint_values.2.2), fun s => ?_⟩
  refine (incl (adj (oGens (Sum.inl s)))).2.2.symm.trans ((congrArg FoamClass.skeleton
    (adjoint_values.1 s)).trans (Quot.sound (Cong.of _ _ (Or.inr ?_))))
  exact ⟨by cases s <;> decide, by cases s <;> decide⟩

end WFoamB.TangledFoamSanity
