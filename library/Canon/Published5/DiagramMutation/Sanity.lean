import Canon.Diagram.TangleSum.Sanity
import Canon.Knot.ConwayKnot
import Canon.Lemmas.Diagram.UnionCircles
import Canon.Lemmas.Tangle.FaceLabels
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Published5.DiagramMutation

/-!
# Tests of the mutation of diagrams

* The three half turns of a tangle diagram form, with the identity, a group of order four.  Two of
  them are the mutations of tangle diagrams tested with the sum of tangles.
* The diagrams of the Conway knot and of the Kinoshita–Terasaka knot are related by a mutation about
  the vertical axis and by one about the normal axis of the same disc.
-/

namespace Published5

namespace DiagramMutationSanity

open Diagram TangleB

/-! ### The half turns -/

/-- Turning twice about the same axis gives the tangle diagram back. -/
theorem turnTangle_turnTangle (a : Fin 3) (T : PD 2 2) : turnTangle a (turnTangle a T) = T := by
  obtain ⟨n, e, h1, h2, o, l, h3⟩ := T
  unfold turnTangle
  congr 1
  · funext d
    rw [turnDart_turnDart, turnDart_turnDart]
  · funext c
    dsimp only
    split_ifs <;> simp

/-- The half turns about two axes in the plane together are the half turn about the normal axis. -/
theorem turnTangle_zero_one (T : PD 2 2) : turnTangle 0 (turnTangle 1 T) = turnTangle 2 T := by
  have h : ∀ d : T.Dart, turnDart 0 (turnDart 1 d) = turnDart 2 d := fun d => by
    rw [(turnDart_one d).1, turnDart_turnDart]
  have h' : ∀ d : T.Dart, turnDart 1 (turnDart 0 d) = turnDart 2 d := fun d => by
    rw [(turnDart_one _).2, turnDart_turnDart]
  obtain ⟨n, e, h1, h2, o, l, h3⟩ := T
  unfold turnTangle
  congr 1
  · funext d
    exact (h _).trans (congrArg (fun x => turnDart 2 (e x)) (h' d))
  · funext c
    simp

/-- The half turn about the horizontal axis. -/
theorem turnTangle_zero (T : PD 2 2) : turnTangle 0 T = Diagram.turnX T := rfl

/-- The half turn about the normal axis. -/
theorem turnTangle_two (T : PD 2 2) : turnTangle 2 T = Diagram.turnZ T := by
  have h : ∀ d : T.Dart, turnDart 2 d =
      Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)) d := by
    rintro (d | p)
    · rfl
    · exact congrArg Sum.inr (by revert p; decide)
  unfold turnTangle turnZ renameDarts
  congr 1
  funext d
  exact (h _).trans (congrArg (fun x => Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k =>
    Sum.inl (1 - k)) (T.edge x)) (h d))

/-- At a crossing the strand with the end SW is on top before a half turn, and so is the strand with
this end afterwards. -/
theorem isOver_turnTangle (a : Fin 3) : (∃ d, (rationalTangle [1]).edge (.inr endSW) = .inl d ∧
    (rationalTangle [1]).isOver d = true) ∧
      ∃ d, (turnTangle a (rationalTangle [1])).edge (.inr endSW) = .inl d ∧
        (turnTangle a (rationalTangle [1])).isOver d = true := by
  revert a
  decide

/-! ### The relation -/

/-- Mutation is symmetric. -/
theorem isMutation_symm {a : Fin 3} {D D' : Diagram.PD} (h : IsMutation a D D') :
    IsMutation a D' D := by
  obtain ⟨S, T, h1, h2⟩ := h
  exact ⟨S, turnTangle a T, h2, by rwa [turnTangle_turnTangle]⟩

/-- Mutation keeps the number of crossings. -/
theorem numCrossings_eq {a : Fin 3} {D D' : Diagram.PD} (h : IsMutation a D D') :
    D'.numCrossings = D.numCrossings := by
  obtain ⟨S, T, ⟨-, e, -⟩, -, e', -⟩ := h
  exact (Fin.equiv_iff_eq.1 ⟨e'⟩).trans (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- A half turn of a tangle diagram keeps the number of circles of every state of its union with
another tangle diagram. -/
theorem numCircles_turnTangle (a : Fin 3) (S T : PD 2 2)
    (s : Fin (S.numCrossings + T.numCrossings) → Bool) :
    (numerator (tangleSum S (turnTangle a T))).numCircles s =
      (numerator (tangleSum S T)).numCircles s := by
  have hi : Function.Involutive (Prod.map id fun i => if a = 2 then i else -i :
      T.Crossing × ZMod 4 → T.Crossing × ZMod 4) := fun d => by
    refine Prod.ext rfl ?_
    dsimp only [Prod.map_snd]
    split_ifs <;> simp
  have hs : ∀ (o t : Bool) (i : ZMod 4),
      -(if (decide (i = 1 ∨ i = 3) == !o) = t then i + 1 else i - 1) =
        if (decide (-i = 1 ∨ -i = 3) == o) = t then -i + 1 else -i - 1 := by decide
  have hg : ∀ a : Fin 3, IsTurnOfEnds (turnEnd a) ∧ ∀ p, turnEnd a (turnEnd a p) = p := by
    unfold IsTurnOfEnds
    decide
  refine numCircles_union_eq (T' := turnTangle a T) (fun _ => rfl) rfl hi.toPerm (hg a).1 (hg a).2
    (fun x => turnDart_turnDart a _) fun d => congrArg (Prod.mk d.1) ?_
  have h := hs (T.oddOver d.1) (s (Fin.natAdd _ d.1)) d.2
  by_cases ha : a = 2
  · subst ha
    rfl
  · simp only [TangleB.PD.isOver, turnTangle, if_neg ha]
    exact h

/-- Mutation keeps the Kauffman bracket. -/
theorem kauffmanBracket_eq {a : Fin 3} {D D' : Diagram.PD} (h : IsMutation a D D') :
    LinkPoly.kauffmanBracket D' = LinkPoly.kauffmanBracket D := by
  obtain ⟨S, T, h1, h2⟩ := h
  refine (LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_of_iso h2).trans
    (Eq.trans ?_ (LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_of_iso h1).symm)
  exact Finset.sum_congr rfl fun s _ => congrArg (_ * _ ^ ·) (numCircles_turnTangle a S T s)

/-- Two diagrams with three crossings, of a trefoil and of its mirror image, that are not related by
a mutation. -/
theorem not_isMutation_trefoil (a : Fin 3) :
    ¬ IsMutation a (numerator (rationalTangle [3])) (numerator (rationalTangle [-3])) := by
  intro h
  have h1 : Example.trefoilLeft.Iso (numerator (rationalTangle [3])) := by decide +kernel
  have h2 : Example.trefoilRight.Iso (numerator (rationalTangle [-3])) := by decide +kernel
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilLeft_ne_trefoilRight
    ((LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_of_iso h1).trans
      ((kauffmanBracket_eq h).symm.trans
        (LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_of_iso h2).symm))

/-! ### The Conway knot and the Kinoshita–Terasaka knot -/

/-- The tangle diagram in the disc: a vertical band of two crossings and one of three crossings side
by side. -/
def bands : PD 2 2 := tangleSum (rationalTangle [0, -2]) (rationalTangle [0, -3])

/-- The tangle diagram with six crossings outside the disc. -/
def outside : PD 2 2 :=
  let edge : (Fin 6 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 6 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    Sum.elim (fun d => (![![.inr endNW, .inl (3, 2), .inl (5, 1), .inl (4, 0)],
        ![.inl (5, 3), .inl (3, 0), .inr endSE, .inl (2, 2)],
        ![.inl (4, 1), .inl (5, 0), .inl (1, 3), .inl (4, 2)],
        ![.inl (1, 1), .inl (5, 2), .inl (0, 1), .inr endSW],
        ![.inl (0, 3), .inl (2, 0), .inl (2, 3), .inr endNE],
        ![.inl (2, 1), .inl (0, 2), .inl (3, 1), .inl (1, 0)]] : Fin 6 → Fin 4 → _) d.1 d.2)
      (Sum.elim ![.inl (3, 3), .inl (1, 2)] ![.inl (0, 0), .inl (4, 3)])
  ⟨6, edge, by decide +kernel, by decide +kernel, fun _ => true, 0,
    PD.isPlanar_of_faceLabels (f := 9) (by decide +kernel) (by decide +kernel) rfl
      (Sum.elim (fun d => (![![0, 1, 2, 3], ![4, 5, 6, 7], ![8, 3, 4, 7], ![6, 5, 2, 1],
        ![0, 3, 8, 7], ![4, 3, 2, 5]] : Fin 6 → Fin 4 → Fin 9) d.1 d.2)
        (Sum.elim ![6, 7] ![1, 0])) (by decide +kernel) (by decide +kernel)
      (Sum.elim (fun d => (![![4, 3, 6, 5], ![4, 3, 2, 5], ![6, 7, 6, 5], ![4, 3, 2, 1],
        ![6, 5, 4, 3], ![6, 5, 4, 5]] : Fin 6 → Fin 4 → ℕ) d.1 d.2)
        (Sum.elim ![0, 1] ![3, 2])) endSW (by decide +kernel)⟩

/-- The diagram of the Conway knot is cut into `outside` and `bands`. -/
theorem iso_conwayKnotDiagram :
    Knot.conwayKnotDiagram.Iso (numerator (tangleSum outside bands)) :=
  ⟨rfl, (⟨![9, 7, 8, 10, 0, 1, 6, 2, 3, 4, 5], ![4, 5, 7, 8, 9, 10, 6, 1, 2, 0, 3],
    by decide, by decide⟩ : Fin 11 ≃ Fin 11), ![1, 3, 1, 1, 0, 0, 1, 0, 0, 0, 0],
    by decide +kernel, by decide +kernel⟩

/-- **The Conway knot and the Kinoshita–Terasaka knot** are mutants: their diagrams are related by
the half turn of the two bands about the vertical axis, and by that about the normal axis. -/
theorem isMutation_conwayKnotDiagram :
    IsMutation 1 Knot.conwayKnotDiagram Knot.kinoshitaTerasakaDiagram ∧
      IsMutation 2 Knot.conwayKnotDiagram Knot.kinoshitaTerasakaDiagram := by
  refine ⟨⟨outside, bands, iso_conwayKnotDiagram, ?_⟩, outside, bands, iso_conwayKnotDiagram, ?_⟩
  · exact ⟨rfl, (⟨![7, 0, 1, 8, 10, 6, 9, 2, 3, 4, 5], ![1, 2, 7, 8, 9, 10, 5, 0, 3, 6, 4],
      by decide, by decide⟩ : Fin 11 ≃ Fin 11), ![2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0],
      by decide +kernel, by decide +kernel⟩
  · exact ⟨rfl, (⟨![6, 0, 1, 10, 8, 7, 9, 2, 3, 4, 5], ![1, 2, 7, 8, 9, 10, 0, 5, 4, 6, 3],
      by decide, by decide⟩ : Fin 11 ≃ Fin 11), ![3, 0, 0, 3, 3, 1, 3, 0, 0, 0, 0],
      by decide +kernel, by decide +kernel⟩

/-- Turned about the horizontal axis the two bands are the same, and the diagram of the Conway knot
is related to itself. -/
theorem isMutation_zero_conwayKnotDiagram :
    IsMutation 0 Knot.conwayKnotDiagram Knot.conwayKnotDiagram :=
  ⟨outside, bands, iso_conwayKnotDiagram, rfl,
    (⟨![9, 6, 10, 8, 0, 1, 7, 2, 3, 4, 5], ![4, 5, 7, 8, 9, 10, 1, 6, 3, 0, 2],
    by decide, by decide⟩ : Fin 11 ≃ Fin 11), ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    by decide +kernel, by decide +kernel⟩

end DiagramMutationSanity

end Published5
