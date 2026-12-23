import Canon.Published3.Virtual.GaussOfDiagram
import Canon.Published3.Virtual.DiagramOfGauss.Sanity
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.GaussDiagram.RawCode
import Canon.Lemmas.GaussDiagram.ToLinkGauss

/-!
# Tests of the Gauss diagram of an oriented link diagram

* The virtual link diagram of the Gauss diagram is the given diagram, and its circles are the
  components.
* For the code of a plane diagram it is the Gauss diagram of the plane diagram.
* Closed braids: two strands with equal crossings, the trefoil, the figure-eight knot, a circle with
  two curls, and two circles without crossings.
-/

namespace Published3

open Diagram GaussDiagram LinkGaussDiagram

variable {P : PD} {o : P.Orientation}

theorem isOver_opp (d : P.Dart) : P.isOver (P.opp d) = P.isOver d := by
  have key : ∀ i : ZMod 4, i + 2 = i + 1 + 1 := by decide
  have h : P.isOver (d.1, d.2 + 1 + 1) = P.isOver d :=
    (P.isOver_rot d.1 (d.2 + 1)).trans (by rw [P.isOver_rot, Bool.not_not])
  rwa [← key] at h

/-- The passage after the one that leaves its crossing at the dart `d` is that of the dart at the
other end of the arc. -/
theorem next_of_out {d : P.Dart} (h : o.out d = true) :
    (gaussDiagramOf P o).next (d.1, !P.isOver d) = ((P.edge d).1, !P.isOver (P.edge d)) := by
  have h1 : (passageEquiv P o).symm (d.1, !P.isOver d) = ⟨d, h⟩ :=
    (passageEquiv P o).symm_apply_apply ⟨d, h⟩
  rw [← isOver_opp (P.edge d)]
  exact congrArg (fun x : {d : P.Dart // o.out d = true} =>
    ((P.edge x.1).1, !P.isOver (P.opp (P.edge x.1)))) h1

/-- **The diagram has the Gauss diagram.** -/
theorem hasGaussDiagram_gaussDiagramOf :
    HasGaussDiagram (AbstractLinkDiagram.Sanity.ofOriented P o) (gaussDiagramOf P o) := by
  refine ⟨rfl, Equiv.refl _, fun c => ?_, fun p i ho hi => ?_⟩
  · change P.sign o c = ((if P.sign o c = 1 then 1 else -1 : ℤˣ) : ℤ)
    unfold PD.sign
    split_ifs <;> simp_all
  · have h := next_of_out (P := P) (o := o) (d := (p.1, i)) ho
    have hp : (p.1, !P.isOver (p.1, i)) = p := Prod.ext rfl (by
      change (!P.isOver (p.1, i)) = p.2
      have hi' : P.isOver (p.1, i) = !p.2 := hi
      rw [hi', Bool.not_not])
    rw [hp] at h
    rw [h]
    exact ⟨rfl, (Bool.not_not _).symm⟩

/-- **The diagram is recovered from the Gauss diagram.** -/
theorem sameDirected_toLinkDiagram_gaussDiagramOf :
    SameDirected (AbstractLinkDiagram.Sanity.ofOriented P o)
      (toLinkDiagram (gaussDiagramOf P o)) :=
  hasGaussDiagram_gaussDiagramOf.sameDirected (hasGaussDiagram_toLinkDiagram _)

/-- **The circles of the Gauss diagram are the components of the link.** -/
theorem numCircles_gaussDiagramOf : (gaussDiagramOf P o).numCircles = P.numComponentsB := by
  obtain ⟨hl, φ, r, he, -⟩ := sameDirected_toLinkDiagram_gaussDiagramOf (P := P) (o := o)
  rw [← numComponents_toLinkDiagram, ← AbstractLinkDiagram.Sanity.numComponents_ofPD]
  refine (congrArg₂ (fun a b => a / 2 + b) ?_ hl).symm
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  refine Equiv.Perm.card_cycles_eq_of_equiv (φ.prodShear fun c => Equiv.addRight (r c))
    fun d => ?_
  refine Eq.trans ?_ (congrArg (AbstractLinkDiagram.Sanity.across _) (he d.1 d.2)).symm
  exact Prod.ext rfl (add_right_comm (P.edge d).2 2 (r (P.edge d).1))

/-! ### Plane diagrams -/

theorem not_isOver_eq {k : ℕ} (G : GaussDiagramB k) (d : G.rawCode.Dart) :
    (d.1, !G.rawCode.isOver d) = G.positiveSwap (d.1, RawPD.dartStrand d.2) := by
  have key : ∀ (s : ℤˣ) (i : ZMod 4), (!(decide (i = 1 ∨ i = 3) == decide (s ≠ 1))) =
      if s = 1 then decide (i = 1 ∨ i = 3) else !decide (i = 1 ∨ i = 3) := by decide
  exact Prod.ext rfl (key (G.sign d.1) d.2)

/-- **The Gauss diagram of the code of a plane diagram is the Gauss diagram of the plane
diagram.** -/
theorem isIso_toLinkGauss {k : ℕ} {D : PlaneDiagram k} {G : GaussDiagramB k}
    (hP : P.Presents o D) (hG : D.HasGaussDiagram G) :
    IsIso (gaussDiagramOf P o) G.toLinkGauss := by
  obtain ⟨comp, par, hm⟩ := hP
  obtain ⟨comp', par', hm'⟩ := GaussDiagramB.isMarking_rawCode hG
  obtain ⟨hl, e, r, he, hi, ho⟩ := PD.exists_relabelling_of_marking
    (P' := G.rawCode.toPD (GaussDiagramB.isPlanar_rawCode hG))
    (o' := ⟨G.rawCodeOrientation.out, G.rawCodeOrientation.out_edge, G.rawCodeOrientation.out_opp,
      G.rawCodeOrientation.loopDir⟩) hm hm'
  refine ⟨e, fun c => ?_, fun p => ?_, hl⟩
  · have key : ∀ (s : ℤˣ) (j : ZMod 4), s = if (if (RawPD.dartLeaves (0 + j) ==
        RawPD.dartLeaves (1 + j)) != (decide (1 + j = 1 ∨ 1 + j = 3) == decide (s ≠ 1))
        then (1 : ℤ) else -1) = 1 then 1 else -1 := by decide
    have h0 : RawPD.dartLeaves (0 + r c) = o.out (c, 0) := ho c 0
    have h1 : RawPD.dartLeaves (1 + r c) = o.out (c, 1) := ho c 1
    have h2 : (decide (1 + r c = 1 ∨ 1 + r c = 3) == decide (G.sign (e c) ≠ 1)) =
      P.isOver (c, 1) := hi c 1
    refine (key (G.sign (e c)) (r c)).trans ?_
    rw [h0, h1, h2]
    rfl
  · obtain ⟨⟨⟨c, i⟩, hd⟩, rfl⟩ := (passageEquiv P o).surjective p
    have h1 : RawPD.dartLeaves (i + r c) = true := (ho c i).trans hd
    have h2 : (e c, !P.isOver (c, i)) = G.positiveSwap (e c, RawPD.dartStrand (i + r c)) := by
      rw [← not_isOver_eq G (e c, i + r c)]
      exact Prod.ext rfl (congrArg not (hi c i).symm)
    have h3 : (e (P.edge (c, i)).1, !P.isOver (P.edge (c, i))) =
        G.positiveSwap ((G.rawCode.edge (e c, i + r c)).1,
          RawPD.dartStrand (G.rawCode.edge (e c, i + r c)).2) := by
      rw [← not_isOver_eq]
      have h5 : G.rawCode.edge (e c, i + r c) = (e (P.edge (c, i)).1, _) := he c i
      rw [h5]
      exact Prod.ext rfl (congrArg not (hi _ _).symm)
    have h4 : G.rawCode.edge (e c, i + r c) = RawPD.passageDart (G.positiveSwap (G.next
        (G.positiveSwap (e c, RawPD.dartStrand (i + r c))))) false := if_pos h1
    rw [h4, RawPD.passage_passageDart, ← h2] at h3
    have h5 : ∀ q, G.positiveSwap (G.positiveSwap q) = q := G.positiveSwap.left_inv
    rw [h5] at h3
    exact h3.symm.trans (congrArg (Prod.map e id) (next_of_out hd)).symm

/-! ### Closed braids -/

/-- The closure of a braid word on two strands with equal letters: along the strands the crossings
follow each other in the order of the word, and after a passage on the upper strand comes one on the
lower strand, and conversely. -/
theorem next_gaussDiagramOf_twoStrand (w : List (Fin (2 - 1) × Bool)) (b c : Bool)
    (hw : ∀ i, (w.get i).2 = b) (j : Fin w.length) :
    (gaussDiagramOf (Braid.closureDiagram w) (Braid.closureOrientation w)).next (j, c) =
      ((List.finRange w.length).formPerm j, !c) := by
  have h1 : ∀ i : Fin w.length, (w.get i).1.val = 0 := fun i => by omega
  have h2 : ∀ p < 2, Braid.nextLetterAt w p = (List.finRange w.length).formPerm := fun p hp => by
    refine congrArg List.formPerm (List.filter_eq_self.2 fun i _ => decide_eq_true ?_)
    rw [h1]
    omega
  have h3 : ∀ e i : ZMod 4, (Braid.closureOrientation w).out (j, e) = true →
      (decide (e = 1 ∨ e = 3) == b) = !c → (decide (i = 1 ∨ i = 3) == b) = c →
      Braid.closureEdge w (j, e) = ((List.finRange _).formPerm j, i) →
      (gaussDiagramOf (Braid.closureDiagram w) (Braid.closureOrientation w)).next (j, c) =
        ((List.finRange _).formPerm j, !c) := fun e i ho h0 h1 he => by
    have h := next_of_out ho
    have h4 : (Braid.closureDiagram w).isOver (j, e) = !c :=
      (congrArg (_ == ·) (hw j)).trans h0
    have h5 : (Braid.closureDiagram w).isOver ((Braid.closureDiagram w).edge (j, e)) = c :=
      (congrArg (Braid.closureDiagram w).isOver he).trans ((congrArg (_ == ·) (hw _)).trans h1)
    rw [h4, h5, Bool.not_not] at h
    exact h.trans (congrArg (·, !c) (congrArg Prod.fst he))
  have h6 : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 := by decide
  rcases Bool.eq_or_eq_not c b with rfl | rfl
  · refine h3 0 1 rfl (by cases c <;> decide) (by cases c <;> decide) ?_
    simp [Braid.closureEdge, Braid.dartPosition, Braid.dartAt, h2]
  · refine h3 3 2 rfl (by cases b <;> decide) (by cases b <;> decide) ?_
    simp [Braid.closureEdge, Braid.dartPosition, Braid.dartAt, h2, h6]

/-- The right-handed trefoil as the closure of a braid on two strands with three equal letters: the
arrow ends of the crossings `0`, `1`, `2` follow each other, tails and heads in turn. -/
theorem isIso_gaussDiagramOf_trefoil : IsIso
    (gaussDiagramOf (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
      (Braid.closureOrientation _))
    ⟨3, List.formPerm [(0, false), (1, true), (2, false), (0, true), (1, false), (2, true)],
      fun _ => 1, 0⟩ :=
  ⟨Equiv.refl _, by decide, by decide, rfl⟩

theorem isIso_gaussDiagramOf_figureEight : IsIso
    (gaussDiagramOf (Braid.closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)])
      (Braid.closureOrientation _))
    ⟨4, List.formPerm [(0, false), (2, true), (3, false), (1, true), (2, false), (0, true),
      (1, false), (3, true)], ![1, -1, 1, -1], 0⟩ :=
  ⟨Equiv.refl _, by decide, by decide, rfl⟩

/-- A circle with two curls of opposite signs: on both the upper strand is passed first. -/
theorem isIso_gaussDiagramOf_curls : IsIso
    (gaussDiagramOf (Braid.closureDiagram (n := 3) [(0, true), (1, false)])
      (Braid.closureOrientation _))
    ⟨2, List.formPerm [(0, false), (0, true), (1, false), (1, true)], ![1, -1], 0⟩ :=
  ⟨Equiv.refl _, by decide, by decide, rfl⟩

/-- The closure of the trivial braid on two strands: two circles without arrows. -/
theorem isIso_gaussDiagramOf_unlink : IsIso
    (gaussDiagramOf (Braid.closureDiagram (n := 2) []) (Braid.closureOrientation _)) (circles 2) :=
  ⟨Equiv.refl _, by decide, by decide, rfl⟩

end Published3
