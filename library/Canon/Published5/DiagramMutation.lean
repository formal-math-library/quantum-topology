/-
Conway mutation of link diagrams, on planar diagram codes.
-/
import Canon.Diagram.TangleSum
import Canon.Lemmas.Diagram.TurnPlanar

/-!
# Conway mutation of link diagrams

A circle in the plane meets a link diagram in four points, none of them a crossing.  It cuts the
diagram into a tangle diagram in the disc and a tangle diagram outside.  A mutation turns the tangle
in the disc by a half turn of space about one of three axes and keeps the tangle outside.  When the
disc is a square with the four points at its corners, the axes are the horizontal and the vertical
line through its centre and the normal to the plane.

A tangle diagram with four ends is recorded by a code `TangleB.PD 2 2`.  On the sphere the outside
of the disc is a disc as well, and the diagram is the numerator closure of the sum of the two tangle
diagrams.

## Main definitions

* `Published5.turnTangle a T`: the tangle diagram `T` turned about the `a`-th axis.
* `Published5.IsMutation a D D'`: the diagrams `D` and `D'` are related by a mutation about the
  `a`-th axis.
-/

open TangleB

namespace Published5

/-- The four ends of a tangle diagram under the half turn about the `a`-th axis: the horizontal one
exchanges top and bottom, the vertical one left and right, the normal one opposite corners. -/
def turnEnd : Fin 3 → Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | 0 => Sum.swap
  | 1 => Sum.map Fin.rev Fin.rev
  | 2 => Sum.map Fin.rev Fin.rev ∘ Sum.swap

/-- The darts of a tangle diagram under the half turn about the `a`-th axis.  The turns about the
two axes in the plane turn the picture over, and the order of the darts at a crossing is
reversed. -/
def turnDart (a : Fin 3) {n : ℕ} :
    (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (Prod.map id fun i => if a = 2 then i else -i) (turnEnd a)

theorem turnDart_turnDart (a : Fin 3) {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    turnDart a (turnDart a d) = d := by
  rcases d with ⟨c, i⟩ | p
  · refine congrArg (fun j => Sum.inl (c, j)) ?_
    dsimp only
    split_ifs <;> simp
  · refine congrArg Sum.inr ?_
    revert a p
    decide

/-- The turn about the vertical axis is composed of the two others. -/
theorem turnDart_one {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    turnDart 1 d = turnDart 0 (turnDart 2 d) ∧ turnDart 1 d = turnDart 2 (turnDart 0 d) := by
  rcases d with d | p
  · exact ⟨rfl, rfl⟩
  · refine ⟨congrArg Sum.inr ?_, congrArg Sum.inr ?_⟩ <;> revert p <;> decide

/-- The arcs of the turned tangle diagram are drawn in the strip. -/
theorem isPlanar_turnDart (T : PD 2 2) :
    ∀ a : Fin 3, PD.IsPlanar fun d => turnDart a (T.edge (turnDart a d)) := by
  have hZ : ∀ {n}, turnDart 2 (n := n) =
      Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)) := by
    refine funext fun d => ?_
    rcases d with d | p
    · rfl
    · exact congrArg Sum.inr (by revert p; decide)
  have h0 : PD.IsPlanar fun d => turnDart 0 (T.edge (turnDart 0 d)) :=
    PD.isPlanar_turnX T.edge_edge T.edge_ne T.planar
  have h2 := PD.isPlanar_turnZ T.edge_edge T.edge_ne T.planar
  have h1 := PD.isPlanar_turnZ (fun d => by
    rw [turnDart_turnDart, T.edge_edge, turnDart_turnDart]) (fun d h => T.edge_ne (turnDart 0 d)
      (by rw [← turnDart_turnDart 0 (T.edge _), h])) h0
  rw [← hZ] at h1 h2
  refine Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨?_, h2⟩⟩
  exact (congrArg PD.IsPlanar (funext fun d =>
    (turnDart_one _).2.trans (by rw [← (turnDart_one d).1]; rfl))).mpr h1

/-- The tangle diagram with four ends obtained from the tangle of the diagram `T` by a half turn of
space about the `a`-th axis: `0` is the horizontal `x`-axis and `1` the vertical `y`-axis in the
plane of the diagram, and `2` is the `z`-axis, normal to the plane.  The turns about the two axes in
the plane reflect the picture, and at each crossing the strand that was behind comes to the front.

See more: wehrli-mutation-invariance-khovanov p.2
Convention: `a = 0, 1, 2` is the half turn about the x-, y- and z-axis; the four ends are those of a code `TangleB.PD 2 2`: bottom end points SW, SE, top end points NW, NE; the crossings keep their numbers. -/
def turnTangle (a : Fin 3) (T : PD 2 2) : PD 2 2 where
  numCrossings := T.numCrossings
  edge d := turnDart a (T.edge (turnDart a d))
  edge_edge d := by rw [turnDart_turnDart, T.edge_edge, turnDart_turnDart]
  edge_ne d h := T.edge_ne (turnDart a d) (by rw [← turnDart_turnDart a (T.edge _), h])
  oddOver c := if a = 2 then T.oddOver c else !T.oddOver c
  loops := T.loops
  planar := isPlanar_turnDart T a

/-- The link diagrams `D` and `D'` are related by a **Conway mutation** about the `a`-th axis, that
is by an `x`-, `y`- or `z`-mutation: a circle that meets `D` in four points, none of them a
crossing, cuts it into a tangle diagram `S` outside the disc and a tangle diagram `T` in the disc,
and `D'` is the union of `S` and of `T` turned about the `a`-th axis.  The circle may meet an arc of
the diagram several times.

See more: wehrli-mutation-invariance-khovanov p.2
See more: przytycki-search-different-links p.4
Convention: diagrams on the sphere, given by codes up to relabelling; the outside of the disc is drawn as a tangle on the left of `T`, so the union of `S` and `T` is the numerator closure of their sum. -/
def IsMutation (a : Fin 3) (D D' : Diagram.PD) : Prop :=
  ∃ S T : PD 2 2, D.Iso (Diagram.numerator (Diagram.tangleSum S T)) ∧
    D'.Iso (Diagram.numerator (Diagram.tangleSum S (turnTangle a T)))

end Published5
