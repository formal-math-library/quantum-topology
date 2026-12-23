/-
Tests of virtual link diagrams.
-/
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.CheckerboardColouring
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.StateCircles.TwoCycles
import Canon.Virtual.LinkDiagram

/-!
# Tests of virtual link diagrams

* A diagram without virtual crossings has the states, curves, regions and colourings of its code.
* A virtual crossing carries no over and under.
* The virtual Hopf link: one curve in both states, and no checkerboard colouring.
* A diagram on the torus with two classical and two virtual crossings and a colouring.
-/

namespace Virtual.LinkDiagram

namespace Sanity

open Diagram Diagram.BasicTest Diagram.Example

/-- A code read as a diagram without virtual crossings. -/
def classical (D : PD) : LinkDiagram := ⟨D, fun _ => false, fun _ h => absurd h Bool.false_ne_true⟩

/-- The states of a diagram without virtual crossings are those of its code. -/
def stateEquiv (D : PD) : (classical D).State ≃ D.State where
  toFun s c := s ⟨c, rfl⟩
  invFun s c := s c.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Without virtual crossings the smoothing is that of the code. -/
theorem smooth_classical (D : PD) (s : (classical D).State) (d : D.Dart) :
    (classical D).smooth s d = D.smooth (stateEquiv D s) d :=
  (dif_pos rfl).trans rfl

/-- Without virtual crossings the curves of a state are those of the code. -/
theorem numCircles_classical (D : PD) (s : (classical D).State) :
    (classical D).numCircles s = D.numCircles (stateEquiv D s) := by
  have e : (classical D).smoothPerm s = D.smoothPerm (stateEquiv D s) :=
    Equiv.ext fun d => smooth_classical D s d
  unfold numCircles PD.numCircles
  rw [e]
  rfl

/-- Without virtual crossings the walk around the regions is that of the code. -/
theorem nextCorner_classical (D : PD) (d : D.Dart) :
    (classical D).nextCorner d = D.nextCorner d := rfl

/-- Without virtual crossings the checkerboard colourings are those of the code. -/
theorem isCheckerboardColouring_classical (D : PD) (χ : D.Dart → Bool) :
    (classical D).IsCheckerboardColouring χ ↔ D.IsCheckerboardColouring χ := Iff.rfl

/-- Every diagram without virtual crossings is checkerboard colourable. -/
theorem exists_isCheckerboardColouring_classical (D : PD) :
    ∃ χ, (classical D).IsCheckerboardColouring χ :=
  D.isPlanar.exists_checkerboard

/-- A state chooses at classical crossings alone. -/
theorem card_state (D : LinkDiagram) :
    Fintype.card D.State = 2 ^ Fintype.card D.ClassicalCrossing := by
  simp

/-- At a virtual crossing every state goes straight on. -/
theorem smooth_of_virtual (D : LinkDiagram) (s : D.State) (d : D.code.Dart)
    (h : D.isVirtual d.1 = true) : D.smooth s d = D.code.opp d :=
  dif_neg (by simp [h])

/-- The walk around a region goes straight on at a virtual crossing. -/
theorem nextCorner_of_virtual (D : LinkDiagram) (d : D.code.Dart)
    (h : D.isVirtual (D.code.edge d).1 = true) :
    D.nextCorner d = D.code.opp (D.code.edge d) :=
  if_pos h

/-- The labels over and under that a picture with marks gives: those of the code at a classical
crossing, the fixed ones at a virtual crossing. -/
def markedOver (D : PD) (v : D.Crossing → Bool) (d : D.Dart) : Bool :=
  if v d.1 then decide (d.2 = 0 ∨ d.2 = 2) else D.isOver d

theorem markedOver_rot (D : PD) (v : D.Crossing → Bool) (c : D.Crossing) (i : ZMod 4) :
    markedOver D v (c, i + 1) = !markedOver D v (c, i) := by
  have key : ∀ j : ZMod 4, decide (j + 1 = 0 ∨ j + 1 = 2) = !decide (j = 0 ∨ j = 2) := by decide
  unfold markedOver
  cases v c
  · simpa using D.isOver_rot c i
  · simpa using key i

/-- Every picture with every double point marked classical or virtual is a virtual link diagram,
with its over strands at the classical crossings. -/
theorem exists_marked (D : PD) (v : D.Crossing → Bool) :
    ∃ L : LinkDiagram, ∃ h : L.code.numCrossings = D.numCrossings, L.code.loops = D.loops ∧
      (∀ c, L.isVirtual c = v (c.cast h)) ∧
        (∀ d, Prod.map (Fin.cast h) id (L.code.edge d) = D.edge (d.1.cast h, d.2)) ∧
          ∀ d, L.isVirtual d.1 = false → L.code.isOver d = D.isOver (d.1.cast h, d.2) :=
  ⟨⟨{ D with isOver := markedOver D v, isOver_rot := markedOver_rot D v }, v,
      fun c hc => by simp [PD.oddOver, markedOver, hc]; decide⟩,
    rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun d hd => by
      show markedOver D v d = _
      simp [markedOver, show v d.1 = false from hd]⟩

/-- A virtual crossing carries no over and under: one picture with one set of marks and one over
strand at each classical crossing is one virtual link diagram. -/
theorem eq_of_same_picture {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    [Fact (IsPlanarPairing edge)] {h₁ : ∀ d, edge (edge d) = d} {h₂ : ∀ d, edge d ≠ d}
    {o o' : Fin n × ZMod 4 → Bool} {r : ∀ c i, o (c, i + 1) = !o (c, i)}
    {r' : ∀ c i, o' (c, i + 1) = !o' (c, i)} {l : ℕ} {v : Fin n → Bool}
    {k : ∀ c, v c = true → (PD.mk n edge h₁ h₂ o r l).oddOver c = false}
    {k' : ∀ c, v c = true → (PD.mk n edge h₁ h₂ o' r' l).oddOver c = false}
    (hc : ∀ d, v d.1 = false → o d = o' d) :
    LinkDiagram.mk (PD.mk n edge h₁ h₂ o r l) v k =
      LinkDiagram.mk (PD.mk n edge h₁ h₂ o' r' l) v k' := by
  have e : o = o' := funext fun d => by
    cases hv : v d.1
    · exact hc d hv
    · have a := PD.isOver_eq (PD.mk n edge h₁ h₂ o r l) d.1 d.2
      have b := PD.isOver_eq (PD.mk n edge h₁ h₂ o' r' l) d.1 d.2
      rw [k _ hv] at a
      rw [k' _ hv] at b
      exact a.trans b.symm
  subst e
  rfl

/-- The virtual Hopf link: two circles meeting at one classical and one virtual crossing. -/
def virtualHopf : LinkDiagram :=
  ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd ![true, false], PD.overOfOdd_rot _, 0⟩,
    ![false, true], by decide +kernel⟩

/-- Both states of the virtual Hopf link have one curve. -/
theorem numCircles_virtualHopf : ∀ s : virtualHopf.State, virtualHopf.numCircles s = 1 := by
  decide +kernel

/-- The virtual Hopf link has two states, though its picture has two double points. -/
theorem card_state_virtualHopf : Fintype.card virtualHopf.State = 2 := by decide +kernel

/-- The virtual Hopf link is not checkerboard colourable. -/
theorem not_colourable_virtualHopf :
    ∀ χ : virtualHopf.code.Dart → Bool, ¬ virtualHopf.IsCheckerboardColouring χ := by
  decide +kernel

/-- A curve crossing itself at one virtual crossing. -/
def virtualCurl : LinkDiagram := ⟨curl false, fun _ => true, by decide +kernel⟩

/-- A virtual curl is one curve in its only state. -/
theorem numCircles_virtualCurl : ∀ s : virtualCurl.State, virtualCurl.numCircles s = 1 := by
  decide +kernel

/-- A virtual curl lies on the sphere and is colourable. -/
theorem colourable_virtualCurl : ∃ χ : virtualCurl.code.Dart → Bool,
    virtualCurl.IsCheckerboardColouring χ := by
  decide +kernel

/-- There are diagrams all of whose double points are virtual. -/
theorem exists_onlyVirtual :
    ∃ D : LinkDiagram, 0 < D.code.numCrossings ∧ ∀ c, D.isVirtual c = true :=
  ⟨virtualCurl, Nat.one_pos, fun _ => rfl⟩

/-- A diagram may have several components, classical and virtual crossings among them. -/
theorem exists_twoComponents :
    ∃ D : LinkDiagram, D.code.numComponentsB = 2 ∧ (∃ c, D.isVirtual c = false) ∧
      ∃ c, D.isVirtual c = true :=
  ⟨virtualHopf, by decide +kernel, ⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩

/-- Classical link diagrams are virtual link diagrams. -/
theorem exists_onlyClassical :
    ∃ D : LinkDiagram, 0 < D.code.numCrossings ∧ ∀ c, D.isVirtual c = false :=
  ⟨classical (hopf 0), Nat.succ_pos 1, fun _ => rfl⟩

/-- Circles without crossings add curves to a state. -/
theorem numCircles_circles (k : ℕ) (s : (classical (circles k)).State) :
    (classical (circles k)).numCircles s = k := by
  rw [numCircles_classical]
  exact BasicTest.numCircles_circles k _

/-- The arcs of the example on the torus. -/
def torusEdge (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  (![![(2, 0), (2, 3), (3, 0), (3, 3)], ![(2, 1), (3, 2), (3, 1), (2, 2)],
    ![(0, 0), (1, 0), (1, 3), (0, 1)], ![(0, 2), (1, 2), (1, 1), (0, 3)]] :
    Fin 4 → Fin 4 → Fin 4 × ZMod 4) d.1 d.2

instance isPlanarPairing_torusEdge : Fact (IsPlanarPairing torusEdge) := ⟨by decide +kernel⟩

/-- A picture with the classical crossings `0`, `1` and the virtual crossings `2`, `3`; on its
surface, a torus, it has two regions. -/
def torusDiagram : LinkDiagram :=
  ⟨⟨4, torusEdge, by decide +kernel, by decide +kernel,
      PD.overOfOdd ![true, false, false, false], PD.overOfOdd_rot _, 0⟩,
    ![false, false, true, true], by decide +kernel⟩

/-- The black sides of the example on the torus. -/
def torusColouring (d : torusDiagram.code.Dart) : Bool :=
  if torusDiagram.isVirtual d.1 then decide (d.2 = 2 ∨ d.2 = 3) else decide (d.2 = 0 ∨ d.2 = 2)

/-- The example on the torus is colourable. -/
theorem isCheckerboardColouring_torus :
    torusDiagram.IsCheckerboardColouring torusColouring := by
  decide +kernel

/-- An end of a strand in the example on the torus. -/
def torusDart (c : Fin 4) (i : ZMod 4) : torusDiagram.code.Dart := (c, i)

/-- The walk around the black region of the example passes all four black corners at the classical
crossings and returns after eight steps. -/
theorem nextCorner_torus :
    (torusDiagram.nextCorner ^ 2) (torusDart 0 0) = torusDart 1 0 ∧
      (torusDiagram.nextCorner ^ 8) (torusDart 0 0) = torusDart 0 0 := by
  decide +kernel

/-- The states of the example on the torus have two curves when the two smoothings agree and one
otherwise. -/
theorem numCircles_torus : ∀ s : torusDiagram.State,
    torusDiagram.numCircles s = if s ⟨(0 : Fin 4), rfl⟩ = s ⟨(1 : Fin 4), rfl⟩ then 2 else 1 := by
  decide +kernel

/-- The regions of a colouring are constant in colour along the whole walk. -/
theorem colour_pow {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) (d : D.code.Dart) :
    ∀ n : ℕ, χ ((D.nextCorner ^ n) d) = χ d
  | 0 => rfl
  | n + 1 => by rw [pow_succ', Equiv.Perm.mul_apply, hχ.1, colour_pow hχ d n]

/-- The opposite colouring is a colouring. -/
theorem isCheckerboardColouring_not {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) : D.IsCheckerboardColouring fun d => !χ d :=
  ⟨fun d => congrArg (!·) (hχ.1 d), fun d => congrArg (!·) (hχ.2 d)⟩

/-- One colour for all regions is no checkerboard colouring of a diagram with a crossing. -/
theorem not_isCheckerboardColouring_const (D : LinkDiagram) (c : D.code.Crossing) (b : Bool) :
    ¬ D.IsCheckerboardColouring fun _ => b := fun h => by
  have h1 := h.2 (c, 0)
  cases b <;> simp at h1

/-- The curves of a state are the classes of ends joined by arcs and by the pairing of the state,
together with the components that meet no crossing. -/
theorem numCircles_eq (D : LinkDiagram) (s : D.State) :
    D.numCircles s =
      Nat.card (Quotient (Relation.EqvGen.setoid fun x y => y = D.code.edge x ∨
        y = D.smooth s x)) + D.code.loops := by
  have h1 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i ∧ i + 2 ≠ i := by decide
  have h2 : ∀ d : D.code.Dart, D.smooth s d ≠ d := by
    intro d
    by_cases hd : D.isVirtual d.1 = false
    · rw [show D.smooth s d = D.code.smooth (fun _ => s ⟨d.1, hd⟩) d from dif_pos hd, PD.smooth]
      split
      · exact fun h => (h1 d.2).1 (congrArg Prod.snd h)
      · exact fun h => (h1 d.2).2.1 (congrArg Prod.snd h)
    · rw [show D.smooth s d = D.code.opp d from dif_neg hd]
      exact fun h => (h1 d.2).2.2 (congrArg Prod.snd h)
  have h := StateCircles.card_sameCycle_quotient (α := D.code.edgePerm) (τ := D.smoothPerm s)
    D.code.edge_edge D.code.edge_ne (D.smooth_involutive s) h2
  unfold numCircles
  rw [numCycles_eq_card, h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- Every state of a diagram that is not empty has a curve. -/
theorem numCircles_pos (D : LinkDiagram) (s : D.State)
    (h : 0 < D.code.numCrossings ∨ 0 < D.code.loops) : 0 < D.numCircles s := by
  rw [numCircles_eq]
  rcases h with h | h
  · have : Nonempty (Quotient (Relation.EqvGen.setoid fun x y => y = D.code.edge x ∨
        y = D.smooth s x)) := ⟨Quotient.mk _ ((⟨0, h⟩, 0) : D.code.Dart)⟩
    exact Nat.lt_add_right _ Nat.card_pos
  · omega

/-- Two circles of the plane cannot meet in just one point: the pairing of the opposite ends of one
crossing, which gives the classical crossing of the virtual Hopf link by itself, is no picture in
the plane. -/
theorem not_isPlanarPairing_opp :
    ¬ IsPlanarPairing (fun d : Fin 1 × ZMod 4 => (d.1, d.2 + 2)) := by
  decide +kernel

/-- The virtual Hopf link has two components. -/
theorem numComponents_virtualHopf : virtualHopf.code.numComponentsB = 2 := by decide +kernel

/-- The virtual trefoil: the trefoil diagram with one of its crossings made virtual. -/
def virtualTrefoil : LinkDiagram :=
  ⟨⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd ![false, true, true],
      PD.overOfOdd_rot _, 0⟩, ![true, false, false], by decide +kernel⟩

/-- The virtual trefoil is a knot. -/
theorem numComponents_virtualTrefoil : virtualTrefoil.code.numComponentsB = 1 := by decide +kernel

/-- On the trefoil diagram without virtual crossings the over ends colour the regions; made
virtual at one crossing it has no checkerboard colouring at all. -/
theorem trefoil_colouring :
    (classical (trefoil true)).IsCheckerboardColouring (trefoil true).isOver ∧
      ∀ χ : virtualTrefoil.code.Dart → Bool, ¬ virtualTrefoil.IsCheckerboardColouring χ := by
  refine ⟨(isCheckerboardColouring_classical _ _).2 (by decide +kernel), fun χ hχ => ?_⟩
  have key : ∃ d : virtualTrefoil.code.Dart, ∃ n : Fin 13,
      (virtualTrefoil.nextCorner ^ n.val) d = virtualTrefoil.code.edge d ∨
      (virtualTrefoil.nextCorner ^ n.val) (virtualTrefoil.code.edge d) = d := by
    decide +kernel
  obtain ⟨d, n, hn⟩ := key
  rcases hn with hn | hn
  · have h1 := colour_pow hχ d n.val
    rw [hn, hχ.2] at h1
    simp at h1
  · have h1 := colour_pow hχ (virtualTrefoil.code.edge d) n.val
    rw [hn, hχ.2] at h1
    simp at h1

/-- Around a classical crossing the four corners are black and white in turn. -/
theorem corners_alternate {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) (c : D.code.Crossing) (hc : D.isVirtual c = false) :
    χ (c, 1) = !χ (c, 0) ∧ χ (c, 2) = χ (c, 0) ∧ χ (c, 3) = !χ (c, 0) := by
  have h := hχ.apply_add_one hc
  have h1 : χ (c, 1) = !χ (c, 0) := h 0
  have h2 : χ (c, 2) = !χ (c, 1) := h 1
  have h3 : χ (c, 3) = !χ (c, 2) := h 2
  refine ⟨h1, ?_, ?_⟩ <;> simp [h1, h2, h3]

end Sanity

end Virtual.LinkDiagram
