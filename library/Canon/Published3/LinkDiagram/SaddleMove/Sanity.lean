/-
Tests for saddle moves of oriented link diagrams.
-/
import Canon.Published3.LinkDiagram.SaddleMove
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.SaddleBridge
import Canon.Lemmas.Diagram.SaddleLabels
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.LinkPoly.Iso

/-!
# Tests for saddle moves

* A saddle move can be undone by a saddle move, and it does not depend on the labelling of the
  diagrams.
* A saddle move keeps the crossings and their signs, and it changes the number of components by
  exactly one.
* Two plane diagrams that differ by a saddle in a round disc have codes that differ by a saddle
  move.
* Two disjoint circles are merged into one circle; the Hopf link is merged into an unknot.
* A saddle move never leads from an unknot to an unknot.
-/

namespace Published3.LinkDiagram

open Diagram Diagram.Example

/-- The relation `PD.IsoCarrying` for equal codes. -/
private theorem isoCarrying_congr {D D' E : PD} (h : D = D') {dir : Fin D.numCrossings × ZMod 4 → Bool}
    {dir' : Fin D'.numCrossings × ZMod 4 → Bool} {dirE : E.Dart → Bool}
    (hdir : HEq dir dir') (hE : PD.IsoCarrying D E dir dirE) : PD.IsoCarrying D' E dir' dirE := by
  subst h
  cases hdir
  exact hE

/-- Property. A saddle move can be undone by a saddle move. -/
theorem IsSaddleMove.symm {X Y : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y) :
    IsSaddleMove Y X := by
  obtain ⟨Q, c, dir, hX, hY⟩ := h
  exact ⟨Q.crossingChange c, c, dir,
    isoCarrying_congr (Q.resolve_crossingChange c false).symm HEq.rfl hY,
    isoCarrying_congr (Q.resolve_crossingChange c true).symm HEq.rfl hX⟩

/-- Property. Relabelling the two diagrams keeps the relation. -/
theorem IsSaddleMove.of_isoCarrying {X Y X' Y' : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y)
    (hX : PD.IsoCarrying X.1 X'.1 X.2.out X'.2.out) (hY : PD.IsoCarrying Y.1 Y'.1 Y.2.out Y'.2.out) :
    IsSaddleMove X' Y' := by
  obtain ⟨Q, c, dir, h0, h1⟩ := h
  exact ⟨Q, c, dir, h0.trans hX, h1.trans hY⟩

/-- The two smoothings of a saddle move with the directions of the strands, as oriented codes. -/
private theorem IsSaddleMove.exists_orientation {X Y : Σ D : PD, D.Orientation}
    (h : IsSaddleMove X Y) :
    ∃ (Q : PD) (c : Q.Crossing) (o₀ : (Q.resolve c false).Orientation)
      (o₁ : (Q.resolve c true).Orientation), o₁.out = o₀.out ∧
      PD.IsoCarrying (Q.resolve c false) X.1 o₀.out X.2.out ∧
      PD.IsoCarrying (Q.resolve c true) Y.1 o₁.out Y.2.out := by
  have key : ∀ (D : PD) (dir : D.Dart → Bool) (Z : Σ D : PD, D.Orientation),
      PD.IsoCarrying D Z.1 dir Z.2.out → ∃ o : D.Orientation, o.out = dir := by
    intro D dir Z hZ
    obtain ⟨hl, e, r, he, -, hd⟩ := hZ
    refine ⟨⟨dir, fun d => ?_, fun d => ?_, fun _ => false⟩, rfl⟩
    · rw [← hd, ← hd, ← he d.1 d.2, Z.2.out_edge]
    · rw [← hd, ← hd, ← Z.2.out_opp]
      exact congrArg _ (Prod.ext rfl (add_right_comm _ _ _))
  obtain ⟨Q, c, dir, h0, h1⟩ := h
  obtain ⟨o₀, ho₀⟩ := key _ _ _ h0
  obtain ⟨o₁, ho₁⟩ := key _ _ _ h1
  exact ⟨Q, c, o₀, o₁, ho₁.trans ho₀.symm, ho₀ ▸ h0, ho₁ ▸ h1⟩

/-- Property. A saddle move keeps the number of crossings. -/
theorem IsSaddleMove.numCrossings_eq {X Y : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y) :
    X.1.numCrossings = Y.1.numCrossings := by
  obtain ⟨Q, c, dir, h0, h1⟩ := h
  exact h0.numCrossings_eq.symm.trans h1.numCrossings_eq

/-- Property. A saddle move keeps the signs of the crossings: the two diagrams have equally many
positive crossings and equally many negative ones, and so the same writhe. -/
theorem IsSaddleMove.writhe_eq {X Y : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y) :
    X.1.writhe X.2 = Y.1.writhe Y.2 := by
  obtain ⟨Q, c, o₀, o₁, ho, h0, h1⟩ := h.exists_orientation
  rw [h0.writhe_eq, h1.writhe_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold PD.sign
  rw [ho]
  rfl

/-- Property. A saddle move changes the number of components by one: it merges two components or
splits one. -/
theorem IsSaddleMove.numComponents {X Y : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y) :
    X.1.numComponentsB = Y.1.numComponentsB + 1 ∨ Y.1.numComponentsB = X.1.numComponentsB + 1 := by
  obtain ⟨Q, c, o₀, o₁, ho, h0, h1⟩ := h.exists_orientation
  rw [← h0.iso.numComponents_eq, ← h1.iso.numComponents_eq]
  exact PD.numComponents_resolve_false_true (KhovanovB.isMergeSplit_of_isPlanar Q.isPlanar) o₀ o₁ ho

/-- Property. Two plane diagrams that differ by a saddle in a round disc have codes that differ by
a saddle move. -/
theorem exists_isSaddleMove_of_isSaddleIn {n n' : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r) :
    ∃ X Y : Σ P : PD, P.Orientation, X.1.Presents X.2 D ∧ Y.1.Presents Y.2 D' ∧
      IsSaddleMove X Y := by
  obtain ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, -⟩ :=
    PlaneDiagram.exists_saddleCode_of_isSaddleIn (Or.inl h)
  obtain ⟨o₀, ho₀⟩ := hm.exists_orientation false
  obtain ⟨o₁, ho₁⟩ := hm'.exists_orientation true
  refine ⟨⟨_, o₀⟩, ⟨_, o₁⟩, ⟨_, _, hm.isMarking_resolve ha0 o₀ ho₀⟩,
    ⟨_, _, hm'.isMarking_resolve ha1 o₁ ho₁⟩, Q, c, out, ?_, ?_⟩
  · have : o₀.out = fun d => out (Q.resolveDart c false d) := funext ho₀
    rw [← this]
    exact PD.IsoCarrying.refl _ _
  · have : o₁.out = fun d => out (Q.resolveDart c true d) := funext ho₁
    rw [← this]
    exact PD.IsoCarrying.refl _ _

/-- Example. Two disjoint circles are merged into one circle, whatever their directions. -/
theorem isSaddleMove_unlink_two_unknot (o : (unlink 2).Orientation) (o' : unknot.Orientation) :
    IsSaddleMove ⟨unlink 2, o⟩ ⟨unknot, o'⟩ :=
  ⟨kink, (0 : Fin 1), fun _ => true,
    ⟨rfl, Equiv.refl (Fin 0), fun _ => 0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩,
    ⟨rfl, Equiv.refl (Fin 0), fun _ => 0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩⟩

/-- The arcs of a diagram of the unknot with two curls: at each of the two crossings one arc
returns to the crossing that it leaves, and two arcs join the crossings. -/
def twoCurlsEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 1)
  | (1, 1) => (1, 0)
  | (1, 2) => (0, 1)
  | (1, 3) => (0, 0)

/-- The arcs of the diagram with two curls are drawn in the plane. -/
local instance : Fact (IsPlanarPairing twoCurlsEdge) := ⟨by decide⟩

/-- The diagram of the unknot with two negative curls. -/
def twoCurls : PD :=
  ⟨2, twoCurlsEdge, by decide, by decide, PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

/-- A direction of the diagram of the unknot with two negative curls. -/
def twoCurlsOrientation : twoCurls.Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 1 else 3, by decide, by decide, fun i => i.elim0⟩

/-- Example. A band between the two components of the Hopf link with two negative crossings merges
them into an unknot, drawn with two negative curls. -/
theorem isSaddleMove_hopf_twoCurls :
    IsSaddleMove ⟨hopf, hopfOrientationNeg⟩ ⟨twoCurls, twoCurlsOrientation⟩ :=
  ⟨trefoilRight, (0 : Fin 3), outOf fun c => if c.1 = 1 then 1 else 3, by decide +kernel,
    by decide +kernel⟩

/-- Value. Both curls are negative, in either direction of the strand. -/
theorem writhe_twoCurls (o : twoCurls.Orientation) : twoCurls.writhe o = -2 := by
  have key : ∀ f : Fin 2 × ZMod 4 → Bool, (∀ d, f (twoCurlsEdge d) = !f d) →
      (∀ d : Fin 2 × ZMod 4, f (d.1, d.2 + 2) = !f d) →
      (f (0, 0) == f (0, 1)) = false ∧ (f (1, 0) == f (1, 1)) = false := by
    intro f h1 h2
    have a1 : f (0, 3) = !f (0, 2) := h1 (0, 2)
    have a2 : f (0, 2) = !f (0, 0) := h2 (0, 0)
    have a3 : f (0, 3) = !f (0, 1) := h2 (0, 1)
    have a4 : f (1, 1) = !f (1, 0) := h1 (1, 0)
    refine ⟨?_, ?_⟩
    · revert a1 a2 a3
      cases f (0, 0) <;> cases f (0, 1) <;> cases f (0, 2) <;> cases f (0, 3) <;> decide
    · rw [a4]
      cases f (1, 0) <;> rfl
  obtain ⟨k0, k1⟩ := key o.out o.out_edge o.out_opp
  have h0 : twoCurls.sign o (0 : Fin 2) = -1 :=
    congrArg (fun b : Bool => if (b != false) = true then (1 : ℤ) else -1) k0
  have h1 : twoCurls.sign o (1 : Fin 2) = -1 :=
    congrArg (fun b : Bool => if (b != false) = true then (1 : ℤ) else -1) k1
  have h : twoCurls.writhe o = twoCurls.sign o (0 : Fin 2) + twoCurls.sign o (1 : Fin 2) :=
    Fin.sum_univ_two _
  rw [h, h0, h1]
  rfl

/-- Non-example. With the directions for which its two crossings are positive, the Hopf link is not
led to the diagram with two negative curls by any saddle move. -/
theorem not_isSaddleMove_hopf_twoCurls (o : twoCurls.Orientation) :
    ¬ IsSaddleMove ⟨hopf, hopfOrientation⟩ ⟨twoCurls, o⟩ := by
  intro h
  have h1 : hopf.writhe hopfOrientation = 2 := by decide
  have h2 : hopf.writhe hopfOrientation = twoCurls.writhe o := h.writhe_eq
  rw [h1, writhe_twoCurls] at h2
  exact absurd h2 (by decide)

/-- Non-example. A saddle move does not lead from an unknot to an unknot. -/
theorem not_isSaddleMove_unknot (o o' : unknot.Orientation) :
    ¬ IsSaddleMove ⟨unknot, o⟩ ⟨unknot, o'⟩ := by
  intro h
  have h' : unknot.numComponentsB = unknot.numComponentsB + 1 := h.numComponents.elim id id
  omega

end Published3.LinkDiagram
