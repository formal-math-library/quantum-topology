/-
Tests for oriented virtual link diagrams.
-/
import Canon.Virtual.OrientedDiagram
import Canon.Lemmas.Checks.Virtual.PlanePictures
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Lemmas.Virtual.OrientationMatters

/-!
# Tests: oriented virtual link diagrams and the writhe

Among other things, the diagrams with a component are those of the sources, the codes of pictures of
one or more closed curves in the plane, and there is one further diagram, the empty one.
-/

namespace Virtual.OrientedDiagramSanity

open Witnesses Diagram Checks.VirtualPicture

/-- **Pictures of closed curves.** Every picture of `k` closed curves in the plane, with classical
and virtual crossings, has a code, and the diagrams that are codes of such pictures are those with
`k` components. -/
theorem exists_isCode_and_iff (k : ℕ) :
    (∀ W : Picture k, ∃ X : OrientedDiagram, IsCode X W) ∧
      ∀ X : OrientedDiagram, (∃ W : Picture k, IsCode X W) ↔ X.code.numComponentsB = k := by
  have key : ∀ {X : OrientedDiagram} {l : ℕ} {W : Picture l}, IsCode X W →
      X.code.numComponentsB = l :=
    fun ⟨_, comp, par, _, _, hm, _⟩ => PD.Presents.numComponents_eq ⟨comp, par, hm⟩
  refine ⟨exists_isCode, fun X => ⟨fun ⟨_, h⟩ => key h, ?_⟩⟩
  rintro rfl
  obtain ⟨l, W, h⟩ := exists_picture X
  obtain rfl := key h
  exact ⟨W, h⟩

/-- **The sources' diagrams have a curve.** The only diagram that they leave out is the empty one:
without a component there is no crossing and no circle. -/
theorem numComponents_eq_zero_iff (X : OrientedDiagram) :
    X.code.numComponentsB = 0 ↔ X.code.numCrossings = 0 ∧ X.code.loops = 0 := by
  constructor
  · intro h
    obtain ⟨W, D, comp, par, -, -, hm, -⟩ := ((exists_isCode_and_iff 0).2 X).2 h
    refine ⟨?_, Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_left _ _)⟩
    by_contra hn
    exact (comp (⟨0, Nat.pos_of_ne_zero hn⟩, 0)).elim0
  · rintro ⟨hc, hl⟩
    have : IsEmpty X.code.Dart := ⟨fun d => (Fin.cast hc d.1).elim0⟩
    rw [PD.numComponents_eq, hl]
    simp [StateCircles.numCircles]

/-- The source's virtual Hopf link: two components, one classical and one virtual crossing. -/
theorem virtualHopf_counts :
    virtualHopf.numVirtual = 1 ∧ virtualHopf.numClassical = 1 ∧
      virtualHopf.code.numComponentsB = 2 := by
  decide +kernel

/-- The writhes of the examples: virtual crossings do not count. -/
theorem writhe_examples :
    virtualHopf.writhe = -1 ∧ mixedBigon.writhe = 1 ∧ trefoil.writhe = 3 ∧
      virtualTrefoil.writhe = 2 ∧ virtualisedTrefoil.writhe = 1 ∧ kishino.writhe = 0 ∧
      kinkVirtual.writhe = 0 ∧ (circles 2).writhe = 0 ∧ kinkNegative.writhe = -1 := by
  decide +kernel

/-- A diagram with classical crossings alone has no virtual crossing. -/
theorem numVirtual_of_classical :
    ∀ D : LinkDiagram, (∀ c, D.isVirtual c = false) → D.numVirtual = 0 := fun D h => by
  simp [LinkDiagram.numVirtual, h]

/-- Without virtual crossings the writhe is that of the classical diagram. -/
theorem writhe_of_classical (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = false) :
    X.writhe = X.code.writhe X.orientation := by
  rw [OrientedDiagram.writhe, PD.writhe]
  refine Finset.sum_bij (fun c _ => c.1) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => Subtype.ext e) (fun c _ => ⟨⟨c, h c⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

/-- A curve does not turn round at a crossing: no orientation of the virtual Hopf link leaves
each crossing at two opposite darts. -/
theorem not_orientation :
    ¬ ∃ o : virtualHopf.code.Orientation, ∀ c, o.out (c, 0) = true ∧ o.out (c, 2) = true := by
  rintro ⟨o, h⟩
  have h' := o.out_opp ((0 : Fin 2), 0)
  rw [(h (0 : Fin 2)).1] at h'
  exact absurd ((h (0 : Fin 2)).2.symm.trans h') (by decide)

/-- The left-handed trefoil has writhe `-3`; the two torus links of the source have two
components and, with one of them reversed, writhes `3` and `-3`. -/
theorem writhe_mirror_and_torus :
    trefoilLeft.writhe = -3 ∧ virtualTorus.code.numComponentsB = 2 ∧
      virtualTorus.numVirtual = 1 ∧ virtualTorus.writhe = 3 ∧ virtualTorusReversed.writhe = -3 := by
  decide +kernel

/-- All curves of an oriented diagram can be reversed: there is one with the same picture that
leaves at exactly the ends at which the first arrives, circles without crossings included. -/
theorem exists_reversed (X : OrientedDiagram) :
    ∃ (o : X.code.Orientation) (Y : OrientedDiagram),
      Y.toLinkDiagram = X.toLinkDiagram ∧ HEq Y.orientation o ∧
        (∀ d, o.out d = !X.orientation.out d) ∧ ∀ i, o.loopDir i = !X.orientation.loopDir i :=
  ⟨(reversed X).orientation, reversed X, rfl, HEq.rfl, fun _ => rfl, fun _ => rfl⟩

/-- An oriented link may have any number of circles without crossings. -/
theorem exists_circles (m : ℕ) :
    ∃ X : OrientedDiagram, X.code.numCrossings = 0 ∧ X.code.loops = m :=
  ⟨circles m, rfl, rfl⟩

/-- The gluing of the diagram `knotT3`. -/
def gluingT3 : List ℕ :=
  [7, 6, 9, 8, 23, 10, 1, 0, 3, 2, 5, 28, 19, 18, 21, 20, 35, 22, 13, 12, 15, 14, 17, 4,
    31, 30, 33, 32, 11, 34, 25, 24, 27, 26, 29, 16]

instance : Fact (IsPlanarPairing (gluing (n := 9) gluingT3)) := ⟨by decide +kernel⟩

/-- The knot `T₃` of the source: three virtual trefoils `σ₁⁻² v₁`, each cut at an arc and glued in
a ring. -/
def knotT3 : OrientedDiagram where
  code :=
    { numCrossings := 9
      edge := gluing gluingT3
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, true, false, true, true, false, true, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true, false, false, true, false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- `T₃` is a knot with six classical crossings, all negative, and three virtual ones. -/
theorem knotT3_counts :
    knotT3.code.numComponentsB = 1 ∧ knotT3.numClassical = 6 ∧ knotT3.numVirtual = 3 ∧
      knotT3.writhe = -6 := by
  decide +kernel

/-- Reversing all the curves keeps the writhe. -/
theorem writhe_reversed (X : OrientedDiagram) : (Witnesses.reversed X).writhe = X.writhe := by
  refine Finset.sum_congr rfl fun c _ => ?_
  show (if ((!X.orientation.out (c.1, 0)) == !X.orientation.out (c.1, 1)) != _ then 1 else -1) =
    if (X.orientation.out (c.1, 0) == X.orientation.out (c.1, 1)) != _ then 1 else -1
  rw [show ∀ a b : Bool, ((!a) == !b) = (a == b) by decide]
  rfl

/-- The two strands through a double point run on: the two ends at which they leave it are
neighbours. -/
theorem leaving_ends_neighbours (X : OrientedDiagram) (c : X.code.Crossing) :
    ∃ i : ZMod 4, ∀ j, X.orientation.out (c, j) = true ↔ j = i ∨ j = i + 1 := by
  have h2 : X.orientation.out (c, 2) = !X.orientation.out (c, 0) :=
    X.orientation.out_opp (c, 0)
  have h3 : X.orientation.out (c, 3) = !X.orientation.out (c, 1) :=
    X.orientation.out_opp (c, 1)
  have key : ∀ a b : Bool, ∃ i : ZMod 4, ∀ j : ZMod 4,
      (if j = 0 then a else if j = 1 then b else if j = 2 then !a else !b) = true ↔
        j = i ∨ j = i + 1 := by decide +kernel
  obtain ⟨i, hi⟩ := key (X.orientation.out (c, 0)) (X.orientation.out (c, 1))
  refine ⟨i, fun j => (Iff.trans ?_ (hi j))⟩
  fin_cases j
  exacts [Iff.rfl, Iff.rfl, by rw [← h2]; exact Iff.rfl, by rw [← h3]; exact Iff.rfl]

/-- The two directions of a curve make two diagrams on one picture. -/
theorem reversed_ne :
    (reversed kinkPositive).toLinkDiagram = kinkPositive.toLinkDiagram ∧
      reversed kinkPositive ≠ kinkPositive := by
  refine ⟨rfl, fun h => ?_⟩
  have e : (reversed kinkPositive).orientation.out ((0 : Fin 1), 0) =
      kinkPositive.orientation.out ((0 : Fin 1), 0) :=
    congrArg (fun o : kinkPositive.code.Orientation => o.out ((0 : Fin 1), 0))
      (eq_of_heq (OrientedDiagram.mk.injEq .. ▸ h).2)
  exact absurd e (by decide +kernel)

/-- Reversing one curve can give another link: so it does for the Hopf link and for the virtual
torus link. -/
theorem not_equivalent_one_reversed :
    ¬ hopf.Equivalent hopfReversed ∧ ¬ virtualTorus.Equivalent virtualTorusReversed :=
  ⟨not_equivalent_hopf_hopfReversed, not_equivalent_virtualTorus_reversed⟩

/-- A circle with one classical curl that joins the dart `0` to the dart `3` has writhe `1` when
the strand through `0` is over and `-1` otherwise, in whichever direction it runs: it goes straight
on at the crossing, so it leaves at `0` exactly when it leaves at `1`. -/
theorem writhe_curl :
    ∀ (X : OrientedDiagram) (c : X.ClassicalCrossing), (∀ c', c' = c) →
      X.code.edge (c.1, 0) = (c.1, 3) →
      X.writhe = if X.code.oddOver c.1 then -1 else 1 := fun X c hc he => by
  have h3 : X.orientation.out (c.1, 3) = !X.orientation.out (c.1, 0) := by
    rw [← he]; exact X.orientation.out_edge _
  have h1 : X.orientation.out (c.1, 3) = !X.orientation.out (c.1, 1) :=
    X.orientation.out_opp (c.1, 1)
  have e : X.orientation.out (c.1, 0) = X.orientation.out (c.1, 1) := by
    simpa using h3.symm.trans h1
  rw [OrientedDiagram.writhe, Fintype.sum_eq_single c fun c' h => absurd (hc c') h, PD.sign, e]
  cases X.code.oddOver c.1 <;> simp

/-- A virtual crossing contributes nothing to the writhe. -/
theorem writhe_of_all_virtual :
    ∀ X : OrientedDiagram, (∀ c, X.isVirtual c = true) → X.writhe = 0 := fun X h => by
  haveI : IsEmpty X.ClassicalCrossing := ⟨fun c => by simpa [h c.1] using c.2⟩
  exact Fintype.sum_empty _

end Virtual.OrientedDiagramSanity
