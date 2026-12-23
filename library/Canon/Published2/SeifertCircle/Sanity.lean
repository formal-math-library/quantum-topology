import Canon.Diagram.Reduced
import Canon.Diagram.SeifertCircles
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Links2.SeifertCircle.Sides
import Canon.Published2.SeifertCircle

/-!
# Tests for Seifert circles and incoherent pairs

* The Seifert circle of an edge is run through in the direction of the edge; every Seifert circle
  contains an edge or is a component without crossings.
* In a diagram in one piece the annulus between two Seifert circles lies on one side of each.
* Two Seifert circles that meet at a crossing are coherent.
* The diagram of the knot `5_2` with five crossings has four Seifert circles, and two incoherent
  pairs of them; the standard diagram of the figure-eight knot, a closed braid, has none.
* Two Seifert circles without a common region can be incoherent.
-/

namespace Published2.SeifertCircle.Sanity

open Diagram

variable {D : PD} {o : D.Orientation}

/-! ### The circle through an edge -/

/-- From the end of an edge its Seifert circle goes on to a dart of the same crossing, next to the
one where it arrived, at which it leaves. -/
theorem through_next (d : D.Dart) (hd : o.out d = true) :
    ∃ e, (e = D.rot (D.edge d) ∨ D.rot e = D.edge d) ∧ o.out e = true ∧
      through D o e = through D o d := by
  refine ⟨D.smooth (D.seifertResolution o) (D.edge d), ?_, ?_, ?_⟩
  · unfold PD.smooth
    split
    · exact Or.inl rfl
    · exact Or.inr (Prod.ext rfl (sub_add_cancel _ 1))
  · rw [out_smooth, o.out_edge, hd]
    rfl
  · rw [through_smooth, through_edge]

/-- Two edges lie on one Seifert circle exactly when the circle of one of them reaches the other. -/
theorem through_eq_iff (d e : D.Dart) : through D o d = through D o e ↔
    Relation.EqvGen (fun x y => y = D.edge x ∨ y = D.smooth (D.seifertResolution o) x) d e :=
  D.dartCircle_eq_iff_circleSetoid _ d e

/-- A Seifert circle contains an edge or is a component without crossings. -/
theorem exists_eq_through (C : D.Circle (D.seifertResolution o)) :
    (∃ d, C = through D o d) ∨ ∃ l, C = D.loopCircle _ l :=
  D.exists_eq_dartCircle_or_eq_loopCircle _ C

/-! ### Incoherent pairs -/

/-- The relation is symmetric. -/
theorem isIncoherent_comm {C C' : D.Circle (D.seifertResolution o)} :
    IsIncoherent D o C C' ↔ IsIncoherent D o C' C := by
  have key : ∀ C C' : D.Circle (D.seifertResolution o), IsIncoherent D o C C' →
      IsIncoherent D o C' C := fun C C' ⟨h, a, b, ha, hb, he, hw⟩ =>
    ⟨h.symm, b, a, hb, ha, he.symm, walk_symm hw⟩
  exact ⟨key _ _, key _ _⟩

/-- Two Seifert circles that meet at a crossing are coherent. -/
theorem not_isIncoherent_of_crossing (d : D.Dart) :
    ¬ IsIncoherent D o (through D o d) (through D o (D.opp d)) := by
  intro h
  have h2 : D.opp d = D.rot (D.rot d) :=
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 = i + 1 + 1) d.2)
  have hnext : ∀ e : D.Dart, D.nextCorner (D.edge e) = D.rot e := fun e =>
    congrArg D.rot (D.edge_edge e)
  by_cases hd : o.out (D.rot d) = !o.out d
  · -- the corner between the strands `D.rot d` and `D.opp d`
    have h3 := (isIncoherent_iff_of_walk h.1 ((through_edge _).trans (through_rot hd)) rfl
      (.rel _ _ (Or.inl (h2.trans (hnext _).symm)))).1 h
    rw [o.out_edge, hd, o.out_opp] at h3
    simp at h3
  · -- the corner between the strands `d` and `D.rot d`
    have hd' : o.out (D.rot d) = o.out d := by simpa using hd
    have h4 : through D o (D.rot d) = through D o (D.opp d) := by
      rw [h2]
      exact (through_rot (by rw [← h2, o.out_opp, hd'])).symm
    have h5 := (isIncoherent_iff_of_walk h.1 (through_edge d) h4
      (.rel _ _ (Or.inl (hnext d).symm))).1 h
    rw [o.out_edge, hd'] at h5
    simp at h5

/-- Of two different Seifert circles of a diagram in one piece one can say on which side of each of
them the annulus between the two lies: every walk between them leaves the first circle there, and
reaches the second one there. -/
theorem exists_sides (hD : D.IsConnected) {x y : D.Dart} (h : through D o x ≠ through D o y) :
    ∃ s t : Bool, (IsIncoherent D o (through D o x) (through D o y) ↔ s = t) ∧
      ∀ a b, through D o a = through D o x → through D o b = through D o y →
        Relation.EqvGen (Step (through D o x) (through D o y)) a b → o.out a = s ∧ o.out b = t := by
  have hP : D.numPieces = 1 := by
    have := D.isConnected_iff_numPieces_add_loops.1 hD
    have := D.numPieces_pos_iff.2 x.1.pos
    omega
  obtain ⟨a, b, ha, hb, hw⟩ := exists_walk (o := o) hP x y
  exact ⟨o.out a, o.out b, isIncoherent_iff_of_walk h ha hb hw,
    fun a' b' ha' hb' hw' => out_eq_of_walk h ha' hb' ha hb hw' hw⟩

/-- Two Seifert circles with edges on the boundary of one region are incoherent exactly when both
edges, or none, have the region on their right. -/
theorem isIncoherent_iff_of_region {a b : D.Dart} (h : through D o a ≠ through D o b)
    (hab : D.nextCorner.SameCycle a b) :
    IsIncoherent D o (through D o a) (through D o b) ↔ o.out a = o.out b := by
  refine isIncoherent_iff_of_walk h rfl rfl ?_
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  clear hab h
  generalize through D o ((D.nextCorner ^ n) a) = C
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [pow_succ']
    exact ih.trans _ _ _ (.rel _ _ (Or.inl rfl))

/-! ### The knot `5_2` -/

/-- The edges of the diagram of the knot `5_2` with five crossings, read from the planar diagram
code `X[1,4,2,5] X[3,8,4,9] X[5,10,6,1] X[9,6,10,7] X[7,2,8,3]`. -/
def fiveTwoEdge (d : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  (![![(2, 3), (1, 2), (4, 1), (2, 0)], ![(4, 3), (4, 2), (0, 1), (3, 0)],
    ![(0, 3), (3, 2), (3, 1), (0, 0)], ![(1, 3), (2, 2), (2, 1), (4, 0)],
    ![(3, 3), (0, 2), (1, 1), (1, 0)]] : Fin 5 → Fin 4 → Fin 5 × ZMod 4) d.1 d.2

instance : Fact (IsPlanarPairing fiveTwoEdge) := ⟨by decide +kernel⟩

/-- The diagram of the knot `5_2` with five crossings. -/
def fiveTwo : PD :=
  ⟨5, fiveTwoEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the diagram: both strands leave a crossing at the darts `2` and `3`. -/
def fiveTwoOrientation : fiveTwo.Orientation :=
  ⟨Example.outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The diagram of `5_2` has four Seifert circles. -/
theorem numSeifertCircles_fiveTwo : fiveTwo.numSeifertCircles fiveTwoOrientation = 4 := by
  decide +kernel

/-- The dart `i` of the crossing `c`. -/
def dart (c : Fin 5) (i : ZMod 4) : fiveTwo.Dart := (c, i)

/-- The Seifert circles of the diagram of `5_2`, given by one edge each. -/
def circle : Fin 4 → fiveTwo.Circle (fiveTwo.seifertResolution fiveTwoOrientation) :=
  ![through _ _ (dart 0 3), through _ _ (dart 0 1), through _ _ (dart 3 3), through _ _ (dart 3 1)]

/-- These are all the Seifert circles, each of them once. -/
theorem bijective_circle : Function.Bijective circle := by
  decide +kernel

/-- The first circle is incoherent with the third, the second with the fourth, and no others. -/
theorem isIncoherent_circle_iff (k l : Fin 4) :
    IsIncoherent fiveTwo fiveTwoOrientation (circle k) (circle l) ↔ l = k + 2 := by
  have hne : ∀ k l, k ≠ l → circle k ≠ circle l := fun _ _ => bijective_circle.1.ne
  have h02 : IsIncoherent fiveTwo fiveTwoOrientation (circle 0) (circle 2) :=
    (isIncoherent_iff_of_region (a := dart 0 3) (b := dart 3 3) (hne 0 2 (by decide))
      ⟨2, by decide +kernel⟩).2 rfl
  have h13 : IsIncoherent fiveTwo fiveTwoOrientation (circle 1) (circle 3) :=
    (isIncoherent_iff_of_region (a := dart 0 1) (b := dart 3 1) (hne 1 3 (by decide))
      ⟨2, by decide +kernel⟩).2 rfl
  -- the other pairs of different circles meet at a crossing
  have h01 : ¬ IsIncoherent fiveTwo fiveTwoOrientation (circle 0) (circle 1) :=
    not_isIncoherent_of_crossing (dart 0 3)
  have h23 : ¬ IsIncoherent fiveTwo fiveTwoOrientation (circle 2) (circle 3) :=
    not_isIncoherent_of_crossing (dart 3 3)
  have key : ∀ a b : fiveTwo.Dart, fiveTwo.edge a = b →
      through fiveTwo fiveTwoOrientation b = through fiveTwo fiveTwoOrientation a :=
    fun a b h => h ▸ through_edge a
  have e0 : through fiveTwo fiveTwoOrientation (dart 2 3) = circle 0 :=
    (key (dart 0 0) _ (by decide)).trans (through_rot (d := dart 0 3) (by decide))
  have e3 : through fiveTwo fiveTwoOrientation (dart 2 1) = circle 3 :=
    (key (dart 3 2) _ (by decide)).trans (through_rot (d := dart 3 1) (by decide))
  have e1 : through fiveTwo fiveTwoOrientation (dart 1 1) = circle 1 :=
    (through_rot (d := dart 1 1) (by decide)).symm.trans (key (dart 0 1) _ (by decide))
  have e2 : through fiveTwo fiveTwoOrientation (dart 1 3) = circle 2 :=
    (key (dart 3 0) _ (by decide)).trans (through_rot (d := dart 3 3) (by decide))
  have h03 : ¬ IsIncoherent fiveTwo fiveTwoOrientation (circle 0) (circle 3) := by
    rw [← e0, ← e3]
    exact not_isIncoherent_of_crossing (dart 2 3)
  have h12 : ¬ IsIncoherent fiveTwo fiveTwoOrientation (circle 1) (circle 2) := by
    rw [← e1, ← e2]
    exact not_isIncoherent_of_crossing (dart 1 1)
  have hself : ∀ C, ¬ IsIncoherent fiveTwo fiveTwoOrientation C C := fun C h => h.1 rfl
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k <;>
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) l <;>
  simp only [hself, h01, h02, h03, h12, h13, h23, isIncoherent_comm.trans (iff_of_true h02 trivial),
    isIncoherent_comm.trans (iff_of_true h13 trivial),
    isIncoherent_comm.trans (iff_of_false h01 id), isIncoherent_comm.trans (iff_of_false h03 id),
    isIncoherent_comm.trans (iff_of_false h12 id),
    isIncoherent_comm.trans (iff_of_false h23 id)] <;> decide

/-- The diagram has height two: there are two incoherent pairs. -/
theorem height_fiveTwo :
    {p : Sym2 (fiveTwo.Circle (fiveTwo.seifertResolution fiveTwoOrientation)) |
      ∃ C C', p = s(C, C') ∧ IsIncoherent fiveTwo fiveTwoOrientation C C'}.ncard = 2 := by
  rw [Set.ncard_eq_two]
  refine ⟨s(circle 0, circle 2), s(circle 1, circle 3), ?_, Set.ext fun p => ⟨?_, ?_⟩⟩
  · simp [bijective_circle.1.eq_iff]
  · rintro ⟨C, C', rfl, h⟩
    obtain ⟨k, rfl⟩ := bijective_circle.2 C
    obtain ⟨l, rfl⟩ := bijective_circle.2 C'
    obtain rfl := (isIncoherent_circle_iff k l).1 h
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k
    exacts [Or.inl rfl, Or.inr rfl, Or.inl Sym2.eq_swap, Or.inr Sym2.eq_swap]
  · rintro (rfl | rfl)
    exacts [⟨_, _, rfl, (isIncoherent_circle_iff 0 2).2 rfl⟩,
      ⟨_, _, rfl, (isIncoherent_circle_iff 1 3).2 rfl⟩]

/-! ### The figure-eight knot -/

/-- The dart `i` of the crossing `c` of the figure-eight knot. -/
def eightDart (c : Fin 4) (i : ZMod 4) : Example.figureEight.Dart := (c, i)

/-- The standard diagram of the figure-eight knot, a closed braid, has no incoherent pair. -/
theorem not_isIncoherent_figureEight
    (C C' : Example.figureEight.Circle
      (Example.figureEight.seifertResolution Example.figureEightOrientation)) :
    ¬ IsIncoherent Example.figureEight Example.figureEightOrientation C C' := by
  let c : Fin 4 → ZMod 4 → Example.figureEight.Circle
    (Example.figureEight.seifertResolution Example.figureEightOrientation) :=
      fun i j => through _ _ (eightDart i j)
  have hc : ∀ C, C = c 0 0 ∨ C = c 0 2 ∨ C = c 2 2 := by decide +kernel
  have h1 : ¬ IsIncoherent _ Example.figureEightOrientation (c 0 0) (c 0 2) :=
    not_isIncoherent_of_crossing _
  have h2 : ¬ IsIncoherent _ Example.figureEightOrientation (c 0 0) (c 2 2) := by
    rw [show c 0 0 = c 2 0 by decide +kernel]
    exact not_isIncoherent_of_crossing _
  have h3 : ¬ IsIncoherent _ Example.figureEightOrientation (c 0 2) (c 2 2) := by
    -- a walk across the third circle
    have next : ∀ x, Relation.EqvGen (Step (c 0 2) (c 2 2)) x (Example.figureEight.nextCorner x) :=
      fun x => .rel _ _ (Or.inl rfl)
    have cross : Relation.EqvGen (Step (c 0 2) (c 2 2)) (eightDart 0 0) (eightDart 2 3) :=
      .rel _ _ (Or.inr ⟨rfl, by decide +kernel⟩)
    refine fun h => absurd ((isIncoherent_iff_of_walk h.1 (a := eightDart 1 2) (b := eightDart 3 1)
      (by decide +kernel) (by decide +kernel) ?_).1 h) (by decide)
    exact (next (eightDart 1 2)).trans _ _ _ (cross.trans _ _ _
      ((next (eightDart 2 3)).trans _ _ _ (next (eightDart 0 1))))
  obtain rfl | rfl | rfl := hc C <;> obtain rfl | rfl | rfl := hc C'
  exacts [fun h => h.1 rfl, h1, h2, fun h => h1 (isIncoherent_comm.1 h), fun h => h.1 rfl, h3,
    fun h => h2 (isIncoherent_comm.1 h), fun h => h3 (isIncoherent_comm.1 h), fun h => h.1 rfl]

/-! ### Circles without a common region -/

/-- The edges of a diagram of the unknot with three crossings whose four Seifert circles form a
chain: each of them meets the next one at one crossing. -/
def chainEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  (![![(0, 3), (1, 3), (1, 0), (0, 0)], ![(0, 2), (2, 2), (2, 1), (0, 1)],
    ![(2, 3), (1, 2), (1, 1), (2, 0)]] : Fin 3 → Fin 4 → Fin 3 × ZMod 4) d.1 d.2

instance : Fact (IsPlanarPairing chainEdge) := ⟨by decide +kernel⟩

/-- A diagram of the unknot with these edges. -/
def chain : PD :=
  ⟨3, chainEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the diagram. -/
def chainOrientation : chain.Orientation :=
  ⟨Example.outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The dart `i` of the crossing `c` of the chain. -/
def chainDart (c : Fin 3) (i : ZMod 4) : chain.Dart := (c, i)

/-- The first and the last circle of the chain are incoherent, although no region of the diagram has
both on its boundary. -/
theorem isIncoherent_chain :
    IsIncoherent chain chainOrientation
        (through _ _ (chainDart 0 3)) (through _ _ (chainDart 2 3)) ∧
      ∀ a b, through chain chainOrientation a = through _ _ (chainDart 0 3) →
        through chain chainOrientation b = through _ _ (chainDart 2 3) →
          ¬ chain.nextCorner.SameCycle a b := by
  refine ⟨(isIncoherent_iff_of_walk (by decide +kernel) rfl rfl ?_).2 rfl, by decide +kernel⟩
  have next : ∀ x, Relation.EqvGen (Step (o := chainOrientation) (through _ _ (chainDart 0 3))
      (through _ _ (chainDart 2 3))) x (chain.nextCorner x) := fun x => .rel _ _ (Or.inl rfl)
  exact (next (chainDart 0 3)).trans _ _ _ ((Relation.EqvGen.rel _ (chainDart 1 3)
    (Or.inr ⟨rfl, by decide +kernel⟩)).trans _ _ _ ((next (chainDart 1 3)).trans _ _ _
      ((next (chainDart 0 2)).trans _ _ _ (next (chainDart 1 1)))))

end Published2.SeifertCircle.Sanity
