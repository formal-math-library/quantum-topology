/-
Tests for virtual tangle diagrams.
-/
import Canon.Published3.VirtualTangle.Diagram
import Canon.Published3.Diagram.AbstractLinkDiagram
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Diagram.Basic
import Canon.Lemmas.BarNatan.TangleActRegions
import Canon.Lemmas.BarNatan.RegionExists

/-!
# Tests for virtual tangle diagrams

* Examples: a crossing, a virtual crossing, which is a diagram without crossings whose arcs pass
  each other, and the virtual Hopf link, whose two components meet in one crossing.  The last two
  cannot be drawn without virtual crossings.
* There are virtual tangle diagrams with `k` ends exactly when `k` is even, and diagrams with any
  number of circles.
* The tangle diagrams in a disk are the virtual tangle diagrams whose arcs can be drawn in the
  disk, and two records of one tangle diagram give two records of one virtual tangle diagram.
* The virtual tangle diagrams without ends are the abstract link diagrams.
* To be records of one diagram is an equivalence relation that keeps the number of crossings.  A
  half turn of a crossing does not change the diagram, a quarter turn gives the opposite crossing,
  and the ends keep their numbers.  Every diagram has a record in which the strand through the
  darts `1` and `3` is over at all crossings.
-/

namespace Published3.VirtualTangleDiagram.Sanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-! ### Examples -/

/-- The crossing: its four darts are joined to the four ends, in this order, and the strand between
the ends `1` and `3` is over if `o` is true. -/
def crossing (o : Bool) : VirtualTangleDiagram 4 := ⟨1, ArcDiagram.radial 4, fun _ => o⟩

/-- The crossing with its darts turned by a half turn. -/
def halfTurned : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![6, 7, 4, 5, 2, 3, 0, 1] (by decide) (by decide), fun _ => true⟩

/-- The crossing with its darts turned by a quarter turn. -/
def quarterTurned : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![5, 6, 7, 4, 3, 0, 1, 2] (by decide) (by decide), fun _ => true⟩

/-- The virtual crossing: two strands that pass each other, without a crossing. -/
def virtualCrossing : VirtualTangleDiagram 4 :=
  ⟨0, tableArcs 4 0 ![2, 3, 0, 1] (by decide) (by decide), Fin.elim0⟩

/-- Two parallel strands, one from the end `0` to the end `1` and one from `2` to `3`, with `l`
circles. -/
def parallel (l : ℕ) : VirtualTangleDiagram 4 :=
  ⟨0, { tableArcs 4 0 ![1, 0, 3, 2] (by decide) (by decide) with loops := l }, Fin.elim0⟩

/-- The virtual Hopf link: the under strand and the over strand of one crossing close up, each to
a component of its own. -/
def virtualHopfLink : VirtualTangleDiagram 0 :=
  ⟨1, tableArcs 0 1 ![2, 3, 0, 1] (by decide) (by decide), fun _ => true⟩

/-- The crossing can be drawn in a disk without virtual crossings, the virtual crossing and the
virtual Hopf link cannot. -/
theorem isDrawable_examples : (crossing true).arcs.IsDrawable ∧
    ¬ virtualCrossing.arcs.IsDrawable ∧ ¬ virtualHopfLink.arcs.IsDrawable := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Some virtual tangle diagrams cannot be drawn in a disk without virtual crossings, among them a
diagram without ends and one with four ends and no crossing. -/
theorem exists_not_isDrawable : (∃ D : VirtualTangleDiagram 0, ¬ D.arcs.IsDrawable) ∧
    ∃ D : VirtualTangleDiagram 4, D.numCrossings = 0 ∧ ¬ D.arcs.IsDrawable :=
  ⟨⟨virtualHopfLink, isDrawable_examples.2.2⟩, virtualCrossing, rfl, isDrawable_examples.2.1⟩

/-- For every number `l` there is a diagram that consists of `l` circles only. -/
theorem exists_circles (l : ℕ) :
    ∃ D : VirtualTangleDiagram 0, D.numCrossings = 0 ∧ D.arcs.loops = l :=
  ⟨⟨0, { tableArcs 0 0 Fin.elim0 (by decide) (by decide) with loops := l }, Fin.elim0⟩, rfl, rfl⟩

/-- There are virtual tangle diagrams with `k` ends exactly when `k` is even. -/
theorem nonempty_iff_even : Nonempty (VirtualTangleDiagram k) ↔ Even k := by
  constructor
  · rintro ⟨D⟩
    have h := even_card_of_involutive D.arcs.pair D.arcs.pair_pair D.arcs.pair_ne
    have h2 : Fintype.card (ArcEnd (Fin D.numCrossings) (fun _ => 4) k) =
        k + D.numCrossings * 4 := by
      simp [ArcEnd]
    rw [h2] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨m - 2 * D.numCrossings, by omega⟩
  · rintro ⟨m, rfl⟩
    exact ⟨0, ⟨Sum.map Fin.rev id, by simp, by
      rintro (q | ⟨c, _⟩) h
      · have h1 := congrArg Fin.val (Sum.inl_injective h)
        rw [Fin.val_rev] at h1
        omega
      · exact c.elim0, 0⟩, Fin.elim0⟩

/-! ### Planar diagrams -/

/-- The virtual tangle diagram of a tangle diagram in the disk: the regions are forgotten. -/
def ofPlanar (T : TangleDiagram k) : VirtualTangleDiagram k := ⟨T.numCrossings, T.arcs, T.oddOver⟩

/-- A virtual tangle diagram is a tangle diagram in the disk exactly when its arcs can be drawn in
the disk. -/
theorem exists_ofPlanar_eq_iff (D : VirtualTangleDiagram k) :
    (∃ T : TangleDiagram k, ofPlanar T = D) ↔ D.arcs.IsDrawable := by
  constructor
  · rintro ⟨T, rfl⟩
    exact (PlanarArcCode.mk T.arcs T.regions T.region T.base T.sides T.isRegions).planar
  · intro h
    obtain ⟨n, A, o⟩ := D
    change A.IsDrawable at h
    obtain ⟨P, rfl⟩ := h.exists_planarArcCode
    exact ⟨⟨n, P.toArcDiagram, o, P.regions, P.region, P.base, P.sides, P.isRegions⟩, rfl⟩

/-- Two records of one oriented tangle diagram in the disk give two records of one virtual tangle
diagram. -/
theorem isIso_ofPlanar {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    IsIso (ofPlanar T.toTangleDiagram) (ofPlanar T'.toTangleDiagram) := by
  obtain ⟨e, r, eL, -, hp, ho, -⟩ := h
  exact ⟨by simpa [ofPlanar] using Fintype.card_congr eL, e, r, hp, ho⟩

/-! ### Diagrams without ends -/

/-- The marked points of a diagram without ends are the darts of its crossings. -/
def darts (n : ℕ) : ArcEnd (Fin n) (fun _ => 4) 0 ≃ Fin n × ZMod 4 :=
  (Equiv.emptySum (Fin 0) _).trans (Equiv.sigmaEquivProd (Fin n) (ZMod 4))

/-- The virtual tangle diagrams without ends are the abstract link diagrams. -/
def closedEquiv : VirtualTangleDiagram 0 ≃ AbstractLinkDiagram where
  toFun D :=
    { numCrossings := D.numCrossings
      edge := fun d => darts _ (D.arcs.pair ((darts _).symm d))
      edge_edge := fun d => by
        rw [Equiv.symm_apply_apply, D.arcs.pair_pair, Equiv.apply_symm_apply]
      edge_ne := fun d h => D.arcs.pair_ne _ ((Equiv.eq_symm_apply _).2 h)
      isOver := Diagram.PD.overOfOdd D.oddOver
      isOver_add_one := Diagram.PD.overOfOdd_rot D.oddOver
      loops := D.arcs.loops }
  invFun A :=
    { numCrossings := A.numCrossings
      arcs :=
        { pair := fun x => (darts _).symm (A.edge (darts _ x))
          pair_pair := fun x => by
            rw [Equiv.apply_symm_apply, A.edge_edge, Equiv.symm_apply_apply]
          pair_ne := fun x h => A.edge_ne _ ((Equiv.symm_apply_eq _).1 h)
          loops := A.loops }
      oddOver := fun c => A.isOver (c, 1) }
  left_inv D := by
    obtain ⟨n, A, o⟩ := D
    exact congrArg₂ (VirtualTangleDiagram.mk n) (ArcDiagram.ext (fun x => by simp) rfl)
      (funext fun c => by simp [Diagram.PD.overOfOdd])
  right_inv A := by
    obtain ⟨n, edge, h1, h2, isOver, h3, l⟩ := A
    simp only [AbstractLinkDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
    have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = !f i) →
        ∀ i, (decide (i = 1 ∨ i = 3) == f 1) = f i := by
      decide
    exact ⟨funext fun d => by simp, funext fun d => key (fun i => isOver (d.1, i)) (h3 d.1) d.2⟩

/-! ### Two records of one diagram -/

/-- Turning the darts of a crossing by a half turn gives another record of the same diagram. -/
theorem isIso_halfTurned : IsIso (crossing true) halfTurned := by decide +kernel

/-- Turning the darts of a crossing by a quarter turn while the strand through the darts `1` and `3`
stays over gives the opposite crossing, which is another diagram than the crossing. -/
theorem isIso_quarterTurned : IsIso (crossing false) quarterTurned ∧
    ¬ IsIso (crossing true) quarterTurned := by
  decide +kernel

/-- A crossing is another diagram than the opposite crossing. -/
theorem not_isIso_crossing : ¬ IsIso (crossing true) (crossing false) := by decide +kernel

/-- The ends keep their numbers, and the closed curves without crossings count. -/
theorem not_isIso_parallel : ¬ IsIso (parallel 0) virtualCrossing ∧
    ¬ IsIso (parallel 0) (parallel 1) := by
  decide +kernel

/-- To be records of one diagram is an equivalence relation. -/
theorem equivalence_isIso : Equivalence (IsIso (k := k)) where
  refl D := ⟨rfl, Equiv.refl _, fun _ => 0, fun x => by
    rw [relabel_refl_zero, relabel_refl_zero], fun c => by
      rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
      rfl⟩
  symm := by
    rintro D D' ⟨hl, e, r, h, ho⟩
    have key : ∀ (a b : Bool) (i : Fin 4), b = (a != decide (i = 1 ∨ i = 3)) →
        a = (b != decide (-i = 1 ∨ -i = 3)) := by
      decide
    refine ⟨hl.symm, e.symm, fun c => -r (e.symm c), fun x => ?_, fun c => key _ _ _ ?_⟩
    · have h1 := h (relabel e.symm (fun c => -r (e.symm c)) x)
      rw [relabel_relabel_symm] at h1
      rw [h1, relabel_symm_relabel]
    · rw [← ho, Equiv.apply_symm_apply]
  trans := by
    rintro D D' D'' ⟨hl, e, r, h, ho⟩ ⟨hl', e', r', h', ho'⟩
    have key : ∀ (a b c : Bool) (i j : Fin 4), b = (a != decide (i = 1 ∨ i = 3)) →
        c = (b != decide (j = 1 ∨ j = 3)) → c = (a != decide (i + j = 1 ∨ i + j = 3)) := by
      decide
    exact ⟨hl.trans hl', e.trans e', fun c => r c + r' (e c),
      fun x => by rw [relabel_trans, relabel_trans, h', h],
      fun c => key _ _ _ _ _ (ho c) (ho' (e c))⟩

/-- Two records of one diagram have the same number of crossings. -/
theorem numCrossings_eq_of_isIso {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    D.numCrossings = D'.numCrossings := by
  obtain ⟨-, e, -⟩ := h
  simpa using Fintype.card_congr e

/-- A quarter turn of the darts at the crossings `c` for which `o c` does not hold. -/
def quarterTurn {n : ℕ} (o : Fin n → Bool) : Equiv.Perm (ArcEnd (Fin n) (fun _ => 4) k) where
  toFun := relabel (Equiv.refl _) fun c => if o c then 0 else 1
  invFun := relabel (Equiv.refl _) fun c => -if o c then 0 else 1
  left_inv := relabel_symm_relabel (Equiv.refl _) fun c => if o c then 0 else 1
  right_inv := relabel_relabel_symm (Equiv.refl _) fun c => if o c then 0 else 1

/-- Every virtual tangle diagram has a record in which the strand through the darts `1` and `3` is
over at every crossing. -/
theorem exists_isIso_oddOver_eq_true (D : VirtualTangleDiagram k) :
    ∃ D' : VirtualTangleDiagram k, IsIso D D' ∧ ∀ c, D'.oddOver c = true := by
  refine ⟨⟨D.numCrossings,
    { pair := fun x => quarterTurn D.oddOver (D.arcs.pair ((quarterTurn D.oddOver).symm x))
      pair_pair := fun x => by
        rw [Equiv.symm_apply_apply, D.arcs.pair_pair, Equiv.apply_symm_apply]
      pair_ne := fun x hx => D.arcs.pair_ne _ ((Equiv.eq_symm_apply _).2 hx)
      loops := D.arcs.loops }, fun _ => true⟩, ⟨rfl, Equiv.refl _,
    fun c => if D.oddOver c then 0 else 1, fun x => ?_, fun c => ?_⟩, fun _ => rfl⟩
  · change quarterTurn D.oddOver (D.arcs.pair ((quarterTurn D.oddOver).symm
      (quarterTurn D.oddOver x))) = quarterTurn D.oddOver (D.arcs.pair x)
    rw [Equiv.symm_apply_apply]
  · have key : ∀ a : Bool, true = (a != decide ((if a then (0 : Fin 4) else 1) = 1 ∨
        (if a then (0 : Fin 4) else 1) = 3)) := by
      decide
    exact key _

end Published3.VirtualTangleDiagram.Sanity
