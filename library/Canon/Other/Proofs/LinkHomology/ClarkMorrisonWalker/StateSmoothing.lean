import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.DisorientedResolution
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Smoothing
import Canon.Other.Proofs.LinkHomology.Khovanov.Reduced

/-!
# The disoriented smoothing of a diagram at a state

A crossing of an oriented diagram has an oriented resolution and a disoriented one. The latter has
a sink on the arc of the two incoming ends and a source on that of the two outgoing ones, and both
marks point to the right, seen along the overall direction of the crossing.
-/

namespace Canon.ClarkMorrisonWalker

open Function Relation LinkHomology

variable (D : LinkDiagram) (B : Finset (Fin D.numCrossings))

/-- The marks of a state: on each crossing with the disoriented resolution a sink (`true`) and a
source (`false`). -/
abbrev StateMark : Type :=
  {c : Fin D.numCrossings // IsDisorientedAt D B c} × Bool

/-- The slot at which the arc of a mark leaves its crossing on the given side of the mark, `true`
being the side to which it points. -/
def markSlot (m : StateMark D B) (b : Bool) : Fin D.numCrossings × Fin 4 :=
  (m.1.1, if D.isPositive m.1.1 then cond m.2 (cond b 0 3) (cond b 1 2)
    else cond m.2 (cond b 1 0) (cond b 2 3))

/-- Follows the arcs of the oriented resolutions and stops at those of the disoriented ones. -/
def markStop (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if IsDisorientedAt D B x.1 then x else D.smoothPartner B x

variable {D B}

theorem markStop_involutive : Involutive (markStop D B) := by
  intro x
  by_cases h : IsDisorientedAt D B x.1
  · simp [markStop, h]
  · obtain ⟨c, s⟩ := x
    simp only [markStop, h, if_false, UnorientedDiagram.smoothPartner]
    by_cases hc : c ∈ B <;> simp only [hc, if_true, if_false] <;> fin_cases s <;> rfl

theorem markStop_eq_self_iff {x : Fin D.numCrossings × Fin 4} :
    markStop D B x = x ↔ IsDisorientedAt D B x.1 := by
  refine ⟨fun h => ?_, fun h => if_pos h⟩
  by_contra hn
  obtain ⟨c, s⟩ := x
  simp only [markStop, hn, if_false, UnorientedDiagram.smoothPartner, Prod.mk.injEq,
    true_and] at h
  by_cases hc : c ∈ B <;> simp only [hc, if_true, if_false] at h <;> fin_cases s <;>
    simp at h

/-- An arc of an oriented resolution runs from an incoming slot to an outgoing one. -/
theorem isOutgoing_markStop {x : Fin D.numCrossings × Fin 4} (h : ¬IsDisorientedAt D B x.1) :
    D.isOutgoing (markStop D B x) = !D.isOutgoing x := by
  obtain ⟨c, s⟩ := x
  simp only [markStop, h, if_false, UnorientedDiagram.smoothPartner, LinkDiagram.isOutgoing]
  simp only [IsDisorientedAt] at h
  cases hp : D.isPositive c <;> by_cases hc : c ∈ B <;> simp [hp, hc] at h ⊢ <;> fin_cases s <;>
    rfl

theorem markStop_markSlot (m : StateMark D B) (b : Bool) :
    markStop D B (markSlot D B m b) = markSlot D B m b :=
  if_pos m.1.2

/-- At a sink both slots receive, at a source both give out. -/
theorem isOutgoing_markSlot (m : StateMark D B) (b : Bool) :
    D.isOutgoing (markSlot D B m b) = !m.2 := by
  obtain ⟨⟨c, hc⟩, t⟩ := m
  simp only [markSlot, LinkDiagram.isOutgoing]
  cases D.isPositive c <;> cases t <;> cases b <;> rfl

theorem existsUnique_markSlot {x : Fin D.numCrossings × Fin 4} (h : markStop D B x = x) :
    ∃! y : StateMark D B × Bool, markSlot D B y.1 y.2 = x := by
  obtain ⟨c, s⟩ := x
  have hc : IsDisorientedAt D B c := markStop_eq_self_iff.1 h
  have key : ∀ t b, markSlot D B (⟨c, hc⟩, t) b = (c, if D.isPositive c then
      cond t (cond b 0 3) (cond b 1 2) else cond t (cond b 1 0) (cond b 2 3)) := fun _ _ => rfl
  have : ∀ p : Bool, ∃! y : Bool × Bool, (if p then cond y.1 (cond y.2 0 3) (cond y.2 1 2)
      else cond y.1 (cond y.2 1 0) (cond y.2 2 3) : Fin 4) = s := by
    intro p
    cases p <;> fin_cases s <;> simp [ExistsUnique]
  obtain ⟨⟨t, b⟩, hy, huniq⟩ := this (D.isPositive c)
  refine ⟨((⟨c, hc⟩, t), b), (key t b).trans (congrArg (Prod.mk c) hy), ?_⟩
  rintro ⟨⟨⟨c', hc'⟩, t'⟩, b'⟩ hy'
  obtain ⟨rfl, hs⟩ := Prod.mk.inj hy'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (t', b') hs)
  rfl

/-- Slots joined by the edges and the arcs of the oriented resolutions. -/
abbrev StrandStep (D : LinkDiagram) (B : Finset (Fin D.numCrossings))
    (x y : Fin D.numCrossings × Fin 4) : Prop :=
  D.edge x = y ∨ markStop D B x = y

theorem existsUnique_strandEnd {x : Fin D.numCrossings × Fin 4} (h : markStop D B x = x) :
    ∃! y, y ≠ x ∧ (D.edge y = y ∨ markStop D B y = y) ∧ EqvGen (StrandStep D B) x y :=
  Gluing.existsUnique_end_of_right D.edge_edge markStop_involutive
    (fun z hz => absurd hz (D.edge_ne z)) h

/-- A strand between two stops runs from an incoming slot to an outgoing one. -/
theorem isOutgoing_strandEnd {x y : Fin D.numCrossings × Fin 4} (hx : markStop D B x = x)
    (hy : markStop D B y = y) (hne : y ≠ x) (hr : EqvGen (StrandStep D B) x y) :
    D.isOutgoing y = !D.isOutgoing x := by
  have hp : Involutive D.edge := D.edge_edge
  have hq : Involutive (markStop D B) := markStop_involutive
  set π := hq.toPerm * hp.toPerm with hπ
  have hex : ∃ k : ℕ, D.edge ((π ^ k) x) = y := by
    rcases (Gluing.eqvGen_iff_sameCycle hp hq x y).1 hr with h | h
    · obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      rcases i with _ | i
      · exact absurd hi.symm hne
      · refine ⟨i, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply] at hi
        have := congrArg (markStop D B) hi
        rw [hy] at this
        simpa [hπ, show ∀ z, markStop D B (markStop D B z) = z from hq] using this
    · obtain ⟨i, hi⟩ := h
      obtain ⟨k, hk⟩ := (show π.SameCycle x ((π ^ (-i)) x) from ⟨-i, rfl⟩).exists_nat_pow_eq
      refine ⟨k, ?_⟩
      rw [hk, Gluing.toPerm_zpow_apply hp hq, neg_neg]
      exact hi
  have hk := Nat.find_spec hex
  have step : ∀ j ≤ Nat.find hex, D.isOutgoing ((π ^ j) x) = D.isOutgoing x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hw : D.isOutgoing (D.edge ((π ^ j) x)) = !D.isOutgoing x := by
        rw [D.isOutgoing_edge, ih (by omega)]
      have hmove : ¬IsDisorientedAt D B (D.edge ((π ^ j) x)).1 := by
        intro hd
        have hclass : EqvGen (StrandStep D B) x (D.edge ((π ^ j) x)) :=
          (Gluing.eqvGen_iff_sameCycle hp hq _ _).2 (.inr ⟨-(j : ℤ), by
            rw [← Gluing.toPerm_zpow_apply hp hq, zpow_natCast]⟩)
        by_cases hwx : D.edge ((π ^ j) x) = x
        · rw [hwx] at hw
          simp at hw
        · refine Nat.find_min hex (show j < Nat.find hex by omega) ?_
          exact (existsUnique_strandEnd hx).unique
            ⟨hwx, .inr (markStop_eq_self_iff.2 hd), hclass⟩ ⟨hne, .inr hy, hr⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
      show D.isOutgoing (markStop D B (D.edge ((π ^ j) x))) = _
      rw [isOutgoing_markStop hmove, hw, Bool.not_not]
  rw [← hk, D.isOutgoing_edge, step _ le_rfl]

theorem existsUnique_stateInterval (x : StateMark D B × Bool) :
    ∃! y : StateMark D B × Bool, markSlot D B y.1 y.2 ≠ markSlot D B x.1 x.2 ∧
      EqvGen (StrandStep D B) (markSlot D B x.1 x.2) (markSlot D B y.1 y.2) := by
  obtain ⟨z, ⟨hz, hfix, hr⟩, huniq⟩ := existsUnique_strandEnd (markStop_markSlot x.1 x.2)
  have hzfix : markStop D B z = z := hfix.resolve_left (D.edge_ne z)
  obtain ⟨y, rfl, hy⟩ := existsUnique_markSlot hzfix
  exact ⟨y, ⟨hz, hr⟩, fun y' hy' => hy y' (huniq _ ⟨hy'.1, .inr (markStop_markSlot y'.1 y'.2),
    hy'.2⟩)⟩

open scoped Classical in
/-- The side at the other end of the strand that leaves a mark on the given side. -/
noncomputable def stateInterval (x : StateMark D B × Bool) : StateMark D B × Bool :=
  Fintype.choose _ (existsUnique_stateInterval x)

theorem stateInterval_spec (x : StateMark D B × Bool) :
    markSlot D B (stateInterval x).1 (stateInterval x).2 ≠ markSlot D B x.1 x.2 ∧
      EqvGen (StrandStep D B) (markSlot D B x.1 x.2)
        (markSlot D B (stateInterval x).1 (stateInterval x).2) := by
  classical
  exact Fintype.choose_spec _ (existsUnique_stateInterval x)

theorem stateInterval_involutive : Involutive (stateInterval (D := D) (B := B)) := fun x =>
  (existsUnique_stateInterval (stateInterval x)).unique (stateInterval_spec _)
    ⟨(stateInterval_spec x).1.symm, .symm _ _ (stateInterval_spec x).2⟩

variable (D B)

/-- The circles of a state that pass no disoriented resolution, as sets of slots. -/
abbrev unmarkedCircles : Finset (Finset (Fin D.numCrossings × Fin 4)) :=
  (Finset.univ.image (closureUnder D.edge (markStop D B))).filter
    fun S => ∀ x ∈ S, ¬IsDisorientedAt D B x.1

/-- The disoriented smoothing of an oriented diagram at a state: two marks at each crossing that
the state resolves in the disoriented way, a sink on the arc of the incoming ends and a source on
that of the outgoing ones; the strands between them; and the circles without marks.



-/
noncomputable def disorientedSmoothing : DisorientedSmoothing where
  Circle := {S // S ∈ unmarkedCircles D B} ⊕ Fin D.numFreeCircles
  Mark := StateMark D B
  isSink m := m.2
  interval := stateInterval_involutive.toPerm
  interval_interval := stateInterval_involutive
  isSink_interval x := by
    have h := isOutgoing_strandEnd (markStop_markSlot x.1 x.2)
      (markStop_markSlot (stateInterval x).1 (stateInterval x).2) (stateInterval_spec x).1
      (stateInterval_spec x).2
    rw [isOutgoing_markSlot, isOutgoing_markSlot, Bool.not_not] at h
    show (stateInterval x).1.2 = !x.1.2
    rw [← h, Bool.not_not]

/-- The point lies on the circle without marks, or on the strand that leaves the mark on the
given side. -/
def LiesOn (p : MarkedPoint D.toUnorientedDiagram) :
    (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Prop
  | .inl (.inl S) => ∃ x ∈ S.1, p = .inl x
  | .inl (.inr i) => p = .inr i
  | .inr x => ∃ y ∈ closureUnder D.edge (markStop D B) (markSlot D B x.1 x.2), p = .inl y

end Canon.ClarkMorrisonWalker
