import Canon.Diagram.CheckerboardColouring
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Homfly.Examples
import Canon.Published2.KhovanovHomology.CoherentLabels
import Canon.Published2.SeifertCircle.Sanity

/-!
# Tests for coherent labels

* On the standard diagram of the Hopf link the labelled resolutions that are coherent at every
  corner are the resolution that respects the orientation, with different labels on its two circles.
* Lee's canonical generators: colour the regions of the diagram like a checkerboard, and label every
  circle of the oriented resolution by the colour of the region on its left.  The result is coherent
  at every corner, and every labelled resolution with this property arises in this way.
* If a labelled resolution is coherent at every corner, circles that meet at a crossing have
  different labels, and two circles along one region have the same label exactly when they are
  incoherently oriented.
-/

namespace Published2.KhovanovHomology.CoherentLabelsSanity

open Diagram KhovanovB LinkPoly.HomflyExample SeifertCircle

variable {D : PD} {o : D.Orientation} {x : EnhancedState D}

/-! ### Examples -/

/-- The Hopf link with two positive crossings: a labelled resolution is coherent at every corner
exactly when both crossings have the 0-smoothing and the two circles have different labels. -/
theorem hopf_iff (x : EnhancedState hopf) :
    (∀ c i, IsCoherentAt hopf hopfPosO x (c, i)) ↔
      x.state (0 : Fin 2) = false ∧ x.state (1 : Fin 2) = false ∧
        x.labelAt (.inl ((0 : Fin 2), (0 : ZMod 4))) ≠
          x.labelAt (.inl ((0 : Fin 2), (2 : ZMod 4))) := by
  unfold IsCoherentAt
  revert x
  decide

/-- On the same diagram, take a labelled resolution that has the 1-smoothing at both crossings, and
so does not respect the orientation.  At the first crossing it is coherent only between strands with
opposite directions, and only if its two circles have the same label. -/
theorem hopf_one_iff (x : EnhancedState hopf) (i : ZMod 4) (h : x.state (0 : Fin 2) = true)
    (h' : x.state (1 : Fin 2) = true) : IsCoherentAt hopf hopfPosO x ((0 : Fin 2), i) ↔
      (i = 0 ∨ i = 2) ∧ x.labelAt (.inl ((0 : Fin 2), (0 : ZMod 4))) =
        x.labelAt (.inl ((0 : Fin 2), (1 : ZMod 4))) := by
  unfold IsCoherentAt
  revert x i
  decide

/-! ### Canonical generators -/

private theorem isCoherentAt_iff (d : D.Dart) : IsCoherentAt D o x d ↔
    (x.labelAt (.inl (D.rot d)) ^^ o.out (D.rot d)) = !(x.labelAt (.inl d) ^^ o.out d) := by
  unfold IsCoherentAt
  generalize x.labelAt (.inl d) = a, x.labelAt (.inl (D.rot d)) = b, o.out d = p,
    o.out (D.rot d) = q
  revert a b p q
  decide

private theorem labelAt_edge (d : D.Dart) : x.labelAt (.inl (D.edge d)) = x.labelAt (.inl d) :=
  congrArg x.label (D.dartCircle_edge _ d)

private theorem isCheckerboardColouring (h : ∀ d, IsCoherentAt D o x d) :
    D.IsCheckerboardColouring fun d => x.labelAt (.inl d) ^^ o.out d := by
  have h1 : ∀ d, (x.labelAt (.inl (D.edge d)) ^^ o.out (D.edge d)) =
      !(x.labelAt (.inl d) ^^ o.out d) := fun d => by
    rw [labelAt_edge, o.out_edge, Bool.xor_not]
  refine ⟨fun d => ?_, h1⟩
  exact ((isCoherentAt_iff _).1 (h (D.edge d))).trans (by rw [h1, Bool.not_not])

/-- A labelled resolution that is coherent at every corner respects the orientation. -/
theorem state_eq (h : ∀ d, IsCoherentAt D o x d) : x.state = D.seifertResolution o := by
  have h1 : ∀ d, o.out (D.smooth x.state d) = !o.out d := fun d => by
    have h2 : x.labelAt (.inl (D.smooth x.state d)) = x.labelAt (.inl d) :=
      congrArg x.label (D.dartCircle_smooth _ d)
    have h3 : D.smooth x.state d = D.rot d ∨ D.rot (D.smooth x.state d) = d := by
      unfold PD.smooth
      split
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext rfl (sub_add_cancel d.2 1))
    rcases h3 with h3 | h3
    · have h4 := (isCoherentAt_iff d).1 (h d)
      rw [← h3, h2] at h4
      revert h4
      cases x.labelAt (.inl d) <;> simp
    · have h4 := (isCoherentAt_iff _).1 (h (D.smooth x.state d))
      rw [h3, h2] at h4
      revert h4
      cases x.labelAt (.inl d) <;> simp +contextual
  funext c
  have h2 := h1 (c, 0)
  have h3 := out_smooth (o := o) (c, 0)
  have h4 : o.out (c, 0 - 1) = !o.out (c, 0 + 1) := o.out_opp (c, 1)
  unfold PD.smooth at h2 h3
  by_contra h5
  by_cases h6 : D.isOver (c, 0) = x.state c
  · rw [if_pos h6] at h2
    rw [if_neg (h6.trans_ne h5), h4, h2, Bool.not_not] at h3
    simp at h3
  · rw [if_neg h6, h4] at h2
    rw [if_pos (by revert h5 h6; cases D.isOver (c, 0) <;> cases x.state c <;> simp)] at h3
    rw [h3] at h2
    simp at h2

/-- Lee's canonical generators.  A labelled resolution is coherent at every corner exactly when, for
one of the checkerboard colourings of the regions of the diagram, every circle is labelled by the
colour of the region on its left. -/
theorem forall_isCoherentAt_iff : (∀ d, IsCoherentAt D o x d) ↔ ∃ χ, D.IsCheckerboardColouring χ ∧
    ∀ d, o.out d = true → x.labelAt (.inl d) = χ (D.edge d) := by
  constructor
  · intro h
    refine ⟨_, isCheckerboardColouring h, fun d hd => ?_⟩
    simp [labelAt_edge, o.out_edge, hd]
  · rintro ⟨χ, hχ, h⟩ d
    have h1 : ∀ d, (x.labelAt (.inl d) ^^ o.out d) = χ d := fun d => by
      cases hd : o.out d
      · rw [← labelAt_edge, h _ (by rw [o.out_edge, hd]; rfl), D.edge_edge, Bool.xor_false]
      · rw [h d hd, hχ.2, Bool.xor_true, Bool.not_not]
    rw [isCoherentAt_iff, h1, h1, ← hχ.2, ← hχ.1 (D.edge d)]
    exact congrArg χ (congrArg D.rot (D.edge_edge d)).symm

/-- Every oriented link diagram has a labelled resolution that is coherent at every corner. -/
theorem exists_forall_isCoherentAt (D : PD) (o : D.Orientation) :
    ∃ x : EnhancedState D, ∀ d, IsCoherentAt D o x d := by
  obtain ⟨χ, hχ⟩ := D.isPlanar.exists_checkerboard
  have hrot : ∀ d, χ (D.rot d) = !χ d := fun d => by
    rw [← hχ.2, ← hχ.1 (D.edge d)]
    exact congrArg χ (congrArg D.rot (D.edge_edge d)).symm
  have key : ∀ d e, StateCircles.circleSetoid D.edge (D.smooth (D.seifertResolution o)) d e →
      (χ d ^^ o.out d) = (χ e ^^ o.out e) := by
    intro d e h
    induction h with
    | rel d e h =>
      rcases h with rfl | rfl
      · rw [hχ.2, o.out_edge, Bool.not_xor_not]
      · have h1 : χ (D.smooth (D.seifertResolution o) d) = !χ d := by
          unfold PD.smooth
          split
          · exact hrot d
          · rw [← Bool.not_not (χ _), ← hrot]
            exact congrArg (fun e => !χ e) (Prod.ext rfl (sub_add_cancel d.2 1))
        rw [h1, out_smooth, Bool.not_xor_not]
    | refl d => rfl
    | symm d e _ h => exact h.symm
    | trans d e f _ _ h h' => exact h.trans h'
  refine ⟨⟨D.seifertResolution o, Sum.elim (fun r => χ r.1 ^^ o.out r.1) fun _ => false⟩,
    forall_isCoherentAt_iff.2 ⟨χ, hχ, fun d hd => ?_⟩⟩
  refine (key _ _ (D.circleSetoid_circleRoot _ d)).symm.trans ?_
  rw [hd, hχ.2, Bool.xor_true]

/-- Circles that meet at a crossing have different labels. -/
theorem labelAt_opp (h : ∀ d, IsCoherentAt D o x d) (d : D.Dart) :
    x.labelAt (.inl (D.opp d)) ≠ x.labelAt (.inl d) := by
  have h1 := (isCoherentAt_iff d).1 (h d)
  have h2 := (isCoherentAt_iff _).1 (h (D.rot d))
  have h3 : D.opp d = D.rot (D.rot d) :=
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 = i + 1 + 1) d.2)
  rw [h1, ← h3, o.out_opp] at h2
  revert h2
  cases x.labelAt (.inl (D.opp d)) <;> cases x.labelAt (.inl d) <;> cases o.out d <;> simp

/-- Two strands along one region have the same label exactly when they run in opposite directions,
that is, when both or none of them have the region on their right. -/
theorem labelAt_eq_iff (h : ∀ d, IsCoherentAt D o x d) {a b : D.Dart}
    (hab : D.nextCorner.SameCycle a b) :
    x.labelAt (.inl a) = x.labelAt (.inl b) ↔ o.out a = o.out b := by
  have h1 := isCheckerboardColouring h
  have h2 : (x.labelAt (.inl b) ^^ o.out b) = (x.labelAt (.inl a) ^^ o.out a) := by
    obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
    clear hab
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact (h1.1 _).trans ih
  revert h2
  cases x.labelAt (.inl a) <;> cases x.labelAt (.inl b) <;> cases o.out a <;> cases o.out b <;> simp

/-- Two circles with a common region have the same label exactly when they are incoherently
oriented. -/
theorem labelAt_eq_iff_isIncoherent (h : ∀ d, IsCoherentAt D o x d) {a b : D.Dart}
    (hab : D.nextCorner.SameCycle a b) (hne : through D o a ≠ through D o b) :
    x.labelAt (.inl a) = x.labelAt (.inl b) ↔ IsIncoherent D o (through D o a) (through D o b) :=
  (labelAt_eq_iff h hab).trans (SeifertCircle.Sanity.isIncoherent_iff_of_region hne hab).symm

end Published2.KhovanovHomology.CoherentLabelsSanity
