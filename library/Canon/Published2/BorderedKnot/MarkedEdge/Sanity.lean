import Canon.BorderedKnot.KauffmanState.Sanity
import Canon.Lemmas.Links2.BorderedKnot.Diagrams
import Canon.Published2.BorderedKnot.MarkedEdge

/-!
# Tests of the marked edge and the contributions of corners
-/

namespace Published2.BorderedKnotMarkedEdgeTests

open _root_.Published2.BorderedKnot _root_.BorderedKnot
open BorderedKnotExamples Diagram

variable {D : MarkedSlicedDiagram}

/-- Link. The regions that a Kauffman state leaves free are the two regions at the marked edge. -/
theorem markedRegions_eq : D.markedRegions = {outerRegion D, innerRegion D} := rfl

theorem mergeInterval_mod {c t : ℕ} (hc : 1 ≤ c) (ht : t ≠ c) :
    mergeInterval c t % 2 = t % 2 := by
  unfold mergeInterval; split_ifs <;> omega

/-- The colour of a region in the checkerboard colouring: the parity of the number of strands to the
left of a point. -/
def colour (D : MarkedSlicedDiagram) : D.Region → ℕ :=
  Quot.lift (fun p => p.1.2 % 2) fun p q h => by
    obtain ⟨-, -, t, ht, h⟩ := h
    have hc : 1 ≤ pieceIndex (Sliced.layer D.word p.1.1) := Nat.le_add_left 1 _
    have key := mergeInterval_mod hc ht
    revert h
    split <;> rintro ⟨e, e'⟩
    · exact (congrArg (· % 2) e').trans (key.trans (congrArg (· % 2) e.symm))
    · exact (congrArg (· % 2) e).trans (key.symm.trans (congrArg (· % 2) e'.symm))
    · exact congrArg (· % 2) (e.trans e'.symm)

theorem colour_regionOf {p : ℕ × ℕ}
    (h : p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true) :
    colour D (D.regionOf p) = p.2 % 2 := by
  rw [KauffmanStateSanity.regionOf_pos h]; rfl

/-- Property. The two regions at the marked edge are distinct: they lie on its two sides. -/
theorem outerRegion_ne_innerRegion : outerRegion D ≠ innerRegion D := by
  intro h
  have h0 := colour_regionOf (D := D) (p := (0, 0)) ⟨Nat.zero_le _, Nat.zero_le _⟩
  have h1 := colour_regionOf (D := D) (p := (D.word.length - 1, 1)) ⟨Nat.sub_le _ _, by
    have h := (KauffmanStateSanity.bridge_position D).2
    rw [List.getLast?_eq_getElem?] at h
    unfold Sliced.layer
    rw [List.getD_eq_getElem?_getD, h]
    show 1 ≤ simpleEnds [Elementary.min] true
    decide⟩
  exact Nat.zero_ne_one (h0.symm.trans ((congrArg _ h).trans h1))

/-- Property. A knot diagram has as many crossings as regions away from the marked edge. -/
theorem card_other_regions :
    Nat.card {r : D.Region // r ≠ outerRegion D ∧ r ≠ innerRegion D} = D.numCrossings := by
  have h := KauffmanStateSanity.card_region D
  have hf : Finite D.Region := Nat.finite_of_card_ne_zero (by omega)
  have e : {r : D.Region | r ≠ outerRegion D ∧ r ≠ innerRegion D} = (D.markedRegions)ᶜ := by
    ext r; simp [markedRegions_eq]
  have hm : D.markedRegions.ncard = 2 := Set.ncard_pair outerRegion_ne_innerRegion
  have := Set.ncard_add_ncard_compl D.markedRegions
  rw [← e, hm, h] at this
  exact Nat.add_left_cancel (this.trans (Nat.add_comm _ _))

/-- Value. In the closure of `σ₁³` the unbounded region is the one left of all strands, and the
region between the two outermost strands is the other one at the marked edge. -/
theorem trefoil_regions :
    outerRegion trefoil = trefoil.regionOf (4, 0) ∧ innerRegion trefoil = trefoil.regionOf (1, 1) ∧
      innerRegion trefoil ≠ trefoil.regionOf (3, 1) := by
  have h : ∀ p ∈ KauffmanStateSanity.intervals trefoil.word,
      ∀ p' ∈ KauffmanStateSanity.intervals trefoil.word, trefoil.regionOf p = trefoil.regionOf p' ↔
        KauffmanStateSanity.label p = KauffmanStateSanity.label p' := fun p hp p' hp' => by
    rw [← KauffmanStateSanity.regionEquiv_regionOf p hp,
      ← KauffmanStateSanity.regionEquiv_regionOf p' hp', Equiv.apply_eq_iff_eq]
    exact Iff.rfl
  exact ⟨(h _ (by decide) _ (by decide)).2 (by decide), (h _ (by decide) _ (by decide)).2 (by decide),
    fun e => absurd ((h _ (by decide) _ (by decide)).1 e) (by decide)⟩

/-- Link. The Maslov grading of a Kauffman state is the sum of the contributions of its corners. -/
theorem stateMaslov_eq (q : List Corner) :
    D.stateMaslov q = ∑ i, maslovContribution D i (q.getD i .north) := rfl

/-- Link. The Alexander grading of a Kauffman state is the sum of the contributions of its
corners. -/
theorem stateAlexander_eq (q : List Corner) :
    D.stateAlexander q = ∑ i, alexanderContribution D i (q.getD i .north) := rfl

/-- Value. The contributions of the corners of a positive crossing whose strands both run
upwards. -/
theorem contribution_trefoil (i : Fin trefoil.numCrossings) (q : Corner) :
    maslovContribution trefoil i q = (if q = .north then -1 else 0) ∧
      alexanderContribution trefoil i q =
        (if q = .north then -1 / 2 else if q = .south then 1 / 2 else 0) := by
  revert i q
  decide +kernel

/-- Value. A negative crossing has the opposite contributions. -/
theorem contribution_trefoilNeg (i : Fin trefoilNeg.numCrossings) (q : Corner) :
    maslovContribution trefoilNeg i q = (if q = .north then 1 else 0) ∧
      alexanderContribution trefoilNeg i q =
        (if q = .north then 1 / 2 else if q = .south then -1 / 2 else 0) := by
  revert i q
  decide +kernel

/-- Value. The contributions depend on the directions of the strands: if below the crossing the left
one points down and the right one up, then they are not zero at the west and at the east. -/
theorem contribution_twist (i : Fin twist.numCrossings) (q : Corner) :
    maslovContribution twist i q = (if q = .west then 1 else 0) ∧
      alexanderContribution twist i q =
        (if q = .west then 1 / 2 else if q = .east then -1 / 2 else 0) := by
  revert i q
  decide +kernel

end Published2.BorderedKnotMarkedEdgeTests
