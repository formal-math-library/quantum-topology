/-
Tests for the tangle diagrams with a single crossing.
-/
import Canon.Published3.VirtualTangle.Crossing

/-!
# Tests for the positive and the negative crossing

* The crossings have the stated signs, so that no positive crossing is a negative one.
* For `r = 1` and `r = 0` they are the two crossings whose strands run from the ends `0` and `1` to
  the ends `2` and `3`.
* They are all the diagrams in which the four darts of a single crossing are joined to the four ends
  without a virtual crossing.
-/

namespace Published3.OrientedVirtualTangleDiagram.CrossingSanity

open BarNatan

/-- Value: the positive crossing has sign `1` and the negative one has sign `-1`. -/
theorem sign_crossing : ∀ (p : Bool) (r : Fin 4) (c : Fin (crossing p r).numCrossings),
    sign (crossing p r) c = if p then 1 else -1 := by
  decide

/-- Non-example: a positive crossing is not a negative crossing, however its ends are numbered. -/
theorem not_isIso_crossing : ∀ r r' : Fin 4, ¬ IsIso (crossing true r) (crossing false r') := by
  decide

/-- Value: with both strands coming in at the ends `0` and `1` and going out at `2` and `3`, the
strand from `0` to `2` is over at the positive crossing, and the strand from `1` to `3` is over at
the negative crossing. -/
theorem crossing_upwards :
    (∀ q : Fin 4, (crossing true 1).start (Sum.inl q) = decide (q < 2)) ∧
      (∀ q : Fin 4, (crossing false 0).start (Sum.inl q) = decide (q < 2)) ∧
      (∀ c, (crossing true 1).oddOver c = false) ∧ ∀ c, (crossing false 0).oddOver c = true := by
  decide

/-- Property: the diagrams in which the darts `0`, `1`, `2`, `3` of a single crossing are joined to
the ends `0`, `1`, `2`, `3` are the positive and the negative crossings, each for one `r`. -/
theorem existsUnique_crossing (X : OrientedVirtualTangleDiagram 4) (o : Bool)
    (hX : X.toVirtualTangleDiagram = ⟨1, ArcDiagram.radial 4, fun _ => o⟩) :
    ∃! p : Bool × Fin 4, X = crossing p.1 p.2 := by
  obtain ⟨D, s, h1, h2⟩ := X
  obtain rfl : D = ⟨1, ArcDiagram.radial 4, fun _ => o⟩ := hX
  have h3 : ∀ q : Fin 4, s (Sum.inr ⟨(0 : Fin 1), q⟩) = !s (Sum.inl q) := fun q => h1 (Sum.inl q)
  have h4 : ∀ q : Fin 4, s (Sum.inl (q + 2)) = !s (Sum.inl q) := fun q => by
    have h := h2 (0 : Fin 1) q
    rw [h3, h3] at h
    exact Bool.not_inj h
  have key : ∀ o a b : Bool, ∃! p : Bool × Fin 4, o = decide (p.2 = 0 ∨ p.2 = 2) ∧
      a = (crossing p.1 p.2).start (Sum.inl 0) ∧ b = (crossing p.1 p.2).start (Sum.inl 1) := by
    unfold ExistsUnique
    beta_reduce
    decide
  obtain ⟨p, ⟨rfl, ha, hb⟩, hu⟩ := key o (s (Sum.inl 0)) (s (Sum.inl 1))
  refine ⟨p, ?_, fun p' hp' => hu p' ?_⟩
  · have h5 : ∀ q, s (Sum.inl q) = (crossing p.1 p.2).start (Sum.inl q) := by
      intro q
      have h6 : ∀ (p : Bool × Fin 4) (q : Fin 4), (crossing p.1 p.2).start (Sum.inl (q + 2)) =
          !(crossing p.1 p.2).start (Sum.inl q) := by
        decide
      fin_cases q
      · exact ha
      · exact hb
      · exact (h4 0).trans ((congrArg not ha).trans (h6 p 0).symm)
      · exact (h4 1).trans ((congrArg not hb).trans (h6 p 1).symm)
    have h7 : s = (crossing p.1 p.2).start := by
      funext x
      rcases x with q | ⟨c, q⟩
      · exact h5 q
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        exact (h3 q).trans ((congrArg not (h5 q)).trans
          ((crossing p.1 p.2).start_pair (Sum.inl q)).symm)
    subst h7
    rfl
  · have h5 := congrArg (fun X : OrientedVirtualTangleDiagram 4 => decide (∀ c, X.oddOver c)) hp'
    refine ⟨?_, congrArg (fun X => X.start (Sum.inl 0)) hp',
      congrArg (fun X => X.start (Sum.inl 1)) hp'⟩
    simpa [crossing] using h5

end Published3.OrientedVirtualTangleDiagram.CrossingSanity
