import Canon.Lemmas.Links3.Khovanov.ClosedArcs
import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.CloseTop

/-!
# Tests for closing a flat tangle from above

Vertical segments give the matching back, two bottom end points are joined exactly when they lie on
one curve, and the two resolutions of a crossing between the two middle ones of four strands give
the two matchings of four points.
-/

namespace Published3.Khovanov.CloseTopSanity

open KhovanovArc SmallTangles TangleB TemperleyLiebB

variable {m n : ℕ}

/-- Two bottom end points are joined exactly when they are different and lie on one curve of the
flat tangle closed from above. -/
theorem closeTop_partner_eq_iff (D : PD (2 * n) (2 * m)) (s : D.State) (e : Matching m)
    (i j : Fin (2 * n)) : (closeTop D s e).partner i = j ↔ j ≠ i ∧
      circleSetoid D (Sum.map (D.smooth s) (Sum.map id e.partner)) (Sum.inl (Sum.inr (Sum.inl i)))
        (Sum.inl (Sum.inr (Sum.inl j))) := by
  rw [← stack_flipPartner_eq_iff]
  have h : Sum.swap ((stack (D.partner s) (flipPartner e.1)).1 (Sum.inl i)) =
      Sum.inr ((closeTop D s e).partner i) := (closeTop D s e).apply_inr i
  rw [← Sum.swap_leftInverse.injective.eq_iff, h]
  exact Sum.inr_injective.eq_iff.symm

/-- Closing vertical segments gives the matching back. -/
theorem closeTop_vertical (e : Matching n) :
    closeTop (vertical n) (fun k => k.elim0) e = e := by
  have h : ∀ i, (closeTop (vertical n) (fun k => k.elim0) e).partner i = e.partner i := fun i =>
    (closeTop_partner_eq_iff _ _ _ _ _).2 ⟨e.partner_ne i,
      Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inr i))) _ (.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inr (e.partner i)))) _
          (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl)))⟩
  refine Subtype.ext (funext fun p => ?_)
  rcases p with p | i
  · exact p.elim0
  · rw [Matching.apply_inr, Matching.apply_inr, h]

/-- The 0-resolution of the crossing gives vertical segments, the 1-resolution joins the two middle
points. -/
theorem closeTop_middleCrossing :
    closeTop middleCrossing (fun _ => false) sideMatching = sideMatching ∧
      closeTop middleCrossing (fun _ => true) sideMatching = nestMatching := by
  decide +kernel

/-- A circle that the two middle points of the 1-resolution form with the matching is removed. -/
theorem closeTop_middleCrossing_nestMatching :
    closeTop middleCrossing (fun _ => true) nestMatching = nestMatching := by
  decide +kernel

end Published3.Khovanov.CloseTopSanity
