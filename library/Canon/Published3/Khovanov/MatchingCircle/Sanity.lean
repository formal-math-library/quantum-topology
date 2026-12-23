import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.MatchingCircle

/-!
# Tests for the circles of two crossingless matchings

The classes are the circles of the closure of the vertical flat tangle, the circles of a matching
with its own mirror image are its arcs, and the two matchings of four points form one circle.
-/

namespace Published3.Khovanov.CircleRelationSanity

open KhovanovArc SmallTangles

variable {n : ℕ} (a b : Matching n)

/-- The classes of points are the circles of `W(b) a` that pass through them. -/
theorem exists_equiv_circle :
    ∃ e : Quotient (circleRelation a b) ≃ Circle (vertical n) (verticalState n) a b,
      ∀ i : Fin (2 * n), e (Quotient.mk _ i) = Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i))) :=
  ⟨(circleEquiv a b).symm, fun _ => rfl⟩

/-- For matchings given as involutions of the points the relation is the one that counts the
circles in the linear Temperley–Lieb category. -/
theorem circleRelation_eq_circles :
    circleRelation a b = a.toCrossingless.circles b.toCrossingless :=
  rfl

/-- The order of the two matchings does not matter. -/
theorem circleRelation_comm : circleRelation a b = circleRelation b a := by
  simp only [circleRelation, or_comm]

/-- The circles of `W(a) a` are the arcs of `a`. -/
theorem circleRelation_self (i j : Fin (2 * n)) :
    circleRelation a a i j ↔ j = i ∨ j = a.partner i := by
  constructor
  · intro h
    induction h with
    | rel i j h => exact Or.inr (by rcases h with rfl | rfl <;> rfl)
    | refl => exact Or.inl rfl
    | symm i j _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (a.partner_partner i).symm
    | trans i j k _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (a.partner_partner i)
  · rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The matching of four points by two arcs side by side and the one by two nested arcs form one
circle. -/
theorem circleRelation_side_nest (i j : Fin (2 * 2)) :
    circleRelation sideMatching nestMatching i j := by
  let R := circleRelation sideMatching nestMatching
  have h1 : R 0 1 := Relation.EqvGen.rel _ _ (Or.inl (by decide))
  have h2 : R 1 2 := Relation.EqvGen.rel _ _ (Or.inr (by decide))
  have h3 : R 0 3 := Relation.EqvGen.rel _ _ (Or.inr (by decide))
  have h : ∀ i, R 0 i := fun i => by
    fin_cases i
    exacts [R.refl' _, h1, R.trans' h1 h2, h3]
  exact R.trans' (R.symm' (h i)) (h j)

/-- The matching by two arcs side by side has two circles with its own mirror image. -/
theorem not_circleRelation_side : ¬circleRelation sideMatching sideMatching 0 2 := fun h => by
  have := (circleRelation_self sideMatching _ _).1 h
  revert this
  decide

end Published3.Khovanov.CircleRelationSanity
