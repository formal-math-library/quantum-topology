/-
Tests of `ParenthesizedTangleB`: a strand with the monomial `x` on both faces, and no other
monomial; the two bracketings of three parallel strands; the half circles and the crossing, whose
monomials are forced; the degrees as the lengths of the words of signs; closed tangles; which
monomials a tangle admits; the oriented tangle as a class of parametrised tangles; products.
-/
import Canon.Tangle.Parenthesized
import Canon.Tangle.Elementary
import Canon.Tangle.Product
import Canon.Lemmas.Tangle.Parenthesized
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.ProductWords

namespace ParenthesizedTangleBSanity

open NonAssocWord TangleB

variable {a c : ℕ}

/-! ### The oriented tangle -/

/-- The tangle of a parenthesized tangle is an oriented tangle, given by any of its
parametrisations: if `T` is one of them, then `T'` is another one exactly when it is obtained
from `T` by an orientation-preserving change of parametrisation. -/
theorem tangle_eq_iff_isReparam (P : ParenthesizedTangleB a c) (T T' : TangleB a c)
    (hT : P.tangle = Quot.mk _ T) : P.tangle = Quot.mk _ T' ↔ T.IsReparam T' := by
  rw [hT]
  exact quot_mk_isReparam_eq_iff

/-- A parenthesized tangle is the triple of its oriented tangle and its two monomials: two of
them with the same three members are equal. -/
theorem eq_iff (P P' : ParenthesizedTangleB a c) :
    P = P' ↔ P.tangle = P'.tangle ∧ P.upper = P'.upper ∧ P.lower = P'.lower := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩
    cases P
    cases P'
    cases h₁
    cases h₂
    cases h₃
    rfl

/-- The tangle is oriented: a parenthesized tangle on a vertical strand directed downwards is
not a parenthesized tangle on the same strand directed upwards. -/
theorem ne_of_strands_true_of_strands_false (P P' : ParenthesizedTangleB 1 0)
    (h : P.tangle = Quot.mk _ (strands [true])) (h' : P'.tangle = Quot.mk _ (strands [false])) :
    P ≠ P' := by
  rintro rfl
  have h1 := ((tangle_eq_iff_isReparam P _ _ h).1 h').topWord_eq
  rw [strands_topWord, strands_topWord] at h1
  exact absurd h1 (by decide)

/-! ### The degrees -/

/-- The degrees of the two monomials are the numbers of letters of the two words of signs of any
parametrisation of the tangle: one factor `x` for each end point on the top face, and one for
each end point on the bottom face. -/
theorem length_upper_lower (P : ParenthesizedTangleB a c) (T : TangleB a c)
    (h : Quot.mk _ T = P.tangle) :
    P.upper.length = T.topWord.length ∧ P.lower.length = T.botWord.length :=
  ⟨(P.degree_upper T h).trans T.ncard_carrier_top, (P.degree_lower T h).trans T.ncard_carrier_bot⟩

/-- The monomials that a tangle admits are all those of the right degrees: `(T, u, v)` is a
parenthesized tangle exactly when `u` has as many factors as `T` has end points on the top face
and `v` as many as `T` has end points on the bottom face. -/
theorem exists_upper_lower_iff (T : TangleB a c) (u v : NonAssocWord Unit) :
    (∃ P : ParenthesizedTangleB a c, P.tangle = Quot.mk _ T ∧ P.upper = u ∧ P.lower = v) ↔
      u.length = T.topWord.length ∧ v.length = T.botWord.length := by
  constructor
  · rintro ⟨P, hP, rfl, rfl⟩
    exact length_upper_lower P T hP.symm
  · rintro ⟨hu, hv⟩
    exact ⟨⟨Quot.mk _ T, u, v,
      fun T' h => hu.trans (ncard_carrier_top_of_quot_mk_eq h).symm,
      fun T' h => hv.trans (ncard_carrier_bot_of_quot_mk_eq h).symm⟩, rfl, rfl, rfl⟩

/-- Every tangle underlies a parenthesized tangle. -/
theorem exists_tangle_eq (T : TangleB a c) :
    ∃ P : ParenthesizedTangleB a c, P.tangle = Quot.mk _ T := by
  obtain ⟨u, hu⟩ := exists_length_eq T.topWord.length
  obtain ⟨v, hv⟩ := exists_length_eq T.botWord.length
  obtain ⟨P, hP, -, -⟩ := (exists_upper_lower_iff T u v).2 ⟨hu, hv⟩
  exact ⟨P, hP⟩

/-- Each interval component has two end points: the degrees of the two monomials add up to twice
the number of interval components. -/
theorem length_upper_add_length_lower (P : ParenthesizedTangleB a c) :
    P.upper.length + P.lower.length = 2 * a := by
  obtain ⟨T, hT⟩ := Quot.exists_rep P.tangle
  rw [(length_upper_lower P T hT).1, (length_upper_lower P T hT).2]
  exact T.length_topWord_add_length_botWord

/-- A tangle without interval components has no boundary points: both its monomials are the
empty monomial. -/
theorem upper_lower_of_no_arcs (P : ParenthesizedTangleB 0 c) : P.upper = 1 ∧ P.lower = 1 := by
  have h := length_upper_add_length_lower P
  exact ⟨length_eq_zero_iff.1 (by omega), length_eq_zero_iff.1 (by omega)⟩

/-! ### Examples -/

/-- One vertical strand with the monomial `x` on both faces is a parenthesized tangle. -/
theorem exists_strand :
    ∃ P : ParenthesizedTangleB 1 0,
      P.tangle = Quot.mk _ (strands [true]) ∧ P.upper = of () ∧ P.lower = of () :=
  (exists_upper_lower_iff _ _ _).2
    ⟨by rw [strands_topWord]; rfl, by rw [strands_botWord]; rfl⟩

/-- The monomials of a strand are forced: both are `x`, whichever way the strand is directed. -/
theorem upper_lower_of_strand (P : ParenthesizedTangleB 1 0) (b : Bool)
    (h : P.tangle = Quot.mk _ (strands [b])) : P.upper = of () ∧ P.lower = of () := by
  obtain ⟨hu, hv⟩ := length_upper_lower P _ h.symm
  rw [strands_topWord] at hu
  rw [strands_botWord] at hv
  exact ⟨length_eq_one_iff.1 hu, length_eq_one_iff.1 hv⟩

/-- A strand with the monomial `xx` on its upper boundary point is not a parenthesized tangle:
the degree is wrong. -/
theorem not_exists_strand_mul :
    ¬ ∃ P : ParenthesizedTangleB 1 0,
      P.tangle = Quot.mk _ (strands [true]) ∧ P.upper = of () * of () := by
  rintro ⟨P, hP, hu⟩
  have h := (upper_lower_of_strand P true hP).1
  rw [hu] at h
  exact absurd (congrArg NonAssocWord.length h) (by decide)

/-- The monomials are data. The trivial tangle on three strands carries two bracketings of its
upper boundary points, `(xx)x` and `x(xx)`, and these give different parenthesized tangles on
the same tangle. -/
theorem exists_strands_three_ne :
    ∃ P P' : ParenthesizedTangleB 3 0,
      P.tangle = Quot.mk _ (strands [true, true, true]) ∧ P'.tangle = P.tangle ∧
        P.upper = of () * of () * of () ∧ P'.upper = of () * (of () * of ()) ∧
        P.lower = P'.lower ∧ P ≠ P' := by
  have ht : (strands [true, true, true]).topWord.length = 3 := by
    rw [strands_topWord]; rfl
  have hb : (strands [true, true, true]).botWord.length = 3 := by
    rw [strands_botWord]; rfl
  obtain ⟨P, hP, hu, hl⟩ := (exists_upper_lower_iff (strands [true, true, true])
    (of () * of () * of ()) (of () * of () * of ())).2 ⟨ht.symm ▸ rfl, hb.symm ▸ rfl⟩
  obtain ⟨P', hP', hu', hl'⟩ := (exists_upper_lower_iff (strands [true, true, true])
    (of () * (of () * of ())) (of () * of () * of ())).2 ⟨ht.symm ▸ rfl, hb.symm ▸ rfl⟩
  refine ⟨P, P', hP, hP'.trans hP.symm, hu, hu', hl.trans hl'.symm, fun h => ?_⟩
  rw [h, hu'] at hu
  exact mul_mul_ne hu.symm

/-- These are the only two: on a tangle with three upper boundary points, the upper monomial of
a parenthesized tangle is `(xx)x` or `x(xx)`. -/
theorem upper_of_three (P : ParenthesizedTangleB a c) (T : TangleB a c)
    (hT : Quot.mk _ T = P.tangle) (h : T.topWord.length = 3) :
    P.upper = of () * of () * of () ∨ P.upper = of () * (of () * of ()) :=
  length_eq_three_iff.1 ((length_upper_lower P T hT).1.trans h)

/-- The half circle standing on the bottom face has no upper boundary point and two lower ones:
its upper monomial is empty and its lower monomial is `xx`. -/
theorem upper_lower_of_cap (P : ParenthesizedTangleB 1 0) (r : Bool)
    (h : P.tangle = Quot.mk _ (cap r)) : P.upper = 1 ∧ P.lower = of () * of () := by
  obtain ⟨hu, hv⟩ := length_upper_lower P _ h.symm
  rw [cap_topWord] at hu
  rw [cap_botWord] at hv
  exact ⟨length_eq_zero_iff.1 hu, length_eq_two_iff.1 hv⟩

/-- The half circle hanging from the top face has two upper boundary points and no lower one:
its upper monomial is `xx` and its lower monomial is empty. -/
theorem upper_lower_of_cup (P : ParenthesizedTangleB 1 0) (r : Bool)
    (h : P.tangle = Quot.mk _ (cup r)) : P.upper = of () * of () ∧ P.lower = 1 := by
  obtain ⟨hu, hv⟩ := length_upper_lower P _ h.symm
  rw [cup_topWord] at hu
  rw [cup_botWord] at hv
  exact ⟨length_eq_two_iff.1 hu, length_eq_zero_iff.1 hv⟩

/-- Two strands that cross have two boundary points on each face: both monomials are `xx`. -/
theorem upper_lower_of_crossing (P : ParenthesizedTangleB 2 0) (pos up₀ up₁ : Bool)
    (h : P.tangle = Quot.mk _ (crossing pos up₀ up₁)) :
    P.upper = of () * of () ∧ P.lower = of () * of () := by
  obtain ⟨hu, hv⟩ := length_upper_lower P _ h.symm
  rw [crossing_topWord] at hu
  rw [crossing_botWord] at hv
  exact ⟨length_eq_two_iff.1 hu, length_eq_two_iff.1 hv⟩

/-! ### Products -/

/-- Parenthesized tangles can be stacked. If `T` is a product of a parametrisation `T₁` of the
tangle of `P₁`, on top, and a parametrisation `T₂` of the tangle of `P₂`, then the lower monomial
of `P₁` and the upper monomial of `P₂` have the same degree, and `T` with the upper monomial of
`P₁` and the lower monomial of `P₂` is a parenthesized tangle. -/
theorem exists_of_isProduct {a₁ c₁ a₂ c₂ : ℕ} (P₁ : ParenthesizedTangleB a₁ c₁)
    (P₂ : ParenthesizedTangleB a₂ c₂) (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (T : TangleB a c)
    (h₁ : Quot.mk _ T₁ = P₁.tangle) (h₂ : Quot.mk _ T₂ = P₂.tangle)
    (h : IsProduct T₁ T₂ T) :
    P₁.lower.length = P₂.upper.length ∧
      ∃ P : ParenthesizedTangleB a c, P.tangle = Quot.mk _ T ∧ P.upper = P₁.upper ∧
        P.lower = P₂.lower :=
  ⟨(length_upper_lower P₁ T₁ h₁).2.trans
      ((congrArg List.length h.botWord_eq_topWord).trans (length_upper_lower P₂ T₂ h₂).1.symm),
    (exists_upper_lower_iff _ _ _).2
      ⟨(length_upper_lower P₁ T₁ h₁).1.trans (congrArg List.length h.topWord_eq).symm,
        (length_upper_lower P₂ T₂ h₂).2.trans (congrArg List.length h.botWord_eq).symm⟩⟩

end ParenthesizedTangleBSanity
