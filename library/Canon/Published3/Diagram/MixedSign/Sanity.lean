/-
Tests for the mixed signs of the crossings of a link diagram.
-/
import Canon.Diagram.Linking.Sanity
import Canon.Diagram.Witnesses.ThreeComponent
import Canon.Published3.Diagram.MixedSign

/-!
# Tests for mixed signs

The values on the Hopf link, on knots and on the Whitehead link; the sum over all crossings, which
is the sum of the linking numbers of all ordered pairs of different components and so twice the
linking number of a link with two components; and the behaviour under the mirror image.
-/

namespace Published3

namespace MixedSignSanity

open Diagram Diagram.Example Diagram.PD

/-- Both crossings of the Hopf link are mixed: their mixed signs are `1` when the link is directed
with linking number `1`, and `-1` when one component is reversed. -/
theorem mixedSign_hopf :
    (∀ c, mixedSign hopf hopfOrientation c = 1) ∧
      ∀ c, mixedSign hopf hopfOrientationNeg c = -1 := by
  decide

/-- On a diagram of a link with one component every mixed sign is `0`. -/
theorem mixedSign_of_card_component (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (c : D.Crossing) : mixedSign D o c = 0 := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 h
  exact if_neg fun hc => hc ((ha _).trans (ha _).symm)

/-- The three crossings of the left-handed trefoil have the sign `-1` and the mixed sign `0`. -/
theorem mixedSign_trefoilLeft :
    (∀ c, trefoilLeft.sign trefoilLeftOrientation c = -1) ∧
      ∀ c, mixedSign trefoilLeft trefoilLeftOrientation c = 0 := by
  decide

/-- In the standard diagram of the Whitehead link two crossings have the mixed sign `1`, two have
`-1`, and the crossing of one component with itself, whose sign is `-1`, has `0`. -/
theorem card_mixedSign_whitehead :
    (Finset.univ.filter fun c =>
        mixedSign whitehead LinkingSanity.whiteheadOrientation c = 1).card = 2 ∧
      (Finset.univ.filter fun c =>
        mixedSign whitehead LinkingSanity.whiteheadOrientation c = -1).card = 2 ∧
      (Finset.univ.filter fun c =>
        mixedSign whitehead LinkingSanity.whiteheadOrientation c = 0).card = 1 := by
  decide

/-- The sum of the mixed signs over all crossings is the sum of the linking numbers of all ordered
pairs of different components. -/
theorem sum_mixedSign (D : PD) (o : D.Orientation) :
    ∑ c, mixedSign D o c = ∑ a, ∑ b, if a = b then 0 else D.linking o a b := by
  have h : ∀ a b, (if a = b then 0 else D.linking o a b) =
      ∑ c, if D.overComponent c = a then if D.underComponent c = b then mixedSign D o c else 0
        else 0 := by
    intro a b
    rw [LinkingSanity.linking_eq_sum]
    split_ifs with hab
    · refine (Finset.sum_eq_zero fun c _ => ?_).symm
      split_ifs with h1 h2
      · exact if_neg fun hc => hc (h1.trans (hab.trans h2.symm))
      · rfl
      · rfl
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [ite_and]
      split_ifs with h1 h2
      · exact (if_pos fun hc => hab (h1.symm.trans (hc.trans h2))).symm
      · rfl
      · rfl
  simp_rw [h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- **Half the sum of the mixed signs is the linking number**: for a link with the two components
`a` and `b` the sum is twice their linking number. -/
theorem sum_mixedSign_eq_two_mul_linking (D : PD) (o : D.Orientation) {a b : D.Component}
    (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b) : ∑ c, mixedSign D o c = 2 * D.linking o a b := by
  have hu : (Finset.univ : Finset D.Component) = {a, b} := by
    ext x
    simpa using h x
  rw [sum_mixedSign, hu, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, if_pos rfl,
    if_neg hab, if_neg hab.symm, if_pos rfl, zero_add, add_zero, LinkingSanity.linking_symm D o b a,
    two_mul]

/-- The writhe of a diagram is the sum of the mixed signs and of the writhes of the single
components. -/
theorem writhe_eq_sum_mixedSign_add (D : PD) (o : D.Orientation) :
    D.writhe o = ∑ c, mixedSign D o c + ∑ a, D.linking o a a := by
  rw [sum_mixedSign, ← LinkingSanity.sum_linking, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ b, D.linking o a b =
      (if a = b then 0 else D.linking o a b) + if a = b then D.linking o a a else 0 := by
    intro b
    split_ifs with hab
    · rw [hab, zero_add]
    · rw [add_zero]
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib]
  simp

/-- In the diagram `threeComponent` only the first two components are linked, with linking number
`2`; the mixed signs add up to `4`. -/
theorem sum_mixedSign_threeComponent :
    ∑ c, mixedSign threeComponent threeComponentOrientation c = 4 := by
  decide +kernel

/-- Exchanging over and under at all crossings changes every mixed sign into its negative. -/
theorem mixedSign_mirror (D : PD) (o : D.Orientation) (c : D.Crossing) :
    mixedSign D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = -mixedSign D o c := by
  have hs : D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = -D.sign o c := by
    have key : ∀ x y : Bool, (if x != !y then (1 : ℤ) else -1) = -if x != y then 1 else -1 := by
      decide
    exact key (o.out (c, 0) == o.out (c, 1)) (D.oddOver c)
  have hm : D.mirror.IsMixedCrossing c ↔ D.IsMixedCrossing c := by
    unfold IsMixedCrossing
    rw [LinkingSanity.overComponent_mirror, LinkingSanity.underComponent_mirror]
    exact ne_comm
  unfold mixedSign
  by_cases h : D.IsMixedCrossing c
  · rw [if_pos h, if_pos (hm.2 h), hs]
  · rw [if_neg h, if_neg fun h' => h (hm.1 h'), neg_zero]

end MixedSignSanity

end Published3
