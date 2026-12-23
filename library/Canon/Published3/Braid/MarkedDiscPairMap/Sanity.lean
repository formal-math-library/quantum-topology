import Canon.Braid.Homological.HalfTwist
import Canon.Published3.Braid.MarkedDiscPairMap

/-!
# Tests for the action of a map of marked discs on pairs

* Its values, and the action of a composite and of the identity.
* For `Q = P` it is the action on the space of pairs in the library.
* The half twist of the disc with two marked points moves the pair `{1 / 4, 1}`.
-/

namespace Published3.MarkedDiscPairMapSanity

open Braid Metric

variable {P Q S : Finset (ball (0 : ℂ) 1)} {h k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- Value. The pair `{x, y}` goes to `{h x, h y}`. -/
theorem pairMap_mk (hh : IsMarkedDiscMap P Q h) {x y : closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) ∉ punctures P) (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    hh.pairMap (PairConfig.mk P x y hx hy hxy) = PairConfig.mk Q (h x) (h y) ((hh.2 x).not.2 hx)
      ((hh.2 y).not.2 hy) (h.injective.ne hxy) :=
  rfl

/-- Property. The action of a composite on pairs is the composite of the actions. -/
theorem pairMap_trans (hh : IsMarkedDiscMap P Q h) (hk : IsMarkedDiscMap Q S k)
    (hhk : IsMarkedDiscMap P S (h.trans k)) : hhk.pairMap = hh.pairMap.trans hk.pairMap := by
  ext c
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- Property. The identity of the disc acts by the identity. -/
theorem pairMap_refl (hh : IsMarkedDiscMap P P (Homeomorph.refl _)) :
    hh.pairMap = Homeomorph.refl _ := by
  ext c
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- Link. For `Q = P` it is the action of the homeomorphism on the space of pairs in the library. -/
theorem pairMap_eq_map (hh : IsMarkedDiscMap P P h) : hh.pairMap = PairConfig.map P ⟨h, hh⟩ := by
  ext c
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- Value. The half twist of the disc with two marked points carries the pair `{1 / 4, 1}` to
`{-1 / 4, 1}`. -/
theorem pairMap_halfTwist
    (hh : IsMarkedDiscMap (standardPunctures 2) (standardPunctures 2) (halfTwist 2 0).1)
    {x x' y : closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ punctures (standardPunctures 2))
    (hx' : (x' : ℂ) ∉ punctures (standardPunctures 2))
    (hy : (y : ℂ) ∉ punctures (standardPunctures 2)) (hxy : x ≠ y) (hxy' : x' ≠ y)
    (h1 : (x : ℂ) = 1 / 4) (h2 : (x' : ℂ) = -1 / 4) (h3 : (y : ℂ) = 1) :
    hh.pairMap (PairConfig.mk _ x y hx hy hxy) = PairConfig.mk _ x' y hx' hy hxy' := by
  have h0 : (standardMid 2 0 : ℂ) = 0 := by norm_num [standardMid]
  have hy' : (halfTwist 2 0).1 y = y := hh.1 y (by rw [h3]; norm_num)
  have e : ((halfTwist 2 0).1 x : ℂ) =
      DiscTwist.rotate (standardMid 2 0 : ℂ) (2 / (((2 : ℕ) : ℝ) + 1)) Real.pi x := rfl
  have hx1 : (halfTwist 2 0).1 x = x' := by
    refine Subtype.ext ?_
    rw [e, DiscTwist.rotate_pi_of_le_half (by norm_num), h0, h1, h2]
    · norm_num
    · rw [h0, h1]
      norm_num
  refine Quotient.sound (Or.inl ?_)
  exact Prod.ext hx1 hy'

end Published3.MarkedDiscPairMapSanity
