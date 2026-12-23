import Canon.PrTensor.Presentation.Proofs.Model.LevelTwo

/-!
# The exchange of two points and the diagram of a product

Along a map of subsets of two points that exchanges the points, the level diagram of a product of
collages restricts to that of the product with the two factors exchanged, on the nose.

## Main results

* `BraidedDualizability.TensModel.LevelData.pullback_ofProduct_of_exchange`
-/

universe u

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.TensModel

namespace UnitVect

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

/-- The colour of two points with the points exchanged. -/
def TwoPart.exchange : Option TwoPart → Option TwoPart
  | none => none
  | some .fst => some .snd
  | some .snd => some .fst
  | some .both => some .both

/-- Exchanging the points exchanges the factors of the collage of a colour. -/
theorem twoCollage_exchange : ∀ c : Option TwoPart,
    twoCollage A B C (TwoPart.exchange c) = twoCollage B A C c
  | none => rfl
  | some .fst => rfl
  | some .snd => rfl
  | some .both => rfl

variable (Φ : CollageProduct A B C) {t u v tu uv w' : Option TwoPart}

/-- Exchanging the points takes the products of splittings to those of the exchanged product. -/
theorem twoProd_exchange
    (q : TwoSplit (TwoPart.exchange t) (TwoPart.exchange u) (TwoPart.exchange w'))
    (p : TwoSplit t u w') : HEq (twoProd Φ q) (twoProd Φ.flip p) := by
  cases p with
  | left =>
    rcases u with _ | _ | _ | _ <;> (cases q; rfl)
  | right p =>
    cases p <;> (cases q; rfl)
  | pair => cases q; rfl
  | swap => cases q; rfl

/-- The unit of the empty colour is not changed. -/
theorem twoOne_exchange (hc : t = none) (hc' : TwoPart.exchange t = none) :
    HEq (twoOne A B C hc') (twoOne B A C hc) := by
  subst hc
  rfl

/-- Exchanging the points takes associativity to that of the exchanged product. -/
theorem twoα_exchange {i j : P} (h : i ≤ j)
    (q₁ : TwoSplit (TwoPart.exchange t) (TwoPart.exchange u) (TwoPart.exchange tu))
    (q₂ : TwoSplit (TwoPart.exchange tu) (TwoPart.exchange v) (TwoPart.exchange w'))
    (q₃ : TwoSplit (TwoPart.exchange u) (TwoPart.exchange v) (TwoPart.exchange uv))
    (q₄ : TwoSplit (TwoPart.exchange t) (TwoPart.exchange uv) (TwoPart.exchange w'))
    (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w') (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w') :
    HEq (twoα Φ q₁ q₂ q₃ q₄ h) (twoα Φ.flip p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  all_goals first
    | (cases q₁; cases q₂; cases q₃; cases q₄; rfl)
    | (rename Option TwoPart => c; rcases c with _ | _ | _ | _ <;>
        (cases q₁; cases q₂; cases q₃; cases q₄; rfl))
    | (rename TwoPart => p; cases p <;> (cases q₁; cases q₂; cases q₃; cases q₄; rfl))

/-- Exchanging the points takes symmetry to that of the exchanged product. -/
theorem twoσ_exchange {i j : P} (h : i ≤ j)
    (q₁ : TwoSplit (TwoPart.exchange t) (TwoPart.exchange u) (TwoPart.exchange w'))
    (q₂ : TwoSplit (TwoPart.exchange u) (TwoPart.exchange t) (TwoPart.exchange w'))
    (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') :
    HEq (twoσ Φ q₁ q₂ h) (twoσ Φ.flip p₁ p₂ h) := by
  cases p₁ <;> cases p₂
  all_goals first
    | (cases q₁; cases q₂; rfl)
    | (rename TwoPart => p; cases p <;> (cases q₁; cases q₂; rfl))

/-- Exchanging the points takes the unit isomorphism to that of the exchanged product. -/
theorem twoυ_exchange {i j : P} (h : i ≤ j) (ht : t = none) (ht' : TwoPart.exchange t = none)
    (q : TwoSplit (TwoPart.exchange t) (TwoPart.exchange u) (TwoPart.exchange u))
    (p : TwoSplit t u u) : HEq (twoυ Φ ht' q h) (twoυ Φ.flip ht p h) := by
  subst ht
  cases p with
  | left => rcases u with _ | _ | _ | _ <;> (cases q; rfl)

end UnitVect

namespace LevelData

open UnitVect

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

/-- Restricted along a map of subsets that exchanges the two points, the diagram of a product is
that of the exchanged product. -/
theorem pullback_ofProduct_of_exchange (Φ : CollageProduct A B C) {φ : ColourMap 2 2}
    (e : ∀ S, twoColour (φ.toFun S) = TwoPart.exchange (twoColour S)) :
    (ofProduct Φ).pullback φ OrderHom.id = ofProduct Φ.flip := by
  refine ext_of_heq (fun S ↦ ?_) (fun {T U W} s ↦ ?_) (fun {S} hS ↦ ?_)
    (fun {T U V TU UV W} h₁ h₂ h₃ h₄ _ _ h ↦ ?_) (fun {T U W} h₁ h₂ _ _ h ↦ ?_)
    (fun {E S} hE h₁ _ _ h ↦ ?_)
  · change (twoCollage A B C (twoColour (φ.toFun S))).restrict
      OrderHom.id = twoCollage B A C (twoColour S)
    rw [e S]
    exact twoCollage_exchange _
  · change HEq (twoProd Φ (TwoSplit.ofSum (φ.map_sum s)))
      (twoProd Φ.flip (TwoSplit.ofSum s))
    have q := TwoSplit.ofSum (φ.map_sum s)
    generalize TwoSplit.ofSum (φ.map_sum s) = q'
    revert q'
    rw [e T, e U, e W]
    exact fun q' ↦ twoProd_exchange Φ q' _
  · change HEq (twoOne A B C (twoColour_eq_none (φ.map_empty hS)))
      (twoOne B A C (twoColour_eq_none hS))
    generalize twoColour_eq_none (φ.map_empty hS) = hc'
    revert hc'
    rw [e S]
    exact fun hc' ↦ twoOne_exchange (twoColour_eq_none hS) hc'
  · change HEq
      (twoα Φ (TwoSplit.ofSum (φ.map_sum h₁))
        (TwoSplit.ofSum (φ.map_sum h₂))
        (TwoSplit.ofSum (φ.map_sum h₃))
        (TwoSplit.ofSum (φ.map_sum h₄)) h)
      (twoα Φ.flip (TwoSplit.ofSum h₁) (TwoSplit.ofSum h₂) (TwoSplit.ofSum h₃)
        (TwoSplit.ofSum h₄) h)
    generalize TwoSplit.ofSum (φ.map_sum h₁) = q₁,
      TwoSplit.ofSum (φ.map_sum h₂) = q₂,
      TwoSplit.ofSum (φ.map_sum h₃) = q₃,
      TwoSplit.ofSum (φ.map_sum h₄) = q₄
    revert q₁ q₂ q₃ q₄
    rw [e T, e U, e V, e TU, e UV, e W]
    exact fun q₁ q₂ q₃ q₄ ↦ twoα_exchange Φ h q₁ q₂ q₃ q₄ _ _ _ _
  · change HEq (twoσ Φ (TwoSplit.ofSum (φ.map_sum h₁))
        (TwoSplit.ofSum (φ.map_sum h₂)) h)
      (twoσ Φ.flip (TwoSplit.ofSum h₁) (TwoSplit.ofSum h₂) h)
    generalize TwoSplit.ofSum (φ.map_sum h₁) = q₁,
      TwoSplit.ofSum (φ.map_sum h₂) = q₂
    revert q₁ q₂
    rw [e T, e U, e W]
    exact fun q₁ q₂ ↦ twoσ_exchange Φ h q₁ q₂ _ _
  · change HEq (twoυ Φ (twoColour_eq_none (φ.map_empty hE))
        (TwoSplit.ofSum (φ.map_sum h₁)) h)
      (twoυ Φ.flip (twoColour_eq_none hE) (TwoSplit.ofSum h₁) h)
    generalize twoColour_eq_none (φ.map_empty hE) = hc',
      TwoSplit.ofSum (φ.map_sum h₁) = q
    revert hc' q
    rw [e E, e S]
    exact fun hc' q ↦ twoυ_exchange Φ h _ hc' q _

end LevelData

end BraidedDualizability.TensModel

end
