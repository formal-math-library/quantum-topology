import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace
import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# Invariants of a word of oriented labels: pairing and rotation

For a word of ends, each a colour with a direction, the morphisms from the unit to its tensor
product are the states of a polygon whose sides carry these ends. They pair with the states of the
reversed word by the evaluation, and a state can be turned so that another side comes first.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.TuraevViro

universe w v u t

variable {κ : Type t}

/-- The word read along a polygon with the opposite orientation: the ends in reverse order, each
with the opposite direction. -/
def reverseEnds : List (TangleEnd κ) → List (TangleEnd κ)
  | [] => []
  | a :: L => reverseEnds L ++ [a.flip]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] (F : κ → C)

/-- The object of an end is a dual of the object of the opposite end, by the rigid or by the
pivotal structure. -/
@[implicit_reducible]
def endPairing : ∀ a : TangleEnd κ, ExactPairing (endObject F a.flip) (endObject F a)
  | (c, true) => exactPairingDualSelf (F c)
  | (c, false) => (inferInstance : ExactPairing (F c) (F c)ᘁ)

/-- The object of the opposite end is a dual of the object of an end, by the rigid or by the
pivotal structure. -/
@[implicit_reducible]
def endPairingFlip : ∀ a : TangleEnd κ, ExactPairing (endObject F a) (endObject F a.flip)
  | (c, true) => (inferInstance : ExactPairing (F c) (F c)ᘁ)
  | (c, false) => exactPairingDualSelf (F c)

/-- The object of a word is a dual of the object of the reversed word, the pairs nested. -/
@[implicit_reducible]
def endsPairing : ∀ L : List (TangleEnd κ),
    ExactPairing (endsObject F (reverseEnds L)) (endsObject F L)
  | [] => inferInstanceAs (ExactPairing (𝟙_ C) (𝟙_ C))
  | a :: L =>
    letI := endPairing F a
    letI := endsPairing L
    letI this : ExactPairing (endsObject F (reverseEnds L) ⊗ endObject F a.flip)
        (endObject F a ⊗ endsObject F L) := ExactPairing.tensor
    @exactPairingCongrLeft _ _ _ _ _ _ this (tensorListAppendIso (endObject F) (reverseEnds L) [a.flip] ≪≫
      whiskerLeftIso _ (tensorListSingletonIso (endObject F) a.flip))

/-- A state turned by one step, so that its first end becomes its last: a pair is created, the
state put inside and its first end evaluated against the left member of the pair. -/
def rotateOne (a : TangleEnd κ) (L : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (a :: L)) : 𝟙_ C ⟶ endsObject F (L ++ [a]) :=
  letI := endPairing F a
  letI := endPairingFlip F a
  η_ (endObject F a.flip) (endObject F a) ≫
    endObject F a.flip ◁ ((λ_ (endObject F a)).inv ≫ φ ▷ endObject F a) ≫
    (α_ _ (endObject F a ⊗ endsObject F L) _).inv ≫
    (α_ _ (endObject F a) (endsObject F L)).inv ▷ endObject F a ≫
    (ε_ (endObject F a) (endObject F a.flip) ▷ endsObject F L ≫ (λ_ _).hom) ▷ endObject F a ≫
    endsObject F L ◁ (tensorListSingletonIso (endObject F) a).inv ≫
    (tensorListAppendIso (endObject F) L [a]).inv

/-- A state turned by `n` steps: the end in position `n` comes first. One step takes the first
end to the last place. -/
def rotateStates : ∀ (n : ℕ) (L : List (TangleEnd κ)),
    (𝟙_ C ⟶ endsObject F L) → (𝟙_ C ⟶ endsObject F (L.rotate n))
  | 0, L, φ => φ ≫ eqToHom (congrArg (endsObject F) L.rotate_zero.symm)
  | n + 1, [], φ => φ ≫ eqToHom (congrArg (endsObject F) (List.rotate_nil (n + 1)).symm)
  | n + 1, a :: L, φ => rotateStates n (L ++ [a]) (rotateOne F a L φ) ≫
      eqToHom (congrArg (endsObject F) (List.rotate_cons_succ L a n).symm)

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The functional on the states of a word that a state of the reversed word gives, as a morphism
from the word to the unit, linearly and bijectively. -/
def bendState (L : List (TangleEnd κ)) :
    (𝟙_ C ⟶ endsObject F (reverseEnds L)) ≃ₗ[k] (endsObject F L ⟶ 𝟙_ C) :=
  letI := endsPairing F L
  (Linear.homCongr k (Iso.refl (𝟙_ C)) (ρ_ (endsObject F (reverseEnds L))).symm).trans
    ((HomFinrank.tensorLeftLinearEquiv k (𝟙_ C) (endsObject F (reverseEnds L))
      (endsObject F L) (𝟙_ C)).symm.trans
        (Linear.homCongr k (ρ_ (endsObject F L)) (Iso.refl (𝟙_ C))))

/-- The pairing of the states of a word with those of the reversed word: the scalar of the two
states side by side followed by the nested evaluations.

-/
def statePairing (L : List (TangleEnd κ)) :
    (𝟙_ C ⟶ endsObject F L) →ₗ[k] (𝟙_ C ⟶ endsObject F (reverseEnds L)) →ₗ[k] k :=
  (StateSum.homTracePairing k (𝟙_ C) (endsObject F L)).compl₂ (bendState F k L).toLinearMap

/-- Every functional on the states of a word is the pairing with exactly one state of the
reversed word. -/
theorem statePairing_flip_bijective (L : List (TangleEnd κ)) :
    Function.Bijective (statePairing F k L).flip :=
  (StateSum.homTracePairing_flip_bijective k (𝟙_ C) (endsObject F L)).comp
    (bendState F k L).bijective

end Canon.TuraevViro
