/-
The maps which draw the half twists of two neighbours in a product of circles.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.ReflectedRegroup
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotBraid
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotProduct

/-!
# Half twists of neighbours

The half twist of two neighbours in the product of circles is drawn by the map of the letter of a
braid word.

## Main results

* `PlanarBook.CircleModel.draws_halfTwist`: the map which draws the half twist.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model DefectTQFT.SurgeryHQFT.OpenBook
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

/-- The half twist of the first two factors as a composite of the braiding with cells of the
coherence. -/
theorem halfTwistFirst_hom {N : SymMonBicat} (D : ModularObjectData N) {P : N.carrier}
    (F : P ⟶ D.obj) : (halfTwistFirst D F).hom =
      ((ungroup D F).hom ≫ N.monoidal.assocInvApp D.obj D.obj P ◁
        ((whiskerRightIso (N.monoidal.tensorHomIso D.braid (λ_ F).symm) D.mul).hom ≫
          (whiskerRightIso (tensorator N.monoidal.tensor (N.symmetric.braiding.bApp D.obj D.obj)
              D.mul (𝟙 P) F).symm D.mul ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso _ (regroup D F).symm ≪≫ (α_ _ _ _).symm).hom)) ≫
        (α_ _ _ _).inv := by
  have key : ∀ {B : Type _} [Bicategory B] {a b c d : B} {x : a ⟶ d} {g : a ⟶ b} {y y' y'' : b ⟶ c}
      {m : c ⟶ d} {w : b ⟶ d} {z : a ⟶ d} (u : x ⟶ g ≫ y ≫ m) (t : y ⟶ y') (t' : y' ⟶ y'')
      (r : y'' ≫ m ⟶ w) (i : g ≫ w ⟶ z), u ≫ g ◁ ((t ≫ t') ▷ m ≫ r) ≫ i =
        (u ≫ g ◁ (t ▷ m ≫ t' ▷ m ≫ r)) ≫ i := by
    intros
    simp
  exact key _ _ _ _ _

/-- The identity exchanges no circles. -/
def idMark (X : CobBicat 1) {ρ : X.as.carrier → X.as.carrier} (h : Involutive ρ) :
    Marked (𝟙 X) ρ ρ :=
  Marked.ofTight (Tight.refl X) h fun _ => rfl

namespace CircleModel

variable {I : BuildInput} (c : CircleModel I) {P : CobBicat 1} {F : P ⟶ CobBicat.of circle}
  {ρ : P.as.carrier → P.as.carrier} (s : Slotted F ρ)

/-- The slots of two more factors in front, bracketed to the right. -/
def rightSlots : Slotted (rightComb I.data F) (Sum.map circleConj (Sum.map circleConj ρ)) :=
  ringSlots.legs c.isStandardPants c.pants_conj
    (ringSlots.legs c.isStandardPants c.pants_conj s)

/-- The slots of two more factors in front, bracketed to the left. -/
def leftSlots : Slotted (leftComb I.data F) (Sum.map (Sum.map circleConj circleConj) ρ) :=
  (pantsSlots c.isStandardPants c.pants_conj).legs c.isStandardPants c.pants_conj s

/-- The inverse associativity equivalence exchanges no circles. -/
def assocInvMark (hρ : Involutive ρ) :
    Marked ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj P)
      (Sum.map circleConj (Sum.map circleConj ρ)) (Sum.map (Sum.map circleConj circleConj) ρ) :=
  Marked.ofTight (Tight.sumAssoc circleObj circleObj P).symm
    (involutive_sumMap involutive_circleConj (involutive_sumMap involutive_circleConj hρ))
    fun x => by rcases x with x | x | x <;> rfl

/-- The associativity equivalence exchanges no circles. -/
def assocMark (hρ : Involutive ρ) :
    Marked ((BordismBicat 1).monoidal.assocApp circleObj circleObj P)
      (Sum.map (Sum.map circleConj circleConj) ρ) (Sum.map circleConj (Sum.map circleConj ρ)) :=
  Marked.ofTight (Tight.sumAssoc circleObj circleObj P)
    (involutive_sumMap (involutive_sumMap involutive_circleConj involutive_circleConj) hρ)
    fun x => by rcases x with (x | x) | x <;> rfl

/-- The exchange of the first two factors. -/
def swapFirstMark (hρ : Involutive ρ) : Marked (swapFirst I.data P)
    (Sum.map circleConj (Sum.map circleConj ρ)) (Sum.map circleConj (Sum.map circleConj ρ)) :=
  (assocInvMark hρ).comp ((legMark.sum (idMark P hρ)).comp (assocMark hρ))

/-- The inverse associativity equivalence is drawn by the identity. -/
theorem draws_ungroup (hρ : Involutive ρ) :
    Draws (c.rightSlots s) ((c.leftSlots s).behind (assocInvMark hρ)) (ungroup I.data F).hom id :=
  draws_of_isReflectedCell (isReflectedCell_ungroup
    (isReflection_pants c.isStandardPants c.pants_conj) c.isReflectedCell_assoc s.isReflection)
    (funext fun x => by
      rcases x with x | x | x
      · rfl
      · rfl
      · exact (Nat.add_assoc 1 1 (s.slot x)))
    (funext fun x => by rcases x with x | x | x <;> rfl)

/-- **The half twist of the first two factors is drawn by a letter.** -/
theorem draws_halfTwistFirst (hρ : Involutive ρ) :
    Draws (c.rightSlots s) ((c.rightSlots s).behind (swapFirstMark hρ))
      (halfTwistFirst I.data F).hom (letterTurn (n := 2) (0, true) 1) := by
  have h₁ := c.draws_ungroup s hρ
  have h₂ := Draws.legs c.isStandardPants c.pants_conj (e₁ := I.braid) (e₂ := (λ_ F).symm)
    (s₂ := s) (t₂ := s.behind (idMark P hρ))
    (draws_braid c.isStandardPants c.pants_conj c.isCircleBraiding)
    (draws_of_isReflectedCell (isReflectedCell_leftUnitor_inv s.isReflection) rfl rfl) rfl rfl
    (isSlotMap_letterTurn (n := 2) (0, true)) (isSlotMap_id _)
  have hm := isReflection_pants c.isStandardPants c.pants_conj
  have hb := legMark.isReflectedCell.1
  have hi := (idMark P hρ).isReflectedCell.1
  have h₃ : Draws (((pantsSlots c.isStandardPants c.pants_conj).behind legMark).legs
      c.isStandardPants c.pants_conj (s.behind (idMark P hρ)))
      ((c.rightSlots s).behind ((legMark.sum (idMark P hρ)).comp (assocMark hρ)))
      (whiskerRightIso (tensorator (BordismBicat 1).monoidal.tensor
            ((BordismBicat 1).symmetric.braiding.bApp circleObj circleObj) I.mul (𝟙 P) F).symm
          I.mul ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (regroup I.data F).symm ≪≫ (α_ _ _ _).symm).hom id := by
    refine draws_of_isReflectedCell ?_ ?_ ?_
    · exact (isReflectedCell_whiskerRight hm
        (isReflectedCell_tensorator hb hm hi s.isReflection).inv).trans
          ((isReflectedCell_associator (hb.sum hi) (hm.sum s.isReflection) hm).trans
            ((isReflectedCell_whiskerLeft (hb.sum hi) (isReflectedCell_regroup hm
              c.isReflectedCell_assoc s.isReflection).inv).trans
                (isReflectedCell_associator_inv (hb.sum hi) (assocMark hρ).isReflectedCell.1
                  (c.rightSlots s).isReflection)))
    · funext x
      rcases x with (x | x) | x
      · rfl
      · rfl
      · exact (Nat.add_assoc 1 1 (s.slot x)).symm
    · funext x
      rcases x with (x | x) | x <;> rfl
  have h₄ := h₁.comp ((h₂.comp h₃).whiskerLeft (assocInvMark hρ))
  have h₅ := draws_of_isReflectedCell
    (s := ((c.rightSlots s).behind ((legMark.sum (idMark P hρ)).comp (assocMark hρ))).behind
      (assocInvMark hρ)) (t := (c.rightSlots s).behind (swapFirstMark hρ))
    (isReflectedCell_associator_inv (assocInvMark hρ).isReflectedCell.1
      ((legMark.sum (idMark P hρ)).comp (assocMark hρ)).isReflectedCell.1
      (c.rightSlots s).isReflection) rfl rfl
  have h₆ := h₄.comp h₅
  exact Eq.mpr (congrArg (fun η => Draws _ _ η _) (halfTwistFirst_hom I.data F))
    (h₆.congr fun p => congrArg (letterTurn (n := 2) (0, true) 1) (add_sub_cancel _ p))

/-- The reflection of the power of the circle is an involution. -/
theorem involutive_powerConj : ∀ n, Involutive (powerConj (I := I) n)
  | 0 => fun _ => rfl
  | n + 1 => involutive_sumMap involutive_circleConj (involutive_powerConj n)

/-- The exchange of two neighbours. -/
def swapMark : ∀ n (i : Fin n),
    Marked (swap I.data n i) (powerConj (I := I) (n + 1)) (powerConj (I := I) (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (swapFirstMark (involutive_powerConj n))
      (fun j => (idMark circleObj involutive_circleConj).sum (swapMark n j)) i

/-- **The half twist of two neighbours is drawn by a letter.** -/
theorem draws_halfTwist : ∀ n (i : Fin n),
    Draws (c.slots (n + 1)) ((c.slots (n + 1)).behind (swapMark n i)) (halfTwist I.data n i).hom
      (letterTurn (Monodromy.letter i true) 1)
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact c.draws_halfTwistFirst (c.slots n) (involutive_powerConj n)
    · have h₁ := Draws.legs c.isStandardPants c.pants_conj (e₁ := Iso.refl (𝟙 (CobBicat.of circle)))
        (draws_id ringSlots) (draws_halfTwist n j) rfl rfl (isSlotMap_id _)
        ((c.num_slots (n + 1)).symm ▸ isSlotMap_letterTurn (Monodromy.letter j true))
      have hm := isReflection_pants c.isStandardPants c.pants_conj
      have hi := isReflection_id (X := CobBicat.of circle) involutive_circleConj
      have hw := (swapMark (I := I) n j).isReflectedCell.1
      have hs := (c.slots (n + 1)).isReflection
      have h₂ := draws_of_isReflectedCell
        (s := ringSlots.legs c.isStandardPants c.pants_conj
          ((c.slots (n + 1)).behind (swapMark n j)))
        (t := (c.slots (n + 2)).behind (swapMark (n + 1) j.succ))
        ((isReflectedCell_whiskerRight hm
          (isReflectedCell_tensorCompLeft hw hs involutive_circleConj)).comp
            (isReflectedCell_associator (hi.sum hw) (hi.sum hs) hm))
        (funext fun y => by rcases y with y | y <;> rfl)
        (funext fun y => by rcases y with y | y <;> rfl)
      refine Eq.mpr (congrArg (fun η => Draws _ _ η _) ((congrArg (· ≫ _)
        (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _))) ((h₁.comp h₂).congr fun p => ?_)
      rw [letterTurn_succ]
      simp only [Function.comp_apply, id, show ringSlots.num = 1 from rfl, Nat.cast_one]

end CircleModel

end FurtherProofs.PlanarBook
