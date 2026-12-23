/-
The weights of the parts of the closed 2-cell of an open book.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.SourceClosed
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PageFold

/-!
# The weights of the parts of an open book

A property of 2-cells which holds for the structure cells, is closed under the operations and holds
for the cells of the data holds for the action of every framed pure braid on the page.  So, in good
data of the circle, the closed 2-cell of an open book is made of two cells of weight zero: the one
which opens the two pages, and the rest.

## Main definitions

* `FurtherProofs.BookValue.pageTail D b`: the monodromy on the page and the end of the closed
  2-cell.

## Main results

* `FurtherProofs.BookValue.both_cell`: the property holds for the action of a braid.
* `FurtherProofs.BookValue.hasZeroSignature_pageUnit`, `hasZeroSignature_pageTail`.
-/

universe w v u

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Signature FurtherProofs.PlanarBook
open scoped CategoryTheory.Prod

namespace FurtherProofs.BookValue

section Closed

variable {M : SymMonBicat.{w, v, u}} {S : M.carrier → Prop}
  {Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop}

section Both

variable {a b c : M.carrier}

/-- The inverse of a cell with the property both ways. -/
theorem both_symm {f g : a ⟶ b} {i : f ≅ g} (hi : HoldsBothWays Z i) : HoldsBothWays Z i.symm :=
  ⟨hi.2, hi.1⟩

variable (h : IsCellClosed M S Z)

include h

/-- The identity has the property both ways. -/
theorem both_refl (f : a ⟶ b) : HoldsBothWays Z (Iso.refl f) :=
  ⟨h.id f, h.id f⟩

/-- Composites of cells with the property both ways. -/
theorem both_trans {f g k : a ⟶ b} {i : f ≅ g} {j : g ≅ k} (hi : HoldsBothWays Z i)
    (hj : HoldsBothWays Z j) : HoldsBothWays Z (i ≪≫ j) :=
  ⟨h.comp hi.1 hj.1, h.comp hj.2 hi.2⟩

/-- Whiskering on the left. -/
theorem both_left (f : a ⟶ b) (hb : S b) {g k : b ⟶ c} {i : g ≅ k} (hi : HoldsBothWays Z i) :
    HoldsBothWays Z (whiskerLeftIso f i) :=
  ⟨h.whiskerLeft f hb hi.1, h.whiskerLeft f hb hi.2⟩

/-- Whiskering on the right. -/
theorem both_right {f g : a ⟶ b} (hb : S b) {i : f ≅ g} (k : b ⟶ c) (hi : HoldsBothWays Z i) :
    HoldsBothWays Z (whiskerRightIso i k) :=
  ⟨h.whiskerRight k hb hi.1, h.whiskerRight k hb hi.2⟩

/-- The tensor product of an identity with a composite. -/
theorem both_tensorCompLeft (x : M.carrier) (f : a ⟶ b) (g : b ⟶ c) :
    HoldsBothWays Z (M.monoidal.tensorCompLeft x f g) :=
  both_trans h (h.tensorHomIso (both_symm (h.leftUnitor _)) (both_refl h _))
    (both_symm (h.tensorator _ _ _ _))

end Both

variable (h : IsCellClosed M S Z) {D : ModularObjectData M} (hA : S D.obj)

include h hA

section First

variable (hα : HoldsBothWays Z D.assoc) {P : M.carrier} (hP : S P) (F : P ⟶ D.obj)

include hα hP

/-- The change of the brackets of the first two factors. -/
theorem both_regroup : HoldsBothWays Z (regroup D F) :=
  have h₁ := h.small_tensor hA hA
  have h₂ := h.small_tensor hA (h.small_tensor hA hP)
  both_trans h (both_left h _ h₂ (both_right h h₁ _ (both_tensorCompLeft h _ _ _))) <|
  both_trans h (both_left h _ h₂ (h.associator _ _ _)) <|
  both_trans h (both_symm (h.associator _ _ _)) <|
  both_trans h (both_right h (h.small_tensor hA h₁) _ (both_symm (h.assocNat _ _ _))) <|
  both_trans h (h.associator _ _ _) <|
  both_trans h (both_left h _ (h.small_tensor h₁ hA) (both_symm hα)) <|
  both_trans h (both_symm (h.associator _ _ _)) <|
  both_right h h₁ _ <| both_trans h (h.tensorator _ _ _ _) <|
  h.tensorHomIso (both_trans h (both_right h h₁ _ (h.tensorId _ _)) (h.leftUnitor _))
    (h.rightUnitor _)

/-- The inverse change of the brackets. -/
theorem both_ungroup : HoldsBothWays Z (ungroup D F) :=
  have h₂ := h.small_tensor hA (h.small_tensor hA hP)
  have h₃ := h.small_tensor (h.small_tensor hA hA) hP
  both_trans h (both_symm (h.leftUnitor _)) <|
  both_trans h (both_right h h₂ _ (both_symm (h.assocCounit _ _ _))) <|
  both_trans h (h.associator _ _ _) <|
  both_left h _ h₃ (both_regroup h hA hα hP F)

/-- The half twist of the first two factors. -/
theorem both_halfTwistFirst (hβ : HoldsBothWays Z D.braid) :
    HoldsBothWays Z (halfTwistFirst D F) :=
  have h₁ := h.small_tensor hA hA
  have h₃ := h.small_tensor h₁ hP
  both_trans h (both_ungroup h hA hα hP F) <|
  both_trans h (both_left h _ h₃ <|
    both_trans h (both_right h h₁ _ (both_trans h
      (h.tensorHomIso hβ (both_symm (h.leftUnitor _))) (both_symm (h.tensorator _ _ _ _)))) <|
    both_trans h (h.associator _ _ _) <|
    both_trans h (both_left h _ h₃ (both_symm (both_regroup h hA hα hP F)))
      (both_symm (h.associator _ _ _))) <|
  both_symm (h.associator _ _ _)

/-- The twist of the product of the first two factors. -/
theorem both_pairTwistFirst (hθ : HoldsBothWays Z D.twist) :
    HoldsBothWays Z (pairTwistFirst D F) :=
  have h₁ := h.small_tensor hA hA
  have h₃ := h.small_tensor h₁ hP
  both_trans h (both_ungroup h hA hα hP F) <|
  both_trans h (both_left h _ h₃ (both_right h h₁ _ (h.tensorHomIso
    (both_trans h (both_symm (h.rightUnitor _)) (both_trans h (both_left h _ hA hθ)
      (h.rightUnitor _))) (both_refl h _)))) <|
  both_symm (both_ungroup h hA hα hP F)

end First

/-- The powers of the object have the property of the objects. -/
theorem small_power : ∀ n, S (power D n)
  | 0 => h.small_unit
  | n + 1 => h.small_tensor hA (small_power n)

/-- The action on all factors but the first. -/
theorem both_lift {n : ℕ} {b : product D n ≅ product D n} (hb : HoldsBothWays Z b) :
    HoldsBothWays Z (lift D b) :=
  both_right h (h.small_tensor hA hA) _ (h.tensorHomIso (both_refl h _) hb)

/-- The twist of one factor. -/
theorem both_factorTwist (hθ : HoldsBothWays Z D.twist) :
    ∀ n (i : Fin n), HoldsBothWays Z (factorTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (both_right h (h.small_tensor hA hA) _
      (h.tensorHomIso hθ (both_refl h _))) (fun j => both_lift h hA (both_factorTwist hθ n j)) i

/-- The twist of the product of two neighbours. -/
theorem both_pairTwist (hα : HoldsBothWays Z D.assoc) (hθ : HoldsBothWays Z D.twist) :
    ∀ n (i : Fin n), HoldsBothWays Z (pairTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (both_pairTwistFirst h hA hα (small_power h hA n) _ hθ)
      (fun j => both_lift h hA (both_pairTwist hα hθ n j)) i

/-- The half twist of two neighbours. -/
theorem both_halfTwist (hα : HoldsBothWays Z D.assoc) (hβ : HoldsBothWays Z D.braid) :
    ∀ n (i : Fin n), HoldsBothWays Z (halfTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (both_halfTwistFirst h hA hα (small_power h hA n) _ hβ)
      (fun j => both_trans h (both_right h (h.small_tensor hA hA) _
        (both_trans h (h.tensorHomIso (both_refl h _) (both_halfTwist hα hβ n j))
          (both_tensorCompLeft h _ _ _))) (h.associator _ _ _)) i

/-- **The action of a framed pure braid on the page** has the property both ways. -/
theorem both_cell (hα : HoldsBothWays Z D.assoc) (hβ : HoldsBothWays Z D.braid)
    (hθ : HoldsBothWays Z D.twist) {n : ℕ} : ∀ b : Monodromy n, HoldsBothWays Z (b.cell D)
  | .twist i => both_factorTwist h hA hθ _ i
  | .pair i => both_pairTwist h hA hα hθ _ i
  | .comp b c => both_trans h (both_cell hα hβ hθ b) (both_cell hα hβ hθ c)
  | .inv b => both_symm (both_cell hα hβ hθ b)
  | .conj i b => both_trans h (both_halfTwist h hA hα hβ n i) <|
      both_trans h (both_left h _ (small_power h hA _) (both_cell hα hβ hθ b))
        (both_symm (both_halfTwist h hA hα hβ n i))

/-- The cell from the identity to the coproduct followed by the product. -/
theorem closed_split (hμ : Z D.muDagger) (hε : Z D.epsilonDagger) : ∀ n, Z (split D n)
  | 0 => hμ
  | n + 1 => by
    have h₁ := h.small_tensor hA hA
    have h₂ := h.small_tensor hA (small_power h hA n)
    rw [show split D (n + 1) = _ from split_step _ _ (split D n)]
    exact h.comp hε (h.comp (h.whiskerLeft _ h₁ (h.leftUnitor _).2) (h.comp
      (h.whiskerLeft _ h₁ (h.whiskerRight _ h₁ (h.comp (h.tensorId _ _).2 (h.comp
        (h.tensor (h.id _) (closed_split hμ hε n)) (both_tensorCompLeft h _ _ _).1))))
      (h.comp (h.whiskerLeft _ h₁ (h.associator _ _ _).1) (h.associator _ _ _).2)))

/-- The cell from the coproduct followed by the product to the identity. -/
theorem closed_join (hμ : Z D.mu) (hε : Z D.epsilon) : ∀ n, Z (join D n)
  | 0 => hμ
  | n + 1 => by
    have h₁ := h.small_tensor hA hA
    rw [show join D (n + 1) = _ from join_step _ _ (join D n)]
    exact h.comp (h.associator _ _ _).1 (h.comp (h.whiskerLeft _ h₁ (h.associator _ _ _).2) (h.comp
      (h.whiskerLeft _ h₁ (h.whiskerRight _ h₁ (h.comp (both_tensorCompLeft h _ _ _).2 (h.comp
        (h.tensor (h.id _) (closed_join hμ hε n)) (h.tensorId _ _).1))))
      (h.comp (h.whiskerLeft _ h₁ (h.leftUnitor _).1) hε)))

end Closed

/-- The closed 2-cell of an open book after its first step: the monodromy on the page and the cell
from the two pages to the identity. -/
abbrev pageTail {M : SymMonBicat.{w, v, u}} (D : ModularObjectData M) {n : ℕ} (b : Monodromy n) :
    (D.unit ≫ coproduct D (n + 2)) ≫ product D (n + 2) ≫ D.counit ⟶
      𝟙 M.monoidal.tensorUnit.unit :=
  (D.unit ≫ coproduct D (n + 2)) ◁ ((lift D (b.cell D)).hom ▷ D.counit) ≫ pageCounit D (n + 2)

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}

/-- The first step of the closed 2-cell of an open book has weight zero. -/
theorem hasZeroSignature_pageUnit (hD : IsGoodData D) (n : ℕ) :
    (B.hom₂ (pageUnit D n)).HasZeroSignature := by
  have h := isCellClosed_isSourceGoodZero (B := B) (fun _ _ => weightsDetermine _ _)
    (hasGoodStructureCells B)
  have hA := HasContractibleParts.of_isDiscBounded hD.disc
  have hr : IsSourceGoodZero (B := B) (D.unit ◁ (λ_ D.counit).inv ≫
      D.unit ◁ split D n ▷ D.counit ≫ D.unit ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) :=
    h.comp (h.whiskerLeft _ hA (h.leftUnitor _).2) (h.comp (h.whiskerLeft _ hA
      (h.whiskerRight _ hA (closed_split h hA hD.muDagger hD.epsilonDagger n)))
      (h.comp (h.whiskerLeft _ hA (h.associator _ _ _).1) (h.associator _ _ _).2))
  exact hasZeroSignature_comp_of_isSourceGood hD.nu.1 hr.1 hr.2

/-- The rest of the closed 2-cell has weight zero. -/
theorem hasZeroSignature_pageTail (hD : IsGoodData D) {n : ℕ} (b : Monodromy n) :
    (B.hom₂ (pageTail D b)).HasZeroSignature := by
  have h := isCellClosed_isGoodZero (B := B) (fun _ _ => weightsDetermine _ _)
    (hasGoodStructureCells B)
  have hA := HasContractibleParts.of_isDiscBounded hD.disc
  have hr : IsGoodZero (B := B)
      ((D.unit ≫ coproduct D (n + 2)) ◁ ((lift D (b.cell D)).hom ▷ D.counit) ≫
        (α_ _ _ _).hom ≫ D.unit ◁ (α_ _ _ _).inv ≫ D.unit ◁ join D (n + 2) ▷ D.counit ≫
          D.unit ◁ (λ_ D.counit).hom) :=
    h.comp (h.whiskerLeft _ (small_power h hA _) (h.whiskerRight _ hA
      (both_lift h hA (both_cell h hA hD.assoc hD.braid hD.twist b)).1))
      (h.comp (h.associator _ _ _).1 (h.comp (h.whiskerLeft _ hA (h.associator _ _ _).2)
        (h.comp (h.whiskerLeft _ hA (h.whiskerRight _ hA (closed_join h hA hD.mu hD.epsilon _)))
          (h.whiskerLeft _ hA (h.leftUnitor _).1))))
  have := hasZeroSignature_comp_of_isTargetGood hr.1 hD.nuDagger.1 hr.2
  simpa only [pageTail, pageCounit, Category.assoc] using this

end FurtherProofs.BookValue
