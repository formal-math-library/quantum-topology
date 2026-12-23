/-
The Hopf pairing of the coend of a braided rigid category, its non-degeneracy and weak
factorizability.
-/
import Canon.TensorCat.CoendPairing
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The Hopf pairing of the coend

In a braided monoidal category with duals, the coend `F` of `X* ⊗ X` carries a pairing
`ω : F ⊗ F ⟶ 𝟙` that links two evaluations by a double braiding.  The pairing is non-degenerate
when its transpose `F ⟶ F*` is invertible; the category is weakly factorizable when pairing
with elements `𝟙 ⟶ F` gives a bijection onto the morphisms `F ⟶ 𝟙`.

The coend is taken in the category itself.  Two forms are used: `X* ⊗ X` with `ev : X* ⊗ X ⟶ 𝟙`
(Mathlib's right dual `Xᘁ`), and `X ⊗ X*` with `ev : X ⊗ X* ⟶ 𝟙` (Mathlib's left dual `ᘁX`, as
in `TensorCat.IsDualCoend`).

## Main definitions

* `TensorCat.IsRightDualCoend F i`: `F` with `i` is the coend of `Xᘁ ⊗ X`.
* `TensorCat.IsRightCoendPairing F i ω`: `ω` is the pairing of that coend.
* `TensorCat.IsLeftCoendPairing F i ω`: `ω` is the pairing of the coend of `X ⊗ ᘁX`.
* `TensorCat.IsNondegeneratePairing ω`: the transpose of `ω` is an isomorphism.
* `TensorCat.IsWeaklyFactorizablePairing ω`: the map `Hom(𝟙, F) → Hom(F, 𝟙)` of `ω` is bijective.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Right

variable [RightRigidCategory C]

/-- The object `F` with the morphisms `i_X : X* ⊗ X ⟶ F` is the coend of `X* ⊗ X`: the family is
dinatural, `i_X ∘ (f* ⊗ X) = i_Y ∘ (Y* ⊗ f)` for every `f : X ⟶ Y`, and every dinatural family
`g_X : X* ⊗ X ⟶ Z` is `h ∘ i_X` for exactly one morphism `h : F ⟶ Z`.

Convention: `X*` is the chosen dual `Xᘁ` with evaluation `X* ⊗ X ⟶ 𝟙`; `C` may be any monoidal category with these duals, and the coend is not asserted to exist.

See more: shimizu-non-degeneracy-conditions p.6 ; shimizu-non-degeneracy-conditions p.9 -/
structure IsRightDualCoend (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) : Prop where
  /-- The family is dinatural. -/
  dinatural : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ i X = (Yᘁ : C) ◁ f ≫ i Y
  /-- Every dinatural family factors through it by exactly one morphism. -/
  universal : ∀ ⦃Z : C⦄ (g : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ Z),
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ g X = (Yᘁ : C) ◁ f ≫ g Y) →
      ∃! h : F ⟶ Z, ∀ X : C, i X ≫ h = g X

variable [BraidedCategory C]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X* ⊗ (c_{Y*,X} ∘ c_{X,Y*}) ⊗ Y)`. -/
def rightCoendPairingTangle (X Y : C) : ((Xᘁ : C) ⊗ X) ⊗ ((Yᘁ : C) ⊗ Y) ⟶ 𝟙_ C :=
  (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫
    (Xᘁ : C) ◁ ((α_ X (Yᘁ : C) Y).inv ≫
      ((β_ X (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) X).hom) ▷ Y ≫ (α_ X (Yᘁ : C) Y).hom) ≫
    (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).inv ≫ (ε_ X (Xᘁ : C) ⊗ₘ ε_ Y (Yᘁ : C)) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism `ω : F ⊗ F ⟶ 𝟙` is the Hopf pairing of the coend: `F` with the morphisms
`i_X : X* ⊗ X ⟶ F` is the coend and, for all objects `X` and `Y`,
`ω ∘ (i_X ⊗ i_Y) = (ev_X ⊗ ev_Y) ∘ (X* ⊗ (c_{Y*,X} ∘ c_{X,Y*}) ⊗ Y)`.

Convention: `C` may be any braided monoidal category with chosen duals; neither the existence nor the uniqueness of `ω` is part of the condition.

See more: shimizu-non-degeneracy-conditions p.9 -/
def IsRightCoendPairing (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  IsRightDualCoend F i ∧ ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = rightCoendPairingTangle X Y

end Right

section Left

variable [LeftRigidCategory C] [BraidedCategory C]

/-- The morphism `ω : F ⊗ F ⟶ 𝟙` is the Hopf pairing of the coend of `X ⊗ X*`: `F` with the
morphisms `i_X : X ⊗ X* ⟶ F` is that coend, taken in `C` itself, and, for all objects `X` and
`Y`, `ω ∘ (i_X ⊗ i_Y) = (ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X*} ∘ c_{X*,Y}) ⊗ Y*)`.

Convention: `X*` is Mathlib's `ᘁX`, with evaluation `X ⊗ X* ⟶ 𝟙`; `C` may be any braided monoidal category with such duals; neither the existence nor the uniqueness of `ω` is part of the condition.

See more: shimizu-non-degeneracy-conditions p.2 ; lyubashenko-invariants-mcg p.6 -/
def IsLeftCoendPairing (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  IsDualCoend (𝟭 C) F i ∧ ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y

end Left

/-- The transpose `F ⟶ F*` of a pairing `ω : F ⊗ F ⟶ 𝟙`: the coevaluation of `F` on the right,
followed by `ω`. -/
def pairingTranspose {F : C} [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ C) : F ⟶ (Fᘁ : C) :=
  (ρ_ F).inv ≫ F ◁ η_ F (Fᘁ : C) ≫ (α_ F F (Fᘁ : C)).inv ≫ ω ▷ (Fᘁ : C) ≫ (λ_ (Fᘁ : C)).hom

/-- A pairing `ω : F ⊗ F ⟶ 𝟙` is non-degenerate when the morphism `ω' : F ⟶ F*` with
`ev_F ∘ (ω' ⊗ F) = ω` is an isomorphism.

Convention: `F*` is Mathlib's right dual, with evaluation `F* ⊗ F ⟶ 𝟙`; the definition is made for any pairing of an object with such a dual.

See more: shimizu-non-degeneracy-conditions p.10 -/
def IsNondegeneratePairing {F : C} [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  IsIso (pairingTranspose ω)

/-- Weak factorizability, read off a pairing `ω : F ⊗ F ⟶ 𝟙`: the map
`Hom(𝟙, F) → Hom(F, 𝟙)`, `f ↦ ω ∘ (f ⊗ F)`, is bijective.  A braided finite tensor category is
weakly factorizable when the pairing of its coend has this property.

See more: shimizu-non-degeneracy-conditions p.2 -/
def IsWeaklyFactorizablePairing {F : C} (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  Function.Bijective fun f : 𝟙_ C ⟶ F => (λ_ F).inv ≫ f ▷ F ≫ ω

end TensorCat
