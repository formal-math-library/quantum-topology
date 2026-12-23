import Canon.CategoryTheory.Linear.ModuleOverCategory
import Canon.CategoryTheory.Linear.ModuleOverCategory.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

namespace QT.Witnesses.CategoryTheory.Linear.ModuleOverCategory

universe v u u₁

section General

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] {A : Type u₁} [EnrichedCategory V A]

/-- The representable right module `A(−, a)`, acted on by precomposition. -/
def repRight (a : A) : EnrichedRightModule V A where
  obj X := X ⟶[V] a
  act X Y := eComp V X Y a
  act_id X := e_id_comp V X a
  act_comp X Y Z := e_assoc V X Y Z a

/-- Precomposition with `f : a ⟶ b` (an element `𝟙_ V ⟶ A(a, b)`), the morphism of
representable left modules `A(b, −) ⟶ A(a, −)`. -/
def repLeftPrecomp {a b : A} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    EnrichedLeftModule.Hom (_root_.CategoryTheory.ModuleOverCategorySanity.repLeft V b)
      (_root_.CategoryTheory.ModuleOverCategorySanity.repLeft V a) where
  app X := (λ_ _).inv ≫ f ▷ _ ≫ eComp V a b X
  comm X Y := by
    change eComp V b X Y ≫ ((λ_ _).inv ≫ f ▷ _ ≫ eComp V a b Y) =
      ((λ_ _).inv ≫ f ▷ _ ≫ eComp V a b X) ▷ (X ⟶[V] Y) ≫ eComp V a X Y
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← e_assoc']
    monoidal

/-- Postcomposition with `f : a ⟶ b` (an element `𝟙_ V ⟶ A(a, b)`), the morphism of
representable right modules `A(−, a) ⟶ A(−, b)`. -/
def repRightPostcomp {a b : A} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    EnrichedRightModule.Hom (repRight V a) (repRight V b) where
  app X := (ρ_ _).inv ≫ _ ◁ f ≫ eComp V X a b
  comm X Y := by
    change eComp V X Y a ≫ ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V X a b) =
      (X ⟶[V] Y) ◁ ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V Y a b) ≫ eComp V X Y b
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← e_assoc']
    monoidal

end General

/-- The one-dimensional `ℚ`-vector space `ℚ`. -/
abbrev ratQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The endomorphism `2 : ℚ ⟶ ℚ` as an element `𝟙_ ⟶ A(ℚ, ℚ)` of the internal hom. -/
noncomputable def twoElt :
    𝟙_ (ModuleCat.{0} ℚ) ⟶ EnrichedCategory.Hom (V := ModuleCat.{0} ℚ) ratQ ratQ :=
  curry' ((2 : ℚ) • 𝟙 ratQ)

/-- The representable left module `A(ℚ, −) = Hom_ℚ(ℚ, −)` over `A = ModuleCat ℚ`,
enriched in itself, acting by composition.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1. -/
noncomputable def leftRepRat : EnrichedLeftModule (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  _root_.CategoryTheory.ModuleOverCategorySanity.repLeft (ModuleCat.{0} ℚ) ratQ

/-- The representable right module `A(−, ℚ) = Hom_ℚ(−, ℚ)` (linear duals) over
`A = ModuleCat ℚ`, enriched in itself, acted on by precomposition.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1. -/
noncomputable def rightRepRat : EnrichedRightModule (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  repRight (ModuleCat.{0} ℚ) ratQ

/-- The morphism `A(ℚ, −) ⟶ A(ℚ, −)` of left modules given by precomposition with
`2 : ℚ ⟶ ℚ`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1. -/
noncomputable def leftRepRatTwo : EnrichedLeftModule.Hom leftRepRat leftRepRat :=
  repLeftPrecomp (ModuleCat.{0} ℚ) twoElt

/-- The morphism `A(−, ℚ) ⟶ A(−, ℚ)` of right modules given by postcomposition with
`2 : ℚ ⟶ ℚ`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1. -/
noncomputable def rightRepRatTwo : EnrichedRightModule.Hom rightRepRat rightRepRat :=
  repRightPostcomp (ModuleCat.{0} ℚ) twoElt

/-- The diagonal `A − A` bimodule `(a, b) ↦ A(b, a) = Hom_ℚ(b, a)` over `A = ModuleCat ℚ`,
enriched in itself, with both actions composition.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1. -/
noncomputable def diagonalBimoduleRat :
    EnrichedBimodule (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  (EnrichedFunctor.id (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).homBimodule

end QT.Witnesses.CategoryTheory.Linear.ModuleOverCategory
