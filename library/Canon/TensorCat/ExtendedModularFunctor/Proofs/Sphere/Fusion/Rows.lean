/-
Rebracketing of the rows in a fusion.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.WordContraction
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Expressions

/-!
# Rebracketing the rows in a fusion

Rebracketing takes the rows of the left ball and of the fused ball to the rows of words, and the
pairing of `q` and `p` between the two halves is the contraction of the words.

## Main definitions

* `BordismPresentation.ModularFunctor.toLeftRow`, `ofFusedRow`: the rebracketings.

## Main results

* `BordismPresentation.ModularFunctor.contractPair_eq`: the contraction of words by a pairing.
* `BordismPresentation.ModularFunctor.rowMap_toLeftRow`, `rowMap_ofFusedRow`.
-/

open RibbonGraphB CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- From the row of the word to the row of the left ball. -/
def toLeftRow : ∀ (A : List C) (V : C), wordRow (A ++ [V]) ⟶ leftRow A V
  | [], V => ((ρ_ (FreeMonoidalCategory.of (V, true))).hom ≫
      (λ_ (FreeMonoidalCategory.of (V, true))).inv : _)
  | U :: A, V => ((𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ toLeftRow A V) ≫
      (α_ (FreeMonoidalCategory.of (U, true)) (wordRow A) (FreeMonoidalCategory.of (V, true))).inv :
        _)

/-- From the row of the fused ball to the row of the word. -/
def ofFusedRow : ∀ A B : List C, fusedRow A B ⟶ wordRow (A ++ B)
  | [], B => ((λ_ (wordRow B)).hom : _)
  | U :: A, B => ((α_ (FreeMonoidalCategory.of (U, true)) (wordRow A) (wordRow B)).hom ≫
      (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ ofFusedRow A B) : _)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of the left row. -/
theorem obj_leftRow (A : List C) (V : C) :
    RibbonDiagramB.obj (leftRow A V) = tensorWord A ⊗ V :=
  congrArg (· ⊗ V) (obj_wordRow A)

/-- The object of the fused row. -/
theorem obj_fusedRow (A B : List C) :
    RibbonDiagramB.obj (fusedRow A B) = tensorWord A ⊗ tensorWord B :=
  congrArg₂ (· ⊗ ·) (obj_wordRow A) (obj_wordRow B)

/-- The rebracketing to the left row splits off the last letter. -/
theorem rowMap_toLeftRow : ∀ (A : List C) (V : C),
    eqToHom (obj_wordRow (A ++ [V])).symm ≫ RibbonDiagramB.rowMap (toLeftRow A V) ≫
      eqToHom (obj_leftRow A V) = (lastIso A V).hom
  | [], V => by
    show 𝟙 (V ⊗ 𝟙_ C) ≫ ((ρ_ V).hom ≫ (λ_ V).inv) ≫ 𝟙 (𝟙_ C ⊗ V) =
      (λ_ (V ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ V).hom
    monoidal
  | U :: A, V => by
    have ih := rowMap_toLeftRow A V
    have e : RibbonDiagramB.rowMap (toLeftRow (U :: A) V) =
        (𝟙 U ⊗ₘ RibbonDiagramB.rowMap (toLeftRow A V)) ≫
          (α_ U (RibbonDiagramB.obj (wordRow A)) V).inv := by
      refine (RibbonDiagramB.rowMap_comp (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ toLeftRow A V)
        (α_ (FreeMonoidalCategory.of (U, true)) (wordRow A)
          (FreeMonoidalCategory.of (V, true))).inv).trans ?_
      rw [RibbonDiagramB.rowMap_tensor, RibbonDiagramB.rowMap_id]
      rfl
    rw [e]
    have key : ∀ {W W' X X' : C} (e : W = W') (e' : X = X') (g : W ⟶ X ⊗ V) (g' : W' ⟶ X' ⊗ V)
        (E : U ⊗ W' = U ⊗ W) (E' : (U ⊗ X) ⊗ V = (U ⊗ X') ⊗ V),
        eqToHom e.symm ≫ g ≫ eqToHom (congrArg (· ⊗ V) e') = g' →
        eqToHom E ≫ ((𝟙 U ⊗ₘ g) ≫ (α_ U X V).inv) ≫ eqToHom E' =
          U ◁ g' ≫ (α_ U X' V).inv := by
      rintro W _ X _ rfl rfl g g' E E' rfl
      simp
    refine (key (obj_wordRow (A ++ [V])) (obj_wordRow A) _ _ _ _ ih).trans ?_
    simp only [List.cons_append, lastIso, appendIso_cons]
    generalize appendIso A [V] = e'
    dsimp [tensorWord, Skein.tensorWord] at e' ⊢
    simp only [Iso.trans_hom, whiskerLeftIso_hom]
    monoidal

/-- The rebracketing from the fused row joins the two words. -/
theorem rowMap_ofFusedRow : ∀ A B : List C,
    eqToHom (obj_fusedRow A B).symm ≫ RibbonDiagramB.rowMap (ofFusedRow A B) ≫
      eqToHom (obj_wordRow (A ++ B)) = (appendIso A B).inv
  | [], B => by
    have key : ∀ {X X' : C} (e : X = X') (E : 𝟙_ C ⊗ X' = 𝟙_ C ⊗ X),
        eqToHom E ≫ (λ_ X).hom ≫ eqToHom e = (λ_ X').hom := by
      rintro X _ rfl E
      simp
    exact key (obj_wordRow B) _
  | U :: A, B => by
    have ih := rowMap_ofFusedRow A B
    have e : RibbonDiagramB.rowMap (ofFusedRow (U :: A) B) =
        (α_ U (RibbonDiagramB.obj (wordRow A)) (RibbonDiagramB.obj (wordRow B))).hom ≫
          (𝟙 U ⊗ₘ RibbonDiagramB.rowMap (ofFusedRow A B)) := by
      refine (RibbonDiagramB.rowMap_comp
        (α_ (FreeMonoidalCategory.of (U, true)) (wordRow A) (wordRow B)).hom
        (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ ofFusedRow A B)).trans ?_
      refine congrArg (_ ≫ ·) ((RibbonDiagramB.rowMap_tensor _ _).trans ?_)
      rw [RibbonDiagramB.rowMap_id]
      rfl
    rw [e]
    have key : ∀ {W W' X X' Y Y' : C} (e : W = W') (e' : X = X') (e'' : Y = Y')
        (g : X ⊗ Y ⟶ W) (g' : X' ⊗ Y' ⟶ W') (E : (U ⊗ X') ⊗ Y' = (U ⊗ X) ⊗ Y)
        (E' : U ⊗ W = U ⊗ W'),
        eqToHom (congrArg₂ (· ⊗ ·) e' e'').symm ≫ g ≫ eqToHom e = g' →
        eqToHom E ≫ ((α_ U X Y).hom ≫ (𝟙 U ⊗ₘ g)) ≫ eqToHom E' =
          (α_ U X' Y').hom ≫ U ◁ g' := by
      rintro W _ X _ Y _ rfl rfl rfl g g' E E' rfl
      simp
    refine (key (obj_wordRow (A ++ B)) (obj_wordRow A) (obj_wordRow B) _ _ _ _ ih).trans ?_
    simp only [appendIso_cons, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]

omit [RightRigidCategory C] in
/-- **The contraction of words by a pairing** is the pairing between their products. -/
theorem contractPair_eq (A : List C) {X Y : C} (c : Y ⊗ X ⟶ 𝟙_ C) (B : List C) :
    contractPair A c B =
      (lastIso A Y).hom ▷ (X ⊗ tensorWord B) ≫
        (α_ (tensorWord A) Y (X ⊗ tensorWord B)).hom ≫
          tensorWord A ◁ ((α_ Y X (tensorWord B)).inv ≫ c ▷ tensorWord B ≫
            (λ_ (tensorWord B)).hom) ≫ (appendIso A B).inv := by
  induction A with
  | nil =>
    dsimp [contractPair, lastIso, appendIso, tensorWord, Skein.tensorWord]
    simp only [whiskerLeftIso_hom]
    monoidal
  | cons U A ih =>
    simp only [contractPair, ih]
    dsimp only [List.cons_append]
    simp only [lastIso, appendIso_cons, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv]
    generalize appendIso A B = e, appendIso A [Y] = e'
    dsimp [tensorWord, Skein.tensorWord] at e e' ⊢
    simp only [whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal

end BordismPresentation.ModularFunctor

end
