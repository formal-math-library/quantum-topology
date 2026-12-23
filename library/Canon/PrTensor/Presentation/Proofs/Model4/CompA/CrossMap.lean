import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMap

/-!
# Crossings through functors compatible with two-sided actions

A crossing of two acting objects at an object becomes, under a functor compatible with the
actions, a crossing of their images at its image: the left comparison, the image, the right
comparison inverted. This follows every operation on compatible functors.

## Main definitions

* `BraidedDualizability.BrTensModel.crossMap`: the image of a crossing.

## Main results

* `BraidedDualizability.BrTensModel.crossMap_natural`: images of crossings are natural in the
  acting objects.
* `BraidedDualizability.BrTensModel.crossMap_unit`: the image of the crossing of units.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.OplaxRightLinear (δᵣ)
open Canon

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction C X] [MonoidalRightAction D X]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P]
  {Q : Type u₅} [Category.{v₅} Q] [MonoidalCategory Q]
  {R : Type u₆} [Category.{v₆} R] [MonoidalLeftAction P R] [MonoidalRightAction Q R]
  {J : C ⥤ P} [J.Monoidal] {K : D ⥤ Q} [K.Monoidal]
  {β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
  {γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)} {G : X ⥤ R}
  (A : ActionMap J K β γ G)

/-- The image of a crossing. -/
def crossMap {c : C} {x : X} {d : D} (s : c ⊙ₗ x ⟶ x ⊙ᵣ d) :
    J.obj c ⊙ₗ G.obj x ⟶ G.obj x ⊙ᵣ K.obj d :=
  (A.left c x).hom ≫ G.map s ≫ (A.right x d).inv

/-- Images of crossings are natural in the acting objects. -/
theorem crossMap_natural {c c' : C} (f : c ⟶ c') {x : X} {d d' : D} (g : d ⟶ d')
    {s : c ⊙ₗ x ⟶ x ⊙ᵣ d} {s' : c' ⊙ₗ x ⟶ x ⊙ᵣ d'} (e : f ⊵ₗ x ≫ s' = s ≫ x ⊴ᵣ g) :
    J.map f ⊵ₗ G.obj x ≫ crossMap A s' = crossMap A s ≫ G.obj x ⊴ᵣ K.map g := by
  simp only [crossMap, Category.assoc]
  rw [A.left_naturality_left_assoc, ← G.map_comp_assoc, e, G.map_comp_assoc]
  congr 2
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, A.right_naturality_right]

/-- A crossing compared with another through the comparisons maps to it. -/
theorem crossMap_eq {c : C} {x : X} {d : D} {s : c ⊙ₗ x ⟶ x ⊙ᵣ d}
    {s₀ : J.obj c ⊙ₗ G.obj x ⟶ G.obj x ⊙ᵣ K.obj d}
    (e : (A.left c x).hom ≫ G.map s = s₀ ≫ (A.right x d).hom) : crossMap A s = s₀ := by
  rw [crossMap, ← Category.assoc, Iso.comp_inv_eq, e]

/-- The crossing of units maps to that of units. -/
theorem crossMap_unit (x : X) :
    crossMap A ((λₗ x).hom ≫ (ρᵣ x).inv) =
      η J ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom ≫ (ρᵣ (G.obj x)).inv ≫ G.obj x ⊴ᵣ ε K := by
  refine crossMap_eq A ?_
  have hr : (ρᵣ (G.obj x)).inv ≫ G.obj x ⊴ᵣ ε K ≫ (A.right x (𝟙_ D)).hom =
      G.map (ρᵣ x).inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (G.map (ρᵣ x).hom)]
    simp only [Category.assoc, A.right_unit, ← G.map_comp, Iso.inv_hom_id, G.map_id,
      Category.comp_id]
  simp only [Category.assoc]
  rw [hr, G.map_comp, ← A.left_unit, Category.assoc, Category.assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.η_ε,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

variable {P' : Type u₇} [Category.{v₇} P'] [MonoidalCategory P']
  {Q' : Type u₈} [Category.{v₈} Q'] [MonoidalCategory Q']
  {R' : Type u₉} [Category.{v₉} R']

/-- A composite maps crossings one functor after the other. -/
theorem crossMap_comp [MonoidalLeftAction P' R'] [MonoidalRightAction Q' R']
    {J' : P ⥤ P'} [J'.Monoidal] {K' : Q ⥤ Q'} [K'.Monoidal]
    {γ' : ∀ (p : P') (r : R') (q : Q'), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)} {G' : R ⥤ R'}
    (A' : ActionMap J' K' γ γ' G') {c : C} {x : X} {d : D} (s : c ⊙ₗ x ⟶ x ⊙ᵣ d) :
    crossMap (A.comp A') s = crossMap A' (crossMap A s) := by
  simp [crossMap, ActionMap.comp]

/-- Changing the functors of acting categories conjugates images of crossings. -/
theorem crossMap_change {J' : C ⥤ P} [J'.Monoidal] {K' : D ⥤ Q} [K'.Monoidal] (θ : J' ≅ J)
    (ψ : K' ≅ K) [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal ψ.hom]
    (hl : ∀ {p p' : P} (f : p ⟶ p') (r : R) (q : Q),
      (f ⊵ₗ r) ⊵ᵣ q ≫ (γ p' r q).hom = (γ p r q).hom ≫ f ⊵ₗ (r ⊙ᵣ q))
    (hr : ∀ (p : P) (r : R) {q q' : Q} (g : q ⟶ q'),
      (p ⊙ₗ r) ⊴ᵣ g ≫ (γ p r q').hom = (γ p r q).hom ≫ p ⊴ₗ (r ⊴ᵣ g))
    {c : C} {x : X} {d : D} (s : c ⊙ₗ x ⟶ x ⊙ᵣ d) :
    crossMap (A.change θ ψ hl hr) s =
      θ.hom.app c ⊵ₗ G.obj x ≫ crossMap A s ≫ G.obj x ⊴ᵣ ψ.inv.app d := by
  simp [crossMap, ActionMap.change]

/-- Following by a linear functor follows images of crossings by it. -/
theorem crossMap_postcomp [MonoidalLeftAction P R'] [MonoidalRightAction Q R']
    {γ' : ∀ (p : P) (r : R') (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
    (E : R ⥤ R') [E.LeftLinear P] [E.RightLinear Q]
    (hE : ∀ p r q, μₗ E p r ⊵ᵣ q ≫ μᵣ E (p ⊙ₗ r) q ≫ E.map (γ p r q).hom =
      (γ' p (E.obj r) q).hom ≫ p ⊴ₗ μᵣ E r q ≫ μₗ E p (r ⊙ᵣ q))
    {c : C} {x : X} {d : D} (s : c ⊙ₗ x ⟶ x ⊙ᵣ d) :
    crossMap (A.postcomp E hE) s =
      μₗ E (J.obj c) (G.obj x) ≫ E.map (crossMap A s) ≫ δᵣ E (G.obj x) (K.obj d) := by
  simp [crossMap, ActionMap.postcomp]

end BraidedDualizability.BrTensModel

end
