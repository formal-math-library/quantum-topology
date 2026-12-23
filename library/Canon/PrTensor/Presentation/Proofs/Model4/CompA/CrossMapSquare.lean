import Canon.PrTensor.Presentation.Proofs.Model.ExternalCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CodedCrossing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CrossMap

/-!
# Squares of images of crossings

A square of crossings stays one after conjugation by comparisons of the acting objects and after
a linear functor. Decoding maps a coded crossing to the crossing read at the codes of the acting
objects, and the crossing of units to itself.

## Main results

* `BraidedDualizability.BrTensModel.conjugate_square`,
  `BraidedDualizability.BrTensModel.linear_square`: squares of crossings.
* `BraidedDualizability.BrTensModel.crossMap_decode`: decoded coded crossings.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.OplaxRightLinear (δᵣ)
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel
open TensModel.TensorCatBimodule (decodeActionMap)

universe u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {Q : Type u₂} [Category.{v₂} Q]
  [MonoidalCategory Q] {R : Type u₃} [Category.{v₃} R] [MonoidalLeftAction P R]
  [MonoidalRightAction Q R] {p p' p₀ p₀' : P} {q q' q₀ q₀' : Q} {r : R}

/-- A square of crossings, conjugated by comparisons of the acting objects. -/
theorem conjugate_square {m : p ⟶ p'} {n : q ⟶ q'} {f : p ⟶ p₀} {f' : p' ⟶ p₀'} {g : q ≅ q₀}
    {g' : q' ≅ q₀'} {M : p₀ ⟶ p₀'} {N : q₀ ⟶ q₀'} (hm : m ≫ f' = f ≫ M)
    (hn : n ≫ g'.hom = g.hom ≫ N) {X : p₀ ⊙ₗ r ⟶ r ⊙ᵣ q₀} {X' : p₀' ⊙ₗ r ⟶ r ⊙ᵣ q₀'}
    (h : M ⊵ₗ r ≫ X' = X ≫ r ⊴ᵣ N) :
    m ⊵ₗ r ≫ f' ⊵ₗ r ≫ X' ≫ r ⊴ᵣ g'.inv = (f ⊵ₗ r ≫ X ≫ r ⊴ᵣ g.inv) ≫ r ⊴ᵣ n := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hm,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h]
  simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp]
  rw [show N ≫ g'.inv = g.inv ≫ n by rw [Iso.comp_inv_eq, Category.assoc, hn,
    Iso.inv_hom_id_assoc]]

variable {R' : Type u₄} [Category.{v₄} R'] [MonoidalLeftAction P R'] [MonoidalRightAction Q R']
  (E : R ⥤ R') [E.LeftLinear P] [E.RightLinear Q]

/-- A linear functor carries squares of crossings to squares. -/
theorem linear_square {m : p ⟶ p'} {n : q ⟶ q'} {X : p ⊙ₗ r ⟶ r ⊙ᵣ q}
    {X' : p' ⊙ₗ r ⟶ r ⊙ᵣ q'} (h : m ⊵ₗ r ≫ X' = X ≫ r ⊴ᵣ n) :
    m ⊵ₗ E.obj r ≫ μₗ E p' r ≫ E.map X' ≫ δᵣ E r q' =
      (μₗ E p r ≫ E.map X ≫ δᵣ E r q) ≫ E.obj r ⊴ᵣ n := by
  rw [μₗ_naturality_left_assoc, ← E.map_comp_assoc, h, E.map_comp_assoc]
  simp only [Category.assoc, Functor.OplaxRightLinear.δᵣ_naturality_right]

end

section Unit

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

/-- The image of the crossing of units, read at the units of the targets. -/
theorem crossMap_unit_η (x : X) :
    η J ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom ≫ (ρᵣ (G.obj x)).inv =
      crossMap A ((λₗ x).hom ≫ (ρᵣ x).inv) ≫ G.obj x ⊴ᵣ η K := by
  simp [crossMap_unit, ← MonoidalRightAction.actionHomRight_comp]

/-- The image of a crossing whose conjugate is known. -/
theorem crossMap_eq_conjugate {c : C} {x : X} {d : D} {c₀ : P} {d₀ : Q} {f : J.obj c ⟶ c₀}
    {g : K.obj d ≅ d₀} {s : c ⊙ₗ x ⟶ x ⊙ᵣ d} {s₀ : c₀ ⊙ₗ G.obj x ⟶ G.obj x ⊙ᵣ d₀}
    (e : f ⊵ₗ G.obj x ≫ s₀ = crossMap A s ≫ G.obj x ⊴ᵣ g.hom) :
    crossMap A s = f ⊵ₗ G.obj x ≫ s₀ ≫ G.obj x ⊴ᵣ g.inv := by
  rw [reassoc_of% e, ← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalRightAction.actionHomRight_id, Category.comp_id]

end Unit

section Decode

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule S T} {x : S.carrier} {y : T.carrier}
  {x' : (TensorCat.code S).Obj} {y' : (TensorCat.code T).Obj}
  (a : (TensorCat.decode S).obj x' ≅ x) (b : (TensorCat.decode T).obj y' ≅ y)

/-- Decoding maps a coded crossing to the crossing. -/
theorem crossMap_decode (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (n : (TensorCatBimodule.code M).Obj) :
    a.hom ⊵ₗ (TensorCatBimodule.decode M).toFunctor.obj n ≫
        (e ((TensorCatBimodule.decode M).toFunctor.obj n)).hom =
      crossMap (decodeActionMap M) (codedCrossing M a b e n).hom ≫
        (TensorCatBimodule.decode M).toFunctor.obj n ⊴ᵣ b.hom := by
  rw [crossMap_eq (decodeActionMap M) (carriesCrossing_decode a b e n)]
  change _ = (a.hom ⊵ₗ _ ≫ (e _).hom ≫ _ ⊴ᵣ b.inv) ≫ _
  simp [← MonoidalRightAction.actionHomRight_comp]

/-- The coded crossing at the code of an object. -/
theorem codedCrossing_encode {e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y}
    (he : ∀ {m m' : M.carrier} (g : m ⟶ m'), x ⊴ₗ g ≫ (e m').hom = (e m).hom ≫ g ⊵ᵣ y)
    (m : M.carrier) :
    (codedCrossing M a b e ((TensorCatBimodule.encode M).toFunctor.obj m)).hom =
      μₗ (TensorCatBimodule.encode M).toFunctor x' m ≫
        (TensorCatBimodule.encode M).toFunctor.map (decodedCrossing M a b e m).hom ≫
          δᵣ (TensorCatBimodule.encode M).toFunctor m y' := by
  rw [reassoc_of% (carriesCrossing_encode a b he m), Functor.RightLinear.μᵣ_comp_δᵣ,
    Category.comp_id]

end Decode

end BraidedDualizability.BrTensModel

end
