/-
Linearity from a restriction along a monoidal equivalence.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.Transported
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Linearity over the target of a monoidal equivalence

* `BraidedDualizability.AdjointOne.exists_leftLinear_of_restrict`: a functor linear over the
  restriction of two actions along a monoidal equivalence is linear over the actions, with the
  same comparisons.
* `BraidedDualizability.AdjointOne.exists_rightLinear_of_leftLinear_mop`: a functor linear over
  the left actions of the monoidal opposite is linear over the right actions.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.AdjointOne

open Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {X : Type u₂} [Category.{v₂} X] [MonoidalCategory X]
  {Z : Type u₃} [Category.{v₃} Z] {Z' : Type u₄} [Category.{v₄} Z'] {H : Z ⥤ Z'}

section

variable [MonoidalLeftAction X Z] [MonoidalLeftAction X Z']

/-- A functor linear over a restriction along a monoidal equivalence is linear, with the same
comparisons. -/
theorem exists_leftLinear_of_restrict (F : A ⥤ X) [F.Monoidal] [F.IsEquivalence]
    (r : letI := restrictLeftAction F Z; letI := restrictLeftAction F Z'; H.LeftLinear A) :
    ∃ μ : H.LeftLinear X, ∀ a z,
      (letI := μ; μₗ H (F.obj a) z) =
        letI := restrictLeftAction F Z
        letI := restrictLeftAction F Z'
        letI := r
        μₗ H a z := by
  let _ := restrictLeftAction F Z
  let _ := restrictLeftAction F Z'
  let _ := r
  let e := F.asEquivalence
  let c (x : X) : F.obj (e.inverse.obj x) ≅ x := e.counitIso.app x
  let J (x : X) (z : Z) : x ⊙ₗ H.obj z ≅ H.obj (x ⊙ₗ z) :=
    (((MonoidalLeftAction.curriedAction X Z').mapIso (c x).symm).app (H.obj z)) ≪≫
      Functor.LeftLinear.μₗIso H (e.inverse.obj x) z ≪≫
        H.mapIso (((MonoidalLeftAction.curriedAction X Z).mapIso (c x)).app z)
  have hc : ∀ {a : A} {x : X} (f : F.obj a ⟶ x),
      IsLeftCompatible (X := X) (x := F.obj a) (y := x) (fun z ↦ μₗ H a z)
        (fun z ↦ (J x z).hom) f := fun {a x} f z ↦ by
    obtain ⟨φ, hφ⟩ := F.map_surjective (f ≫ (c x).inv)
    have h : MonoidalLeftAction.actionHomLeft (C := X) (F.map φ) (H.obj z) ≫
        μₗ H (e.inverse.obj x) z = μₗ H a z ≫
          H.map (MonoidalLeftAction.actionHomLeft (C := X) (F.map φ) z) :=
      μₗ_naturality_left H φ z
    rw [hφ, MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      H.map_comp, Category.assoc] at h
    change f ⊵ₗ H.obj z ≫ (c x).inv ⊵ₗ H.obj z ≫ μₗ H (e.inverse.obj x) z ≫
      H.map ((c x).hom ⊵ₗ z) = μₗ H a z ≫ H.map (f ⊵ₗ z)
    rw [reassoc_of% h, ← H.map_comp, ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft, H.map_id, Category.comp_id]
  have nr : ∀ (x : X) {z z' : Z} (g : z ⟶ z'),
      x ⊴ₗ H.map g ≫ (J x z').hom = (J x z).hom ≫ H.map (x ⊴ₗ g) := fun x {z z'} g ↦ by
    have h : MonoidalLeftAction.actionHomRight (C := X) (F.obj (e.inverse.obj x)) (H.map g) ≫
        μₗ H (e.inverse.obj x) z' = μₗ H (e.inverse.obj x) z ≫
          H.map (MonoidalLeftAction.actionHomRight (C := X) (F.obj (e.inverse.obj x)) g) :=
      μₗ_naturality_right H (e.inverse.obj x) g
    rw [← cancel_epi ((c x).hom ⊵ₗ H.obj z), ← MonoidalLeftAction.action_exchange_assoc,
      hc (c x).hom z', reassoc_of% h, reassoc_of% (hc (c x).hom z), ← H.map_comp, ← H.map_comp,
      MonoidalLeftAction.action_exchange]
  have hl : ∀ {x y : X} (f : x ⟶ y), IsLeftCompatible (fun z ↦ (J x z).hom)
      (fun z ↦ (J y z).hom) f := fun {x y} f ↦ by
    have := (hc (c x).hom).inv.comp (hc ((c x).hom ≫ f))
    rwa [Iso.inv_hom_id_assoc] at this
  refine ⟨leftLinearOfIso J (fun f z ↦ hl f z) (fun x _ _ g ↦ nr x g) (fun x y z ↦ ?_)
    (fun z ↦ ?_), fun a z ↦ ?_⟩
  · let a := e.inverse.obj x
    let b := e.inverse.obj y
    let q : F.obj (a ⊗ b) ≅ x ⊗ y :=
      (Functor.Monoidal.μIso F a b).symm ≪≫ whiskerRightIso (c x) _ ≪≫ whiskerLeftIso x (c y)
    -- both comparisons at the tensor product are those of the restriction
    have h₁ : IsLeftCompatible (X := X) (fun z ↦ μₗ H (a ⊗ b) z)
        (leftTensorComparison (fun z ↦ (J x z).hom) (fun z ↦ (J y z).hom)) q.hom :=
      (isLeftCompatible_δ F r a b).comp ((hc (c x).hom).whiskerRight.comp
        (IsLeftCompatible.whiskerLeft (fun g ↦ nr x g) (hc (c y).hom)))
    have h := ((hc q.hom).inv.comp h₁) z
    simp only [Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp, H.map_id,
      Category.comp_id, leftTensorComparison] at h
    rw [← h]
    simp [← Functor.map_comp]
  · let q : F.obj (𝟙_ A) ≅ 𝟙_ X := (Functor.Monoidal.εIso F).symm
    have h₁ : IsLeftCompatible (X := X) (fun z ↦ μₗ H (𝟙_ A) z)
        (fun z ↦ (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv) q.hom := isLeftCompatible_η F r
    have h := ((hc q.hom).inv.comp h₁) z
    simp only [Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp, H.map_id,
      Category.comp_id] at h
    rw [← h]
    simp [← Functor.map_comp]
  · have h := hc (𝟙 (F.obj a)) z
    simp only [MonoidalLeftAction.id_actionHomLeft, Category.id_comp, H.map_id,
      Category.comp_id] at h
    exact h

end

section

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable [MonoidalRightAction X Z] [MonoidalRightAction X Z']

/-- A functor linear over the left actions of the monoidal opposite is linear over the right
actions, with the same comparisons. -/
theorem exists_rightLinear_of_leftLinear_mop (r : H.LeftLinear Xᴹᵒᵖ) :
    ∃ μ : H.RightLinear X, ∀ (x : X) (z : Z),
      (letI := μ; μᵣ H z x) =
        (letI := r; show H.obj z ⊙ᵣ x ⟶ H.obj (z ⊙ᵣ x) from μₗ H (mop x) z) := by
  let _ := r
  refine ⟨rightLinearOfIso (fun z x ↦ Functor.LeftLinear.μₗIso H (mop x) z)
    (fun z _ _ f ↦ μₗ_naturality_left H f.mop z)
    (fun f x ↦ μₗ_naturality_right H (mop x) f)
    (fun z x y ↦ μₗ_associativity H (mop y) (mop x) z)
    (fun z ↦ μₗ_unitality (C := Xᴹᵒᵖ) H z), fun _ _ ↦ rfl⟩

end

end BraidedDualizability.AdjointOne
