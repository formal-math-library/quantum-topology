import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductSquares

/-!
# Families of monoidal products in the spaces of all arrows

`isSymmetricTensorFamily_of_strictSquares` in the spaces of all 1-, 2- and 3-morphisms of the
values of a functor from Segal's category to 4-uple simplicial spaces, with the labels read over
the projections that forget paths. The spaces of arrows in which the labels lie are kept
abstract, and so are the labels, with equations to the arrows of the strict morphisms:
instances are then compared term by term, without unfolding the spaces.

## Main results

* `BraidedDualizability.BrTensModel.isSymmetricTensorFamily_arrows`,
  `isSymmetricTensorFamily_arrowsTwo`, `isSymmetricTensorFamily_arrowsThree`: the three depths.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapCell₁)
open TensorCat (foldMorphism)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.BrTensModel

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (hA : IsSymmetricMonoidal A)
  {B : Type*} [IsEmpty B]

section Arrows

variable {P' A₁ A₂ A₃ : NUpleSimplicialSpace.{u} 3}
  {x₁ y₁ x₂ y₂ x₃ y₃ : (A.obj (1 : ℕ)).Obj}
  {p : P' ⟶ (A.obj (2 : ℕ)).curry _⦋1⦌}
  {α₁ : P' ⟶ A₁} {α₂ : P' ⟶ A₂} {α₃ : P' ⟶ A₃}
  {ψ₁ : A₁ ⟶ (A.obj (1 : ℕ)).homSpace x₁ y₁}
  {ψ₂ : A₂ ⟶ (A.obj (1 : ℕ)).homSpace x₂ y₂}
  {ψ₃ : A₃ ⟶ (A.obj (1 : ℕ)).homSpace x₃ y₃}
  (e₁ : p ≫ (curryMap (A.map (SegalGamma.segalMorphism 2 0))).app (op ⦋1⦌) =
    α₁ ≫ ψ₁ ≫ homSpaceArrow (A.obj (1 : ℕ)) x₁ y₁)
  (e₂ : p ≫ (curryMap (A.map (SegalGamma.segalMorphism 2 1))).app (op ⦋1⦌) =
    α₂ ≫ ψ₂ ≫ homSpaceArrow (A.obj (1 : ℕ)) x₂ y₂)
  (e₃ : p ≫ (curryMap (A.map foldMorphism)).app (op ⦋1⦌) =
    α₃ ≫ ψ₃ ≫ homSpaceArrow (A.obj (1 : ℕ)) x₃ y₃)
  {I₁ I₂ I₃ : Type*} {R : I₁ × I₂ × I₃ → Type*} {S : (Σ p, R p) → (Σ p, R p) → Type*}
  {l r : B → Σ p, R p} {a₁ : I₁ → A₁.Obj} {a₂ : I₂ → A₂.Obj} {a₃ : I₃ → A₃.Obj}
  {L₁ : I₁ → ((A.obj (1 : ℕ)).homSpace x₁ y₁).Obj} {L₂ : I₂ → ((A.obj (1 : ℕ)).homSpace x₂ y₂).Obj}
  {L₃ : I₃ → ((A.obj (1 : ℕ)).homSpace x₃ y₃).Obj}
  {J₁ : I₁ → I₁ → Type*} {J₂ : I₂ → I₂ → Type*} {J₃ : I₃ → I₃ → Type*}
  {m₁ : ∀ {i i' : I₁}, J₁ i i' → (Hom (a₁ i) (a₁ i')).Object}
  {m₂ : ∀ {i i' : I₂}, J₂ i i' → (Hom (a₂ i) (a₂ i')).Object}
  {m₃ : ∀ {i i' : I₃}, J₃ i i' → (Hom (a₃ i) (a₃ i')).Object}
  {M₁ : ∀ {i i' : I₁}, J₁ i i' → (((A.obj (1 : ℕ)).homSpace x₁ y₁).homSpace (L₁ i) (L₁ i')).Obj}
  {M₂ : ∀ {i i' : I₂}, J₂ i i' → (((A.obj (1 : ℕ)).homSpace x₂ y₂).homSpace (L₂ i) (L₂ i')).Obj}
  {M₃ : ∀ {i i' : I₃}, J₃ i i' → (((A.obj (1 : ℕ)).homSpace x₃ y₃).homSpace (L₃ i) (L₃ i')).Obj}
  {q₁ : ∀ {τ τ'}, S τ τ' → J₁ τ.1.1 τ'.1.1}
  {q₂ : ∀ {τ τ'}, S τ τ' → J₂ τ.1.2.1 τ'.1.2.1}
  {q₃ : ∀ {τ τ'}, S τ τ' → J₃ τ.1.2.2 τ'.1.2.2}

include hA e₁ e₂ e₃ in
/-- Strict witnesses over squares give families of monoidal products in the spaces of all
1-morphisms. The labels `L`, `M` of the factors are variables equal to the arrows of the strict
morphisms, so that in applications they appear exactly as they are named there. -/
theorem isSymmetricTensorFamily_arrows
    (hL₁ : ∀ i, MapsObj ψ₁ (a₁ i) (L₁ i)) (hL₂ : ∀ i, MapsObj ψ₂ (a₂ i) (L₂ i))
    (hL₃ : ∀ i, MapsObj ψ₃ (a₃ i) (L₃ i))
    (hM₁ : ∀ {i i'} (j : J₁ i i'), MapsObj (homToMapOfEq ψ₁ (hL₁ i) (hL₁ i')) (m₁ j) (M₁ j))
    (hM₂ : ∀ {i i'} (j : J₂ i i'), MapsObj (homToMapOfEq ψ₂ (hL₂ i) (hL₂ i')) (m₂ j) (M₂ j))
    (hM₃ : ∀ {i i'} (j : J₃ i i'), MapsObj (homToMapOfEq ψ₃ (hL₃ i) (hL₃ i')) (m₃ j) (M₃ j))
    (t : (Σ p, R p) → P'.Obj) (h₁ : ∀ τ, objMap α₁ (t τ) = a₁ τ.1.1)
    (h₂ : ∀ τ, objMap α₂ (t τ) = a₂ τ.1.2.1) (h₃ : ∀ τ, objMap α₃ (t τ) = a₃ τ.1.2.2)
    (hs : ∀ {τ τ'} (s : S τ τ'), ∃ v : (Hom (t τ) (t τ')).Object,
      mapCell₁ α₁ v.1 = (m₁ (q₁ s)).1 ∧ mapCell₁ α₂ v.1 = (m₂ (q₂ s)).1 ∧
        mapCell₁ α₃ v.1 = (m₃ (q₃ s)).1)
    {Fb Gb Kb} :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3)
      (T := Σ p, R p) (S := S) (B := B) l r
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) x₁ y₁) (L₁ τ.1.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) x₂ y₂) (L₂ τ.1.2.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) x₃ y₃) (L₃ τ.1.2.2))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) x₁ y₁) _ _) (M₁ (q₁ s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) x₂ y₂) _ _) (M₂ (q₂ s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) x₃ y₃) _ _) (M₃ (q₃ s)))
      Fb Gb Kb :=
  isSymmetricTensorFamily_of_strictSquares (A := A ⋙ arrowsFunctor 3)
    (IsSymmetricMonoidal.comp_arrowsFunctor hA) e₁ e₂ e₃ t h₁ h₂ h₃
    (fun τ => hL₁ τ.1.1) (fun τ => hL₂ τ.1.2.1) (fun τ => hL₃ τ.1.2.2) (fun s => hM₁ (q₁ s))
    (fun s => hM₂ (q₂ s)) (fun s => hM₃ (q₃ s)) hs

end Arrows

section ArrowsTwo

variable {P' A₁ A₂ A₃ : NUpleSimplicialSpace.{u} 2}
  {U₁ U₂ U₃ : NUpleSimplicialSpace.{u} 3}
  {χ₁ : U₁ ⟶ (A.obj (1 : ℕ)).curry _⦋1⦌} {x₁ y₁ : U₁.Obj}
  {χ₂ : U₂ ⟶ (A.obj (1 : ℕ)).curry _⦋1⦌} {x₂ y₂ : U₂.Obj}
  {χ₃ : U₃ ⟶ (A.obj (1 : ℕ)).curry _⦋1⦌} {x₃ y₃ : U₃.Obj}
  {p : P' ⟶ ((A.obj (2 : ℕ)).curry _⦋1⦌).curry _⦋1⦌}
  {α₁ : P' ⟶ A₁} {α₂ : P' ⟶ A₂} {α₃ : P' ⟶ A₃}
  {ψ₁ : A₁ ⟶ U₁.homSpace x₁ y₁}
  {ψ₂ : A₂ ⟶ U₂.homSpace x₂ y₂}
  {ψ₃ : A₃ ⟶ U₃.homSpace x₃ y₃}
  (e₁ : p ≫
      (curryMap ((curryMap (A.map (SegalGamma.segalMorphism 2 0))).app (op ⦋1⦌))).app (op ⦋1⦌) =
    α₁ ≫ ψ₁ ≫ arrowsOver χ₁ x₁ y₁)
  (e₂ : p ≫
      (curryMap ((curryMap (A.map (SegalGamma.segalMorphism 2 1))).app (op ⦋1⦌))).app (op ⦋1⦌) =
    α₂ ≫ ψ₂ ≫ arrowsOver χ₂ x₂ y₂)
  (e₃ : p ≫ (curryMap ((curryMap (A.map foldMorphism)).app (op ⦋1⦌))).app (op ⦋1⦌) =
    α₃ ≫ ψ₃ ≫ arrowsOver χ₃ x₃ y₃)
  {I₁ I₂ I₃ : Type*} {R : I₁ × I₂ × I₃ → Type*} {S : (Σ p, R p) → (Σ p, R p) → Type*}
  {l r : B → Σ p, R p} {a₁ : I₁ → A₁.Obj} {a₂ : I₂ → A₂.Obj} {a₃ : I₃ → A₃.Obj}
  {L₁ : I₁ → (U₁.homSpace x₁ y₁).Obj} {L₂ : I₂ → (U₂.homSpace x₂ y₂).Obj}
  {L₃ : I₃ → (U₃.homSpace x₃ y₃).Obj}
  {J₁ : I₁ → I₁ → Type*} {J₂ : I₂ → I₂ → Type*} {J₃ : I₃ → I₃ → Type*}
  {m₁ : ∀ {i i' : I₁}, J₁ i i' → (Hom (a₁ i) (a₁ i')).Object}
  {m₂ : ∀ {i i' : I₂}, J₂ i i' → (Hom (a₂ i) (a₂ i')).Object}
  {m₃ : ∀ {i i' : I₃}, J₃ i i' → (Hom (a₃ i) (a₃ i')).Object}
  {M₁ : ∀ {i i' : I₁}, J₁ i i' → ((U₁.homSpace x₁ y₁).homSpace (L₁ i) (L₁ i')).Obj}
  {M₂ : ∀ {i i' : I₂}, J₂ i i' → ((U₂.homSpace x₂ y₂).homSpace (L₂ i) (L₂ i')).Obj}
  {M₃ : ∀ {i i' : I₃}, J₃ i i' → ((U₃.homSpace x₃ y₃).homSpace (L₃ i) (L₃ i')).Obj}
  {q₁ : ∀ {τ τ'}, S τ τ' → J₁ τ.1.1 τ'.1.1}
  {q₂ : ∀ {τ τ'}, S τ τ' → J₂ τ.1.2.1 τ'.1.2.1}
  {q₃ : ∀ {τ τ'}, S τ τ' → J₃ τ.1.2.2 τ'.1.2.2}

include hA e₁ e₂ e₃ in
/-- Strict witnesses over squares give families of monoidal products in the spaces of all
2-morphisms. The labels `L`, `M` of the factors are variables equal to the arrows of the strict
morphisms, so that in applications they appear exactly as they are named there. -/
theorem isSymmetricTensorFamily_arrowsTwo
    (hL₁ : ∀ i, MapsObj ψ₁ (a₁ i) (L₁ i)) (hL₂ : ∀ i, MapsObj ψ₂ (a₂ i) (L₂ i))
    (hL₃ : ∀ i, MapsObj ψ₃ (a₃ i) (L₃ i))
    (hM₁ : ∀ {i i'} (j : J₁ i i'), MapsObj (homToMapOfEq ψ₁ (hL₁ i) (hL₁ i')) (m₁ j) (M₁ j))
    (hM₂ : ∀ {i i'} (j : J₂ i i'), MapsObj (homToMapOfEq ψ₂ (hL₂ i) (hL₂ i')) (m₂ j) (M₂ j))
    (hM₃ : ∀ {i i'} (j : J₃ i i'), MapsObj (homToMapOfEq ψ₃ (hL₃ i) (hL₃ i')) (m₃ j) (M₃ j))
    (t : (Σ p, R p) → P'.Obj) (h₁ : ∀ τ, objMap α₁ (t τ) = a₁ τ.1.1)
    (h₂ : ∀ τ, objMap α₂ (t τ) = a₂ τ.1.2.1) (h₃ : ∀ τ, objMap α₃ (t τ) = a₃ τ.1.2.2)
    (hs : ∀ {τ τ'} (s : S τ τ'), ∃ v : (Hom (t τ) (t τ')).Object,
      mapCell₁ α₁ v.1 = (m₁ (q₁ s)).1 ∧ mapCell₁ α₂ v.1 = (m₂ (q₂ s)).1 ∧
        mapCell₁ α₃ v.1 = (m₃ (q₃ s)).1)
    {Fb Gb Kb} :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (T := Σ p, R p) (S := S) (B := B) l r
      (fun τ => objMap (arrowsOver χ₁ x₁ y₁) (L₁ τ.1.1))
      (fun τ => objMap (arrowsOver χ₂ x₂ y₂) (L₂ τ.1.2.1))
      (fun τ => objMap (arrowsOver χ₃ x₃ y₃) (L₃ τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver χ₁ x₁ y₁) _ _) (M₁ (q₁ s)))
      (fun s => objMap (homSpaceMap (arrowsOver χ₂ x₂ y₂) _ _) (M₂ (q₂ s)))
      (fun s => objMap (homSpaceMap (arrowsOver χ₃ x₃ y₃) _ _) (M₃ (q₃ s)))
      Fb Gb Kb :=
  isSymmetricTensorFamily_of_strictSquares (A := A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
    (IsSymmetricMonoidal.comp_arrowsFunctor (IsSymmetricMonoidal.comp_arrowsFunctor hA))
    e₁ e₂ e₃ t h₁ h₂ h₃
    (fun τ => hL₁ τ.1.1) (fun τ => hL₂ τ.1.2.1) (fun τ => hL₃ τ.1.2.2) (fun s => hM₁ (q₁ s))
    (fun s => hM₂ (q₂ s)) (fun s => hM₃ (q₃ s)) hs

end ArrowsTwo

section ArrowsThree

variable {P' A₁ A₂ A₃ : NUpleSimplicialSpace.{u} 1}
  {U₁ U₂ U₃ : NUpleSimplicialSpace.{u} 2}
  {χ₁ : U₁ ⟶ ((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌} {x₁ y₁ : U₁.Obj}
  {χ₂ : U₂ ⟶ ((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌} {x₂ y₂ : U₂.Obj}
  {χ₃ : U₃ ⟶ ((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌} {x₃ y₃ : U₃.Obj}
  {p : P' ⟶ (((A.obj (2 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌}
  {α₁ : P' ⟶ A₁} {α₂ : P' ⟶ A₂} {α₃ : P' ⟶ A₃}
  {ψ₁ : A₁ ⟶ U₁.homSpace x₁ y₁}
  {ψ₂ : A₂ ⟶ U₂.homSpace x₂ y₂}
  {ψ₃ : A₃ ⟶ U₃.homSpace x₃ y₃}
  (e₁ : p ≫
      (curryMap ((curryMap ((curryMap (A.map (SegalGamma.segalMorphism 2 0))).app (op ⦋1⦌))).app
        (op ⦋1⦌))).app (op ⦋1⦌) =
    α₁ ≫ ψ₁ ≫ arrowsOver χ₁ x₁ y₁)
  (e₂ : p ≫
      (curryMap ((curryMap ((curryMap (A.map (SegalGamma.segalMorphism 2 1))).app (op ⦋1⦌))).app
        (op ⦋1⦌))).app (op ⦋1⦌) =
    α₂ ≫ ψ₂ ≫ arrowsOver χ₂ x₂ y₂)
  (e₃ : p ≫
      (curryMap ((curryMap ((curryMap (A.map foldMorphism)).app (op ⦋1⦌))).app
        (op ⦋1⦌))).app (op ⦋1⦌) =
    α₃ ≫ ψ₃ ≫ arrowsOver χ₃ x₃ y₃)
  {I₁ I₂ I₃ : Type*} {R : I₁ × I₂ × I₃ → Type*} {S : (Σ p, R p) → (Σ p, R p) → Type*}
  {l r : B → Σ p, R p} {a₁ : I₁ → A₁.Obj} {a₂ : I₂ → A₂.Obj} {a₃ : I₃ → A₃.Obj}
  {L₁ : I₁ → (U₁.homSpace x₁ y₁).Obj} {L₂ : I₂ → (U₂.homSpace x₂ y₂).Obj}
  {L₃ : I₃ → (U₃.homSpace x₃ y₃).Obj}
  {J₁ : I₁ → I₁ → Type*} {J₂ : I₂ → I₂ → Type*} {J₃ : I₃ → I₃ → Type*}
  {m₁ : ∀ {i i' : I₁}, J₁ i i' → (Hom (a₁ i) (a₁ i')).Object}
  {m₂ : ∀ {i i' : I₂}, J₂ i i' → (Hom (a₂ i) (a₂ i')).Object}
  {m₃ : ∀ {i i' : I₃}, J₃ i i' → (Hom (a₃ i) (a₃ i')).Object}
  {M₁ : ∀ {i i' : I₁}, J₁ i i' → ((U₁.homSpace x₁ y₁).homSpace (L₁ i) (L₁ i')).Obj}
  {M₂ : ∀ {i i' : I₂}, J₂ i i' → ((U₂.homSpace x₂ y₂).homSpace (L₂ i) (L₂ i')).Obj}
  {M₃ : ∀ {i i' : I₃}, J₃ i i' → ((U₃.homSpace x₃ y₃).homSpace (L₃ i) (L₃ i')).Obj}
  {q₁ : ∀ {τ τ'}, S τ τ' → J₁ τ.1.1 τ'.1.1}
  {q₂ : ∀ {τ τ'}, S τ τ' → J₂ τ.1.2.1 τ'.1.2.1}
  {q₃ : ∀ {τ τ'}, S τ τ' → J₃ τ.1.2.2 τ'.1.2.2}

include hA e₁ e₂ e₃ in
/-- Strict witnesses over squares give families of monoidal products in the spaces of all
3-morphisms. The labels `L`, `M` of the factors are variables equal to the arrows of the strict
morphisms, so that in applications they appear exactly as they are named there. -/
theorem isSymmetricTensorFamily_arrowsThree
    (hL₁ : ∀ i, MapsObj ψ₁ (a₁ i) (L₁ i)) (hL₂ : ∀ i, MapsObj ψ₂ (a₂ i) (L₂ i))
    (hL₃ : ∀ i, MapsObj ψ₃ (a₃ i) (L₃ i))
    (hM₁ : ∀ {i i'} (j : J₁ i i'), MapsObj (homToMapOfEq ψ₁ (hL₁ i) (hL₁ i')) (m₁ j) (M₁ j))
    (hM₂ : ∀ {i i'} (j : J₂ i i'), MapsObj (homToMapOfEq ψ₂ (hL₂ i) (hL₂ i')) (m₂ j) (M₂ j))
    (hM₃ : ∀ {i i'} (j : J₃ i i'), MapsObj (homToMapOfEq ψ₃ (hL₃ i) (hL₃ i')) (m₃ j) (M₃ j))
    (t : (Σ p, R p) → P'.Obj) (h₁ : ∀ τ, objMap α₁ (t τ) = a₁ τ.1.1)
    (h₂ : ∀ τ, objMap α₂ (t τ) = a₂ τ.1.2.1) (h₃ : ∀ τ, objMap α₃ (t τ) = a₃ τ.1.2.2)
    (hs : ∀ {τ τ'} (s : S τ τ'), ∃ v : (Hom (t τ) (t τ')).Object,
      mapCell₁ α₁ v.1 = (m₁ (q₁ s)).1 ∧ mapCell₁ α₂ v.1 = (m₂ (q₂ s)).1 ∧
        mapCell₁ α₃ v.1 = (m₃ (q₃ s)).1)
    {Fb Gb Kb} :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ p, R p) (S := S) (B := B) l r
      (fun τ => objMap (arrowsOver χ₁ x₁ y₁) (L₁ τ.1.1))
      (fun τ => objMap (arrowsOver χ₂ x₂ y₂) (L₂ τ.1.2.1))
      (fun τ => objMap (arrowsOver χ₃ x₃ y₃) (L₃ τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver χ₁ x₁ y₁) _ _) (M₁ (q₁ s)))
      (fun s => objMap (homSpaceMap (arrowsOver χ₂ x₂ y₂) _ _) (M₂ (q₂ s)))
      (fun s => objMap (homSpaceMap (arrowsOver χ₃ x₃ y₃) _ _) (M₃ (q₃ s)))
      Fb Gb Kb :=
  isSymmetricTensorFamily_of_strictSquares
    (A := A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
    (IsSymmetricMonoidal.comp_arrowsFunctor (IsSymmetricMonoidal.comp_arrowsFunctor
      (IsSymmetricMonoidal.comp_arrowsFunctor hA)))
    e₁ e₂ e₃ t h₁ h₂ h₃
    (fun τ => hL₁ τ.1.1) (fun τ => hL₂ τ.1.2.1) (fun τ => hL₃ τ.1.2.2) (fun s => hM₁ (q₁ s))
    (fun s => hM₂ (q₂ s)) (fun s => hM₃ (q₃ s)) hs

end ArrowsThree

end BraidedDualizability.BrTensModel

end
