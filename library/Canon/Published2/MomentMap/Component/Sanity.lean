/-
Tests for the components of a quantum moment map.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.Links2.PatternCrossing.Dual
import Canon.Lemmas.TensorCat.BraidLineAction
import Canon.Published2.MomentMap.Component

/-!
# Tests for the components of a quantum moment map

* A map out of the coend is the quantum moment map of the library exactly when the automorphism is
  natural and the map has these components.
* The components of a natural automorphism are dinatural, so there is one map out of the coend.
* The component of the conjugate of an automorphism carries `V` in the place of `V*`.
* For the identity the component is the evaluation.
* On the braided line, acting on itself with its double braiding as monodromy, the component of the
  object `n` at `v` is labelled `-2nv`.
-/

namespace MomentComponentSanity

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction Published2.MomentMap

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- The quantum moment map of the library is the map with these components. -/
theorem isMomentMap_iff [BraidedCategory A] (F : BraidedCategory.CoendAlgebra A) (N : M)
    [(actionLeft A N).IsLeftAdjoint] (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (ρ : F.X ⟶ (internalEnd N).X) :
    IsMomentMap F N Γ ρ ↔
      (∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) ∧
      ∀ (V : A) [HasRightDual V],
        (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv N N = component Γ N V :=
  and_congr_right fun _ => forall₂_congr fun _ _ => (Iso.inv_comp_eq _).symm

/-- The components of a natural automorphism are dinatural. -/
theorem dinatural {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
    (N : M) {V W : A} [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    (N ⊴ᵣ (fᘁ : (Wᘁ : A) ⟶ (Vᘁ : A))) ⊵ᵣ V ≫ component Γ N V =
      (N ⊙ᵣ (Wᘁ : A)) ⊴ᵣ f ≫ component Γ N W := by
  have h := hΓ (𝟙 N) (fᘁ)
  rw [id_actionHom] at h
  have h₁ : (N ⊴ᵣ (fᘁ)) ⊵ᵣ V =
      (αᵣ N (Wᘁ : A) V).inv ≫ N ⊴ᵣ ((fᘁ) ▷ V) ≫ (αᵣ N (Vᘁ : A) V).hom := by simp
  have h₂ : (N ⊙ᵣ (Wᘁ : A)) ⊴ᵣ f =
      (αᵣ N (Wᘁ : A) V).inv ≫ N ⊴ᵣ ((Wᘁ : A) ◁ f) ≫ (αᵣ N (Wᘁ : A) W).hom := by simp
  simp only [component]
  rw [← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc, h₁, action_exchange_assoc, h₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← actionHomRight_comp_assoc, rightAdjointMate_comp_evaluation f, actionHomRight_comp_assoc]

/-- For the identity the component is the evaluation. -/
theorem component_refl (N : M) (V : A) [HasRightDual V] :
    component (fun _ _ => Iso.refl _) N V =
      (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom := by
  simp [component]

/-- The component of the conjugate carries `V` in the place of `V*`. -/
theorem isConjugateAt_iff [BraidedCategory A] (N : M)
    (Γ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) :
    IsConjugateAt N Γ G ↔ ∀ (V : A) [HasRightDual V],
      component G N V =
        (Γ (N ⊙ᵣ (Vᘁ : A)) V).hom ≫ component (fun _ _ => Iso.refl _) N V := by
  simp only [component_refl]
  rfl

end General

section Line

open CategoryTheory.EnrichedSanity BraidLine Published2.PatternCrossing

/-- On the braided line, with the double braiding as monodromy, the component of the object `n` at
`v` is labelled `-2nv`. -/
theorem lab_component_line (n v : ℤ) :
    letI := lineDual v
    lab (component (fun m a : BraidLine => β_ m a ≪≫ β_ a m) ⟨n⟩ ⟨v⟩) = -(2 * n * v) := by
  let := lineDual v
  have h1 : n + -v + v = n := neg_add_cancel_right n v
  have h2 : n + (-v + v) = n := by rw [neg_add_cancel, add_zero]
  have e (a b : BraidLine) : lab (β_ a b ≪≫ β_ b a).hom = 2 * a.val * b.val := by
    refine (lab_comp_of_eq _ _ rfl).trans ?_
    rw [lab_braiding_hom, lab_braiding_hom]
    ring
  refine (lab_comp_of_eq _ _ (by exact h1)).trans ?_
  refine (congrArg₂ (· + ·) (e _ _) ((lab_comp_of_eq _ _ (by exact h1)).trans
    (congrArg (_ + ·) (lab_comp_of_eq _ _ (by exact h2))))).trans ?_
  change 2 * n * -v + (0 + (0 + 0)) = _
  ring

end Line

end MomentComponentSanity
