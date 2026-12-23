import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Morita
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.PullbackBoxes
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomUnitors

/-!
# Lifting equivalences of planes from their vertices

Morphisms of planes starting at some vertices of the first direction of a plane are equivalences,
every box over one vertex being degenerate, and they are the restrictions, up to icons, of one
equivalence starting at the whole plane. Equivalences of planes preserve the Morita condition.

## Main results

* `BraidedDualizability.BrTensModel.PlaneHom.inverseInverseIso`: inverting twice.
* `BraidedDualizability.BrTensModel.Plane.IsMorita.of_equivalence`: Morita planes along
  equivalences.
* `BraidedDualizability.BrTensModel.Plane.exists_lift_points`: equivalences lift from vertices.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

namespace PlaneHom

/-- Over a single point of `P` every functor of a morphism of planes is an equivalence. -/
theorem isEquivalence_of_subsingleton [Subsingleton P] (F : PlaneHom A B) (p q : Q) (g : p ≤ q)
    (i j : P) (h : i ≤ j) : ((F.row p q g).app i j h).IsEquivalence := by
  obtain rfl : i = j := Subsingleton.elim i j
  exact (F.row p q g).isEquivalence i

variable (F : PlaneHom A B) [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence]

/-- The inverse of the inverse of a morphism is isomorphic to it. -/
def inverseInverseIso : F.inverse.inverse ≅ F :=
  (idCompIso F.inverse.inverse).symm ≪≫ hcompIso F.compInverse.symm (Iso.refl _) ≪≫
    assocIso F F.inverse F.inverse.inverse ≪≫ hcompIso (Iso.refl F) F.inverse.compInverse ≪≫
      compIdIso F

end PlaneHom

namespace Plane

/-- A plane with an equivalence from a Morita plane is Morita. -/
theorem IsMorita.of_equivalence (hA : A.IsMorita) (F : PlaneHom A B)
    [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence] : B.IsMorita where
  row p q g := isMoritaDiagram_of_equivalence_from (F.row p q g) (hA.row p q g)
  col i j h := isMoritaDiagram_of_equivalence_from (F.col i j h) (hA.col i j h)

/-- Morphisms starting at vertices of the first direction of a plane are, up to icons, the
restrictions of an equivalence starting at it, whose target has exactly the given restrictions. -/
theorem exists_lift_points {R ι : Type} [Preorder R] [Subsingleton R] (X : Plane k P Q)
    (f : ι → (R →o P)) (hf : ∀ t t' a a', f t a = f t' a' → t = t') (W : ι → Plane k R Q)
    (e : ∀ t, PlaneHom (X.restrict (f t) OrderHom.id) (W t)) :
    ∃ (Y : Plane k P Q) (F : PlaneHom X Y),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, Y.restrict (f t) OrderHom.id = W t ∧
        ∃ G : PlaneHom (X.restrict (f t) OrderHom.id) (W t),
          HEq (F.restrict (f t) OrderHom.id) G ∧ Nonempty (G ≅ e t) := by
  have := fun t ↦ (e t).isEquivalence_of_subsingleton
  have hG : X.AgreeOnPlanes f (fun _ ↦ OrderHom.id) W fun t ↦ (e t).inverse := by
    refine ⟨fun t t' a b h p q g a' b' h' p' q' g' e₁ e₂ e₃ e₄ ↦ ?_,
      fun t t' a b c h h₁ p q g a' b' c' h' h₁' p' q' g' e₁ e₂ e₃ e₄ e₅ ↦ ?_,
      fun t t' a p q g a' p' q' g' e₁ e₂ e₃ ↦ ?_,
      fun t t' a b h p q r g g₁ a' b' h' p' q' r' g' g₁' e₁ e₂ e₃ e₄ e₅ ↦ ?_,
      fun t t' a b h p a' b' h' p' e₁ e₂ e₃ ↦ ?_⟩
    all_goals
      obtain rfl : t = t' := hf _ _ _ _ e₁
      obtain rfl : a = a' := Subsingleton.elim _ _
    · obtain rfl : b = b' := Subsingleton.elim _ _
      cases e₃
      cases e₄
      exact ⟨rfl, HEq.rfl⟩
    · obtain rfl : b = b' := Subsingleton.elim _ _
      obtain rfl : c = c' := Subsingleton.elim _ _
      cases e₄
      cases e₅
      exact ⟨HEq.rfl, HEq.rfl⟩
    · cases e₂
      cases e₃
      exact ⟨HEq.rfl, HEq.rfl⟩
    · obtain rfl : b = b' := Subsingleton.elim _ _
      cases e₃
      cases e₄
      cases e₅
      exact ⟨HEq.rfl, HEq.rfl⟩
    · obtain rfl : b = b' := Subsingleton.elim _ _
      cases e₃
      exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨Y, F, hF, hYF⟩ := exists_pullback_boxes hG
  refine ⟨Y, F.inverse, fun p q g i j h ↦ inferInstance, fun t ↦ ⟨(hYF t).1, ?_⟩⟩
  have key : ∀ (Z : Plane k R Q) (K : PlaneHom Z (X.restrict (f t) OrderHom.id))
      [∀ p q g i j h, ((K.row p q g).app i j h).IsEquivalence], Z = W t →
      HEq K (e t).inverse →
      ∃ G : PlaneHom (X.restrict (f t) OrderHom.id) (W t),
        HEq K.inverse G ∧ Nonempty (G ≅ e t) := by
    intro Z K _ hZ hK
    subst hZ
    cases eq_of_heq hK
    exact ⟨_, HEq.rfl, ⟨(e t).inverseInverseIso⟩⟩
  have : ∀ p q g i j h, (((F.restrict (f t) OrderHom.id).row p q g).app i j h).IsEquivalence :=
    fun p q g i j h ↦ hF p q g (f t i) (f t j) ((f t).monotone h)
  rw [PlaneHom.inverse_restrict]
  exact key _ (F.restrict (f t) OrderHom.id) (hYF t).1 (hYF t).2

end Plane

end BraidedDualizability.BrTensModel

end
