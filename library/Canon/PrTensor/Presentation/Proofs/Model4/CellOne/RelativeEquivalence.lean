import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftBoxes
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomUnitors

/-!
# Equivalences of planes that are identities on vertices

Two equivalences out of one plane which are identities over some vertices of the first preorder
give an equivalence between their targets which is exactly the identity over these vertices.

## Main results

* `BraidedDualizability.BrTensModel.PlaneHom.exists_relative_equivalence`.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

namespace PlaneHom

/-- Over planes equal to one plane the composite of the inverse of an identity with an identity is
isomorphic to the identity. -/
theorem exists_iso_id {W Z A B : Plane k R Q} (hZ : Z = W) (hA : A = W) (hB : B = W)
    (H : PlaneHom Z A) (G : PlaneHom Z B)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence]
    (hH : HEq H (PlaneHom.id W)) (hG : HEq G (PlaneHom.id W)) :
    ∃ K : PlaneHom A B, HEq K (PlaneHom.id W) ∧ Nonempty (H.inverse.comp G ≅ K) := by
  subst hZ hA hB
  cases hH
  cases hG
  exact ⟨PlaneHom.id _, HEq.rfl, ⟨(PlaneHom.id _).inverseComp⟩⟩

/-- Restriction of a morphism built from an inverse is built from the inverse of the restriction. -/
theorem inverse_comp_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z A B : Plane k P Q}
    (H : PlaneHom Z A) (G : PlaneHom Z B)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence] (f : P' →o P) (e : Q' →o Q)
    [∀ p q g i j h, (((H.restrict f e).row p q g).app i j h).IsEquivalence] :
    (H.inverse.comp G).restrict f e = (H.restrict f e).inverse.comp (G.restrict f e) := by
  have hi : H.inverse.restrict f e = (H.restrict f e).inverse := rfl
  have hc : ∀ F : PlaneHom A Z,
      (F.comp G).restrict f e = (F.restrict f e).comp (G.restrict f e) := fun _ ↦ rfl
  rw [hc, hi]

/-- Two equivalences out of a plane which are identities over distinct vertices of the first
preorder give an equivalence between their targets which is the identity over these vertices. -/
theorem exists_relative_equivalence {Z A B : Plane k P Q} (H : PlaneHom Z A) (G : PlaneHom Z B)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence]
    [∀ p q g i j h, ((G.row p q g).app i j h).IsEquivalence] [Subsingleton R] {ι : Type}
    (f : ι → (R →o P)) (hf : ∀ t t' a a', f t a = f t' a' → t = t') (W : ι → Plane k R Q)
    (hZ : ∀ t, Z.restrict (f t) OrderHom.id = W t) (hA : ∀ t, A.restrict (f t) OrderHom.id = W t)
    (hB : ∀ t, B.restrict (f t) OrderHom.id = W t)
    (hH : ∀ t, HEq (H.restrict (f t) OrderHom.id) (PlaneHom.id (W t)))
    (hG : ∀ t, HEq (G.restrict (f t) OrderHom.id) (PlaneHom.id (W t))) :
    ∃ F : PlaneHom A B, (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, HEq (F.restrict (f t) OrderHom.id) (PlaneHom.id (W t)) := by
  have (t : ι) (p q : Q) (g : p ≤ q) (i j : R) (h : i ≤ j) :
      (((H.restrict (f t) OrderHom.id).row p q g).app i j h).IsEquivalence :=
    inferInstanceAs ((H.row p q g).app (f t i) (f t j) ((f t).monotone h)).IsEquivalence
  have key (t : ι) : ∃ K : PlaneHom (A.restrict (f t) OrderHom.id) (B.restrict (f t) OrderHom.id),
      HEq K (PlaneHom.id (W t)) ∧
        Nonempty ((H.inverse.comp G).restrict (f t) OrderHom.id ≅ K) := by
    rw [inverse_comp_restrict]
    exact exists_iso_id (hZ t) (hA t) (hB t) _ _ (hH t) (hG t)
  choose K hK φ using key
  let F₀ := H.inverse.comp G
  have hφ : F₀.AgreeOnBoxes f (fun _ ↦ OrderHom.id) K fun t ↦ (φ t).some := by
    intro t t' a b h p q g a' b' h' p' q' g' ha hb hp hq
    obtain rfl := hf t t' a a' ha
    obtain rfl : a = a' := Subsingleton.elim _ _
    obtain rfl : b = b' := Subsingleton.elim _ _
    obtain rfl : p = p' := hp
    obtain rfl : q = q' := hq
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨F, v, hF⟩ := F₀.exists_lift_boxes f (fun _ ↦ OrderHom.id) K _ hφ
  refine ⟨F, fun p q g i j h ↦ ?_, fun t ↦ (heq_of_eq (hF t).1).trans (hK t)⟩
  have : (F₀.box g h).IsEquivalence :=
    inferInstanceAs (((H.row p q g).app i j h).inv ⋙ (G.row p q g).app i j h).IsEquivalence
  exact Functor.isEquivalence_of_iso (boxIso v g h)

end PlaneHom

end BraidedDualizability.BrTensModel

end
