import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridTransport
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge

/-!
# Lifting isomorphisms of restrictions of strings of grids

Isomorphisms of the restrictions of a string of grids to families of boxes, agreeing where these
overlap, lift to an isomorphism of strings with exactly the prescribed restrictions: every edge is
lifted on its own and the string is transported along the lifts.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.AgreeOnBoxes`: agreement on overlaps, edge by edge.

## Main results

* `BraidedDualizability.BrTensModel.GridString.exists_lift_boxes`: isomorphisms of restrictions
  lift.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
  {ι : Type} {P' Q' : ι → Type} [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)]

/-- An isomorphism followed by an equal morphism, inverted, is an identity. -/
private theorem inv_comp_of_heq {C : Type*} [Category C] {a b b' : C} (p : a ≅ b) (r : a ⟶ b')
    (hb : b = b') (h : HEq p.hom r) : p.inv ≫ r = eqToHom hb := by
  subst hb
  rw [← eq_of_heq h, Iso.inv_hom_id, eqToHom_refl]

namespace GridString

variable {V : R → GridData k m P Q} (x : GridString V) (f : ∀ t, P' t →o P)
  (e : ∀ t, Q' t →o Q)
  (w : ∀ t, GridString fun β ↦ (V β).pullback (ColourMap.id m) (f t) (e t))
  (φ : ∀ t, x.pullback (ColourMap.id m) (f t) (e t) OrderHom.id ≅ w t)

/-- Isomorphisms of restrictions of a string to families of boxes agree on overlaps at every
edge. -/
def AgreeOnBoxes : Prop :=
  ∀ {β γ : R} (h : β ≤ γ),
    (x.map h).AgreeOnBoxes f e (fun t ↦ (w t).map h) fun t ↦ appIso (φ t) h

/-- Isomorphisms of restrictions of a string to families of boxes agreeing on overlaps lift to
the string. -/
theorem exists_lift_boxes (hφ : x.AgreeOnBoxes f e w φ) :
    ∃ (x' : GridString V) (v : x ≅ x'), ∀ t,
      x'.pullback (ColourMap.id m) (f t) (e t) OrderHom.id = w t ∧
        HEq ((pullbackFunctor (ColourMap.id m) (f t) (e t) OrderHom.id).map v.hom) (φ t).hom := by
  choose M q hq using fun (β γ : R) (h : β ≤ γ) ↦
    (x.map h).exists_lift_boxes f e (fun t ↦ (w t).map h) (fun t ↦ appIso (φ t) h) (hφ h)
  refine ⟨x.transport (fun {β γ} h ↦ M β γ h) fun {β γ} h ↦ q β γ h, x.transportIso _ _,
    fun t ↦ ?_⟩
  have E : (x.transport (fun {β γ} h ↦ M β γ h) fun {β γ} h ↦ q β γ h).pullback
      (ColourMap.id m) (f t) (e t) OrderHom.id = w t :=
    eq_of_app (fun {β γ} h ↦ (hq β γ h t).1)
      ((pullbackFunctor (ColourMap.id m) (f t) (e t) OrderHom.id).map
        (x.transportIso (fun {β γ} h ↦ M β γ h) fun {β γ} h ↦ q β γ h).inv ≫ (φ t).hom)
      fun {β γ} h ↦ inv_comp_of_heq
        (appIso ((pullbackFunctor (ColourMap.id m) (f t) (e t) OrderHom.id).mapIso
          (x.transportIso (fun {β γ} h ↦ M β γ h) fun {β γ} h ↦ q β γ h)) h) _
        (hq β γ h t).1 (hq β γ h t).2
  refine ⟨E, ?_⟩
  have key : ∀ (z : GridString fun β ↦ (V β).pullback (ColourMap.id m) (f t) (e t))
      (ψ : x.pullback (ColourMap.id m) (f t) (e t) OrderHom.id ⟶ z), z = w t →
      (∀ {β γ : R} (h : β ≤ γ), HEq (ψ.app h) ((φ t).hom.app h)) → HEq ψ (φ t).hom := by
    rintro z ψ rfl hψ
    exact heq_of_eq (hom_ext fun h ↦ eq_of_heq (hψ h))
  exact key _ _ E fun {β γ} h ↦ (hq β γ h t).2

end GridString

end BraidedDualizability.BrTensModel

end
