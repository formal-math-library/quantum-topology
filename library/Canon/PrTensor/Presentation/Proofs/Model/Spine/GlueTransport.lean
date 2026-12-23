import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueObjects

/-!
# Renaming points

Restriction of morphisms and icons along equal maps, and along bijective renamings of the points,
loses nothing; the statements here carry data across such equalities.
-/

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B B' : Collage k P}
  {F G : CollageHom B B'}

/-- Icons are not lost by restricting along a map equal to the identity. -/
theorem bijective_restrict_of_eq_id {g : P →o P} (hg : g = OrderHom.id) :
    Function.Bijective (fun F : CollageHom B B' ↦ F.restrict g) ∧
      ∀ F G : CollageHom B B', Function.Bijective fun η : F ⟶ G ↦ (restrictFunctor g).map η := by
  subst hg
  exact ⟨Function.bijective_id, fun _ _ ↦ Function.bijective_id⟩

section Congr

variable {p q : Q →o P} (hpq : p = q)

include hpq

/-- Equal maps give corresponding icons between restrictions. -/
theorem exists_icon_of_eq (η : F.restrict p ⟶ G.restrict p) :
    ∃ θ : F.restrict q ⟶ G.restrict q, HEq θ η := by
  subst hpq
  exact ⟨η, HEq.rfl⟩

/-- Restrictions of an icon along equal maps are heterogeneously equal. -/
theorem heq_restrict_map (η : F ⟶ G) :
    HEq ((restrictFunctor p).map η) ((restrictFunctor q).map η) := by
  subst hpq
  rfl

/-- Equal icons between restrictions along equal maps agree componentwise. -/
theorem heq_app {η : F.restrict p ⟶ G.restrict p} {θ : F.restrict q ⟶ G.restrict q} (h : HEq η θ)
    (i j : Q) (hij : i ≤ j) : HEq (η.app i j hij) (θ.app i j hij) := by
  subst hpq
  cases h
  rfl

/-- Icons between heterogeneously equal morphisms of restrictions along equal maps are
heterogeneously equal as soon as their components are. -/
theorem heq_of_app {F₁ G₁ : CollageHom (B.restrict p) (B'.restrict p)}
    {F₂ G₂ : CollageHom (B.restrict q) (B'.restrict q)} (hF : HEq F₁ F₂) (hG : HEq G₁ G₂)
    {η : F₁ ⟶ G₁} {θ : F₂ ⟶ G₂} (happ : ∀ i j h, HEq (η.app i j h) (θ.app i j h)) : HEq η θ := by
  subst hpq
  cases hF
  cases hG
  exact heq_of_eq (Icon.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (happ i j h)))

/-- Transport of an isomorphism of restricted morphisms along an equality of maps. -/
theorem exists_iso_of_eq {t₁ : CollageHom (B.restrict p) (B'.restrict p)}
    {t₂ : CollageHom (B.restrict q) (B'.restrict q)} (ht : HEq t₁ t₂) (v : F.restrict p ≅ t₁) :
    ∃ v' : F.restrict q ≅ t₂, HEq v'.hom v.hom := by
  subst hpq
  cases ht
  exact ⟨v, HEq.rfl⟩

/-- Transport of a morphism between restrictions along an equality of maps. -/
theorem exists_hom_of_eq (t : CollageHom (B.restrict p) (B'.restrict p)) :
    ∃ t' : CollageHom (B.restrict q) (B'.restrict q), HEq t' t := by
  subst hpq
  exact ⟨t, HEq.rfl⟩

end Congr

variable {e : Q →o P} {d : P →o Q} (hed : e.comp d = OrderHom.id) (hde : d.comp e = OrderHom.id)

include hed hde

/-- Every morphism between restrictions along a renaming is a restriction. -/
theorem surjective_restrict :
    Function.Surjective (fun F : CollageHom B B' ↦ F.restrict e) := fun F' ↦ by
  have h₁ : Function.Injective (fun F : CollageHom (B.restrict e) (B'.restrict e) ↦ F.restrict d) :=
    fun F G h ↦ (bijective_restrict_of_eq_id hde).1.1 (congrArg (fun K ↦ K.restrict e) h)
  obtain ⟨F, hF⟩ := (bijective_restrict_of_eq_id (B := B) (B' := B') hed).1.2 (F'.restrict d)
  exact ⟨F, h₁ hF⟩

/-- Icons between morphisms correspond to icons between their restrictions along a renaming. -/
theorem bijective_restrict_map :
    Function.Bijective fun η : F ⟶ G ↦ (restrictFunctor e).map η := by
  refine ⟨fun η θ h ↦ ((bijective_restrict_of_eq_id hed).2 F G).1
    (congrArg (fun ζ ↦ (restrictFunctor d).map ζ) h), fun η' ↦ ?_⟩
  obtain ⟨η, hη⟩ := ((bijective_restrict_of_eq_id hed).2 F G).2 ((restrictFunctor d).map η')
  refine ⟨η, ?_⟩
  have h₁ : Function.Injective fun ζ : F.restrict e ⟶ G.restrict e ↦ (restrictFunctor d).map ζ :=
    fun ζ ζ' h ↦ ((bijective_restrict_of_eq_id hde).2 _ _).1
      (congrArg (fun κ ↦ (restrictFunctor e).map κ) h)
  exact h₁ hη

end BraidedDualizability.TensModel.CollageHom

end
