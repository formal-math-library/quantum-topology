/-
Tests for pseudocolimits of categories.
-/
import Canon.Lemmas.Links2.PseudoColimit.Bicolimit
import Canon.Published2.PseudoColimit
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.PUnit

/-!
# Tests for pseudocolimits of categories

The cocartesian morphisms over a point and in the total category of a diagram; the universal
property of the pseudocolimit; and its values for a diagram of one category and for a diagram of
points. -/

namespace Published2.PseudoColimitSanity

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.Grothendieck

universe w v₁ v₂ u₁ u₂

/-- Value. Over the category with one morphism the cocartesian morphisms are the isomorphisms. -/
theorem cocartesian_star_iff {C : Type u₁} [Category.{v₁} C] {x y : C} (φ : x ⟶ y) :
    cocartesian (Functor.star C) φ ↔ IsIso φ := by
  constructor
  · intro h
    have : (Functor.star C).IsStronglyCocartesian ((Functor.star C).map φ) φ := h
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (Functor.star C)
      ((Functor.star C).map φ) φ
  · intro h
    have := IsHomLift.map (Functor.star C) φ
    exact Functor.IsStronglyCocartesian.of_isIso (Functor.star C) ((Functor.star C).map φ) φ

/-- Value. A morphism of the total category of a diagram, from `x` over `s` to `y` over `t`, is a
morphism `f : s ⟶ t` with a morphism from the image of `x` to `y`. It is cocartesian if and only if
the latter is an isomorphism. -/
theorem cocartesian_forget_iff {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}} {a b : ∫ F} (φ : a ⟶ b) :
    cocartesian (forget F) φ ↔ IsIso φ.fiber :=
  PseudoColimit.cocartesian_iff φ

section

variable {𝒮 : Type w} [Category.{w} 𝒮]

/-- Property. The pseudocolimit is the bicolimit of the diagram in the bicategory of categories:
each cocone of the diagram factors through it up to an isomorphism, and the natural transformations
between two such factorizations are the modifications between the cocones. -/
theorem isBicolimit (F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, w}) :
    Bicolimit.IsBicolimit (PseudoColimit.cocone F) :=
  PseudoColimit.isBicolimit_cocone F

/-- Value. The pseudocolimit of a diagram with one category `F pt` is this category. -/
theorem nonempty_equivalence_fibre (F : LocallyDiscrete (Discrete PUnit.{w + 1}) ⥤ᵖ Cat.{w, w}) :
    Nonempty (PseudoColimit F ≌ F.obj ⟨⟨⟨⟩⟩⟩) := by
  let ι := PseudoColimit.inclusion F ⟨⟨⟩⟩
  have : ι.IsEquivalence :=
    { faithful := ⟨fun {x y k l} h =>
        (PseudoColimit.existsUnique_vertical (PseudoColimit.vertical _ k) rfl).unique rfl h.symm⟩
      full := ⟨fun {x y} χ =>
        (PseudoColimit.existsUnique_vertical χ (Subsingleton.elim _ _)).exists⟩
      essSurj := ⟨fun a => ⟨a.fiber, ⟨Iso.refl _⟩⟩⟩ }
  have hW : cocartesian (forget F) ≤ MorphismProperty.isomorphisms _ := by
    intro a b φ hφ
    have : (forget F).IsStronglyCocartesian ((forget F).map φ) φ := hφ
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (forget F) ((forget F).map φ) φ
  have := Functor.IsLocalization.for_id _ hW
  exact ⟨(Localization.equivalenceFromModel (𝟭 _) (cocartesian (forget F))).trans
    ι.asEquivalence.symm⟩

/-- Value. The pseudocolimit of the diagram of points over `𝒮` is the groupoid that comes from `𝒮`
by inverting all morphisms. In the category of categories the colimit of the diagram has no
morphisms but identities. -/
theorem nonempty_equivalence_localization : Nonempty (PseudoColimit
    (Bicolimit.constant (LocallyDiscrete 𝒮) (Cat.of (Discrete PUnit.{w + 1}))) ≌
      (⊤ : MorphismProperty 𝒮).Localization) := by
  let F := Bicolimit.constant (LocallyDiscrete 𝒮) (Cat.of (Discrete PUnit.{w + 1}))
  have hsub (x y : Discrete PUnit.{w + 1}) (k l : x ⟶ y) : k = l := Subsingleton.elim k l
  have hiso (x y : Discrete PUnit.{w + 1}) (k : x ⟶ y) : IsIso k := inferInstance
  have : (forget F).IsEquivalence :=
    { faithful := ⟨fun {a b φ ψ} h => Hom.ext φ ψ h (hsub _ _ _ _)⟩
      full := ⟨fun {a b} f => ⟨⟨f, eqToHom (Subsingleton.elim (α := Discrete PUnit) _ _)⟩, rfl⟩⟩
      essSurj := ⟨fun s => ⟨⟨s, ⟨⟨⟩⟩⟩, ⟨Iso.refl _⟩⟩⟩ }
  have hW {a b : ∫ F} (φ : a ⟶ b) : cocartesian (forget F) φ :=
    (cocartesian_forget_iff φ).2 (hiso _ _ _)
  let Q := (⊤ : MorphismProperty 𝒮).Q
  have : (forget F ⋙ Q).IsLocalization (cocartesian (forget F)) :=
    Functor.IsLocalization.of_equivalence_source Q ⊤ _ _ (forget F).asEquivalence.symm
      (fun _ _ f _ => MorphismProperty.le_isoClosure _ _ (hW _))
      (fun _ _ f _ => (⊤ : MorphismProperty 𝒮).Q_inverts _ trivial)
      (Functor.isoWhiskerRight (forget F).asEquivalence.counitIso Q)
  exact ⟨Localization.equivalenceFromModel (forget F ⋙ Q) (cocartesian (forget F))⟩

end

end Published2.PseudoColimitSanity
