import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareComp
import Canon.Other.Proofs.TQFT.CornerBordism.SymmetricMonoidalData

/-!
# The structure squares of disjoint union are natural

The associator, unitor and braiding squares of the disjoint union of bordisms are natural in
bordisms with corners and respect composition of bordisms: the fields `_natural` and `_comp` of
`Canon.SymmetricMonoidalBicategoryData.IsTransformation`.
-/

open CategoryTheory Bicategory
open Filter

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ}

section

open scoped _root_.Manifold ContDiff

namespace CornerBordism

variable {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- A bordism with corners equivalent to another moved along diffeomorphisms of the bottom and
of the top gives a commuting square of classes. -/
theorem homMk_comp_eq {W₀ W₀' : Bordism X Y} {M : CornerBordism W W'} {N : CornerBordism W₀ W₀'}
    {A : Bordism.Iso W W₀} {B : Bordism.Iso W' W₀'}
    (h : IsEquivalent M ((N.precomp A).postcomp B.symm)) :
    homMk M ≫ B.toCategoryIso.hom = A.toCategoryIso.hom ≫ homMk N := by
  rw [homMk_sound h, ← Bordism.Iso.homMk_comp_hom, ← Bordism.Iso.hom_comp_homMk, Category.assoc,
    Category.assoc, show B.symm.toCategoryIso.hom ≫ B.toCategoryIso.hom = 𝟙 _ from
      B.toCategoryIso.inv_hom_id, Category.comp_id]

end CornerBordism

namespace BordismBicategory

open SymmetricMonoidalBicategoryData CornerBordism Bordism.Iso

variable {A A' A'' B B' B'' : BordismBicategory d}

/-- A square of a diffeomorphism after an identification of its top is the composite of two
squares followed by an identification of the bottom, if the diffeomorphisms agree pointwise. -/
theorem squareIso_comp_law {α : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hα : IsOrientationPreserving A.manifold.orientation B.manifold.orientation α}
    {β : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hβ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation β}
    {γ : A''.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B''.manifold.carrier}
    {hγ : IsOrientationPreserving A''.manifold.orientation B''.manifold.orientation γ}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''} {f₁ : A ⟶ A''} {g₁ : B ⟶ B''}
    {Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g)}
    {Ψ : Bordism.Iso (Bordism.postcomp f' γ hγ) (Bordism.precomp β hβ g')}
    {Φ₁ : Bordism.Iso (Bordism.postcomp f₁ γ hγ) (Bordism.precomp α hα g₁)}
    {e₁ : f ≫ f' ≅ f₁} {e₂ : g ≫ g' ≅ g₁} (u : Bordism.Iso f₁ (Bordism.comp f f'))
    (v : Bordism.Iso g₁ (Bordism.comp g g')) (he₁ : e₁.inv = u.toCategoryIso.hom)
    (he₂ : e₂.inv = v.toCategoryIso.hom)
    (h : ∀ w, (glueSquare Φ Ψ).toDiffeomorph (u.toDiffeomorph w) =
      v.toDiffeomorph (Φ₁.toDiffeomorph w)) :
    whiskerRightIso e₁ (cylinderHom γ hγ) ≪≫ squareIso Φ₁ =
      BicatSquare.comp (u := cylinderHom α hα) (v := cylinderHom β hβ) (w := cylinderHom γ hγ)
          (squareIso Φ) (squareIso Ψ) ≪≫ whiskerLeftIso (cylinderHom α hα) e₂ := by
  refine CategoryTheory.Iso.ext ?_
  rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_hom, bicatSquare_comp,
    ← CategoryTheory.Iso.eq_inv_comp, ← Category.assoc, ← CategoryTheory.Iso.comp_inv_eq]
  change (squareIso Φ₁).hom ≫ hcompHom (𝟙 (Bordism.cylinder α hα)) e₂.inv =
    hcompHom e₁.inv (𝟙 (Bordism.cylinder γ hγ)) ≫ (squareIso (glueSquare Φ Ψ)).hom
  rw [he₁, he₂]
  exact (squareIso_natural_iso Φ₁ (glueSquare Φ Ψ) u v h).symm

/-- The law for a square whose bottom needs no identification. -/
theorem squareIso_comp_law_right {α : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hα : IsOrientationPreserving A.manifold.orientation B.manifold.orientation α}
    {β : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hβ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation β}
    {γ : A''.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B''.manifold.carrier}
    {hγ : IsOrientationPreserving A''.manifold.orientation B''.manifold.orientation γ}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''} {f₁ : A ⟶ A''}
    {Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g)}
    {Ψ : Bordism.Iso (Bordism.postcomp f' γ hγ) (Bordism.precomp β hβ g')}
    {Φ₁ : Bordism.Iso (Bordism.postcomp f₁ γ hγ) (Bordism.precomp α hα (Bordism.comp g g'))}
    {e₁ : f ≫ f' ≅ f₁} (u : Bordism.Iso f₁ (Bordism.comp f f'))
    (he₁ : e₁.inv = u.toCategoryIso.hom)
    (h : ∀ w, (glueSquare Φ Ψ).toDiffeomorph (u.toDiffeomorph w) = Φ₁.toDiffeomorph w) :
    whiskerRightIso e₁ (cylinderHom γ hγ) ≪≫ squareIso Φ₁ =
      BicatSquare.comp (u := cylinderHom α hα) (v := cylinderHom β hβ) (w := cylinderHom γ hγ)
          (squareIso Φ) (squareIso Ψ) := by
  refine (squareIso_comp_law (e₂ := CategoryTheory.Iso.refl _) u
    (Bordism.Iso.refl (Bordism.comp g g')) he₁ rfl h).trans (CategoryTheory.Iso.ext ?_)
  rw [CategoryTheory.Iso.trans_hom, whiskerLeftIso_hom, CategoryTheory.Iso.refl_hom,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- The law for a square whose top needs no identification. -/
theorem squareIso_comp_law_left {α : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hα : IsOrientationPreserving A.manifold.orientation B.manifold.orientation α}
    {β : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hβ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation β}
    {γ : A''.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B''.manifold.carrier}
    {hγ : IsOrientationPreserving A''.manifold.orientation B''.manifold.orientation γ}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''} {g₁ : B ⟶ B''}
    {Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g)}
    {Ψ : Bordism.Iso (Bordism.postcomp f' γ hγ) (Bordism.precomp β hβ g')}
    {Φ₁ : Bordism.Iso (Bordism.postcomp (Bordism.comp f f') γ hγ) (Bordism.precomp α hα g₁)}
    {e₂ : g ≫ g' ≅ g₁} (v : Bordism.Iso g₁ (Bordism.comp g g'))
    (he₂ : e₂.inv = v.toCategoryIso.hom)
    (h : ∀ w, (glueSquare Φ Ψ).toDiffeomorph w = v.toDiffeomorph (Φ₁.toDiffeomorph w)) :
    squareIso Φ₁ =
      BicatSquare.comp (u := cylinderHom α hα) (v := cylinderHom β hβ) (w := cylinderHom γ hγ)
          (squareIso Φ) (squareIso Ψ) ≪≫ whiskerLeftIso (cylinderHom α hα) e₂ := by
  refine Eq.trans (CategoryTheory.Iso.ext ?_) (squareIso_comp_law
    (e₁ := CategoryTheory.Iso.refl _) (Bordism.Iso.refl (Bordism.comp f f')) v rfl he₂ h)
  rw [CategoryTheory.Iso.trans_hom, whiskerRightIso_hom, CategoryTheory.Iso.refl_hom,
    Bicategory.id_whiskerRight]
  exact (Category.id_comp _).symm

/-- The class of two diffeomorphisms side by side followed by a third. -/
theorem sumHom_comp_hom {X Y X' Y' : ClosedOrientedManifold d} {W W' : Bordism X Y}
    {V V' : Bordism X' Y'} {U : Bordism (X.disjointUnion X') (Y.disjointUnion Y')}
    (φ : Bordism.Iso W W') (ψ : Bordism.Iso V V') (χ : Bordism.Iso (W'.sum V') U) :
    sumHom φ.toCategoryIso.hom ψ.toCategoryIso.hom ≫ χ.toCategoryIso.hom =
      ((φ.sum ψ).trans χ).toCategoryIso.hom := by
  rw [toCategoryIso_trans, sumHom_toCategoryIso]

end BordismBicategory

end

namespace BordismBicategory

open SymmetricMonoidalBicategoryData CornerBordism Bordism.Iso

/-- The associator squares are natural in bordisms with corners. -/
theorem associatorNat_natural {a a' b b' c c' : BordismBicategory d} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (η : f ⟶ f₁) (θ : g ⟶ g₁) (ζ : h ⟶ h₁) :
    (tensorHom₂ (tensorHom₂ η θ) ζ) ▷ (associator a' b' c').hom ≫ (associatorNat f₁ g₁ h₁).hom =
      (associatorNat f g h).hom ≫ (associator a b c).hom ◁ (tensorHom₂ η (tensorHom₂ θ ζ)) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  obtain ⟨P, rfl⟩ := homMk_surjective ζ
  exact squareIso_natural _ _ ((M.sum N).sum P) (M.sum (N.sum P))
    (homMk_comp_eq (isEquivalentVia_sum_assoc M N P _ _).isEquivalent)

/-- The exchange squares are natural in bordisms with corners. -/
theorem braidingNat_natural {a a' b b' : BordismBicategory d} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁) :
    (tensorHom₂ η θ) ▷ braiding a' b' ≫ (braidingNat f₁ g₁).hom =
      (braidingNat f g).hom ≫ braiding a b ◁ (tensorHom₂ θ η) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  exact squareIso_natural _ _ (M.sum N) (N.sum M)
    (homMk_comp_eq (isEquivalentVia_sum_comm M N _ _).isEquivalent)

/-- The left unitor squares are natural in bordisms with corners. -/
theorem leftUnitorNat_natural {a a' : BordismBicategory d} {f f₁ : a ⟶ a'} (η : f ⟶ f₁) :
    (tensorHom₂ (𝟙 (𝟙 unit)) η) ▷ (leftUnitor a').hom ≫ (leftUnitorNat f₁).hom =
      (leftUnitorNat f).hom ≫ (leftUnitor a).hom ◁ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  have : IsEmpty (CornerBordism.refl (Bord.emptyCylinder d)).carrier :=
    inferInstanceAs (IsEmpty ((Bord.emptyCylinder d).carrier × Set.Icc (0 : ℝ) 1))
  exact squareIso_natural _ _ ((CornerBordism.refl (Bord.emptyCylinder d)).sum M) M
    (homMk_comp_eq (isEquivalentVia_sum_emptyLeft (CornerBordism.refl (Bord.emptyCylinder d)) M
      _ _).isEquivalent)

/-- The right unitor squares are natural in bordisms with corners. -/
theorem rightUnitorNat_natural {a a' : BordismBicategory d} {f f₁ : a ⟶ a'} (η : f ⟶ f₁) :
    η ▷ (rightUnitor a').hom ≫ (rightUnitorNat f₁).hom =
      (rightUnitorNat f).hom ≫ (rightUnitor a).hom ◁ (tensorHom₂ η (𝟙 (𝟙 unit))) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  have : IsEmpty (CornerBordism.refl (Bord.emptyCylinder d)).carrier :=
    inferInstanceAs (IsEmpty ((Bord.emptyCylinder d).carrier × Set.Icc (0 : ℝ) 1))
  exact squareIso_natural _ _ M (M.sum (CornerBordism.refl (Bord.emptyCylinder d)))
    (homMk_comp_eq (isEquivalentVia_sum_empty_symm M (CornerBordism.refl (Bord.emptyCylinder d))
      _ _).isEquivalent)

/-- The associator square of composites is the composite of the squares. -/
theorem associatorNat_comp {a a' a'' b b' b'' c c' c'' : BordismBicategory d} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c'') :
    whiskerRightIso (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (CategoryTheory.Iso.refl _)) _ ≪≫
        associatorNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.comp (associatorNat f g h) (associatorNat f' g' h') ≪≫
        whiskerLeftIso _ (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (CategoryTheory.Iso.refl _) (tensorComp g h g' h')) := by
  refine squareIso_comp_law
    (((sumCompSum f f' g g').sum (Bordism.Iso.refl (Bordism.comp h h'))).trans
      (sumCompSum (Bordism.sum f g) (Bordism.sum f' g') h h'))
    (((Bordism.Iso.refl (Bordism.comp f f')).sum (sumCompSum g g' h h')).trans
      (sumCompSum f f' (Bordism.sum g h) (Bordism.sum g' h'))) ?_ ?_ ?_
  · exact sumHom_comp_hom _ _ _
  · exact sumHom_comp_hom _ _ _
  · rintro ((z | z) | z)
    · rcases (Bordism.gluing f f').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rcases (Bordism.gluing g g').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rcases (Bordism.gluing h h').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

/-- The exchange square of composites is the composite of the squares. -/
theorem braidingNat_comp {a a' a'' b b' b'' : BordismBicategory d} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    whiskerRightIso (tensorComp f g f' g') _ ≪≫ braidingNat (f ≫ f') (g ≫ g') =
      BicatSquare.comp (braidingNat f g) (braidingNat f' g') ≪≫
        whiskerLeftIso _ (tensorComp g f g' f') := by
  refine squareIso_comp_law (sumCompSum f f' g g') (sumCompSum g g' f f') rfl rfl ?_
  rintro (z | z)
  · rcases (Bordism.gluing f f').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  · rcases (Bordism.gluing g g').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

/-- The left unitor square of a composite is the composite of the squares. -/
theorem leftUnitorNat_comp {a a' a'' : BordismBicategory d} (f : a ⟶ a') (f' : a' ⟶ a'') :
    whiskerRightIso (compTensorLeft unit f f') _ ≪≫ leftUnitorNat (f ≫ f') =
      BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f') := by
  refine squareIso_comp_law_right
    (((leftUnit (Bord.emptyCylinder d)).symm.sum (Bordism.Iso.refl (Bordism.comp f f'))).trans
      (sumCompSum (Bord.emptyCylinder d) (Bord.emptyCylinder d) f f')) ?_ ?_
  · exact sumHom_comp_hom _ _ _
  · rintro (z | z)
    · exact isEmptyElim (α := (Bord.emptyCylinder d).carrier) z
    · rcases (Bordism.gluing f f').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

/-- The right unitor square of a composite is the composite of the squares. -/
theorem rightUnitorNat_comp {a a' a'' : BordismBicategory d} (f : a ⟶ a') (f' : a' ⟶ a'') :
    rightUnitorNat (f ≫ f') =
      BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f') ≪≫
        whiskerLeftIso _ (compTensorRight f f' unit) := by
  refine squareIso_comp_law_left
    (((Bordism.Iso.refl (Bordism.comp f f')).sum (leftUnit (Bord.emptyCylinder d)).symm).trans
      (sumCompSum f f' (Bord.emptyCylinder d) (Bord.emptyCylinder d))) ?_ ?_
  · exact sumHom_comp_hom _ _ _
  · intro z
    rcases (Bordism.gluing f f').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

end BordismBicategory

end Canon

end
