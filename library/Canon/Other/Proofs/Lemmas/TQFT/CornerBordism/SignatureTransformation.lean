import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureStructuralCells
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Transformation

/-!
# The structure squares with signatures are natural

The associator, unitor and braiding squares of the disjoint union with signatures are natural in
three-manifolds with integers on their components. Their laws on identities and composites are
those of bordisms with corners, as every 2-morphism in them is structural.
-/

open CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon

namespace SignatureBordismBicategory

open SymmetricMonoidalBicategoryData SignatureBordism SignatureCornerBordism

/-- The square is the class with signature zero of one diffeomorphism. -/
theorem associatorNat_eq {a a' b b' c c' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    associatorNat f g h = isoOfDiffeomorph _
      (matchesLagrangians_squareDiffeo (carriesLagrangian_sumAssoc f g h
    (isOrientationPreserving_associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a' b' c'))) := by
  change associatorSquare f g h = _
  rw [associatorSquare]
  exact zeroIso_eq _ _ (Bordism.Iso.squareIso_eq _).symm

/-- The square is the class with signature zero of one diffeomorphism. -/
theorem leftUnitorNat_eq {a a' : SignatureBordismBicategory} (f : a ⟶ a') :
    leftUnitorNat f = isoOfDiffeomorph _
      (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmptyLeft f
    (𝟙 emptyObj) (isOrientationPreserving_leftUnitorDiffeomorph a)
    (isOrientationPreserving_leftUnitorDiffeomorph a'))) := by
  change leftUnitorSquare f = _
  rw [leftUnitorSquare]
  exact zeroIso_eq _ _ (Bordism.Iso.squareIso_eq _).symm

/-- The square is the class with signature zero of one diffeomorphism. -/
theorem rightUnitorNat_eq {a a' : SignatureBordismBicategory} (f : a ⟶ a') :
    rightUnitorNat f = isoOfDiffeomorph _
      (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmpty f
    (𝟙 emptyObj) (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))).invertSquare) := by
  change rightUnitorSquare f = _
  rw [rightUnitorSquare]
  exact zeroIso_eq _ _ (Bordism.Iso.squareIso_eq _).symm

/-- The square is the class with signature zero of one diffeomorphism. -/
theorem braidingNat_eq {a a' b b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    braidingNat f g = isoOfDiffeomorph _
      (matchesLagrangians_squareDiffeo (carriesLagrangian_sumComm f g
    (isOrientationPreserving_exchangeDiffeomorph a b)
    (isOrientationPreserving_exchangeDiffeomorph a' b'))) := by
  change exchangeSquare f g = _
  rw [exchangeSquare]
  exact zeroIso_eq _ _ (Bordism.Iso.squareIso_eq _).symm

/-- The associator squares are natural. -/
theorem associatorNat_natural {a a' b b' c c' : SignatureBordismBicategory} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (η : f ⟶ f₁) (θ : g ⟶ g₁) (ζ : h ⟶ h₁) :
    (tensorHom₂ (tensorHom₂ η θ) ζ) ▷ (associator a' b' c').hom ≫ (associatorNat f₁ g₁ h₁).hom =
      (associatorNat f g h).hom ≫ (associator a b c).hom ◁ (tensorHom₂ η (tensorHom₂ θ ζ)) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  obtain ⟨P, rfl⟩ := homMk_surjective ζ
  rw [associatorNat_eq f₁ g₁ h₁, associatorNat_eq f g h]
  refine (homMk_comp_hom _ (matchesLagrangians_squareDiffeo (carriesLagrangian_sumAssoc f₁ g₁ h₁
    (isOrientationPreserving_associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a' b' c')))).trans (Eq.trans ?_
      (hom_comp_homMk (matchesLagrangians_squareDiffeo (carriesLagrangian_sumAssoc f g h
        (isOrientationPreserving_associatorDiffeomorph a b c)
        (isOrientationPreserving_associatorDiffeomorph a' b' c'))) _).symm)
  refine homMk_eq_iff.2 (squareDiffeo_natural _ _ ((M.sum N).sum P) (M.sum (N.sum P))
    (CornerBordism.isEquivalentVia_sum_assoc M.bordism N.bordism P.bordism _ _) fun c ↦ ?_)
  obtain ⟨(p | p) | p, rfl⟩ := ConnectedComponents.surjective_coe c <;> rfl

/-- The exchange squares are natural. -/
theorem braidingNat_natural {a a' b b' : SignatureBordismBicategory} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁) :
    (tensorHom₂ η θ) ▷ braiding a' b' ≫ (braidingNat f₁ g₁).hom =
      (braidingNat f g).hom ≫ braiding a b ◁ (tensorHom₂ θ η) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  rw [braidingNat_eq f₁ g₁, braidingNat_eq f g]
  refine (homMk_comp_hom _ (matchesLagrangians_squareDiffeo (carriesLagrangian_sumComm f₁ g₁
    (isOrientationPreserving_exchangeDiffeomorph a b)
    (isOrientationPreserving_exchangeDiffeomorph a' b')))).trans (Eq.trans ?_
      (hom_comp_homMk (matchesLagrangians_squareDiffeo (carriesLagrangian_sumComm f g
        (isOrientationPreserving_exchangeDiffeomorph a b)
        (isOrientationPreserving_exchangeDiffeomorph a' b'))) _).symm)
  refine homMk_eq_iff.2 (squareDiffeo_natural _ _ (M.sum N) (N.sum M)
    (CornerBordism.isEquivalentVia_sum_comm M.bordism N.bordism _ _) fun c ↦ ?_)
  obtain ⟨p | p, rfl⟩ := ConnectedComponents.surjective_coe c <;> rfl

instance : IsEmpty (idCylinder (𝟙 emptyObj : emptyObj ⟶ emptyObj)).bordism.carrier :=
  inferInstanceAs (IsEmpty ((𝟙 emptyObj : emptyObj ⟶ emptyObj).bordism.carrier × Set.Icc (0 : ℝ) 1))

/-- The left unitor squares are natural. -/
theorem leftUnitorNat_natural {a a' : SignatureBordismBicategory} {f f₁ : a ⟶ a'} (η : f ⟶ f₁) :
    (tensorHom₂ (𝟙 (𝟙 unit)) η) ▷ (leftUnitor a').hom ≫ (leftUnitorNat f₁).hom =
      (leftUnitorNat f).hom ≫ (leftUnitor a).hom ◁ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  let E := idCylinder (𝟙 emptyObj : emptyObj ⟶ emptyObj)
  rw [leftUnitorNat_eq f₁, leftUnitorNat_eq f]
  refine (homMk_comp_hom _ (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmptyLeft f₁
    (𝟙 emptyObj) (isOrientationPreserving_leftUnitorDiffeomorph a)
    (isOrientationPreserving_leftUnitorDiffeomorph a')))).trans (Eq.trans ?_
      (hom_comp_homMk (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmptyLeft f
        (𝟙 emptyObj) (isOrientationPreserving_leftUnitorDiffeomorph a)
        (isOrientationPreserving_leftUnitorDiffeomorph a'))) _).symm)
  refine homMk_eq_iff.2 (squareDiffeo_natural _ _ (E.sum M) M
    (CornerBordism.isEquivalentVia_sum_emptyLeft E.bordism M.bordism _ _) fun c ↦ ?_)
  obtain ⟨p | p, rfl⟩ := ConnectedComponents.surjective_coe c
  · exact isEmptyElim p
  · rfl

/-- The right unitor squares are natural. -/
theorem rightUnitorNat_natural {a a' : SignatureBordismBicategory} {f f₁ : a ⟶ a'} (η : f ⟶ f₁) :
    η ▷ (rightUnitor a').hom ≫ (rightUnitorNat f₁).hom =
      (rightUnitorNat f).hom ≫ (rightUnitor a).hom ◁ (tensorHom₂ η (𝟙 (𝟙 unit))) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  let E := idCylinder (𝟙 emptyObj : emptyObj ⟶ emptyObj)
  rw [rightUnitorNat_eq f₁, rightUnitorNat_eq f]
  refine (homMk_comp_hom _ (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmpty f₁
    (𝟙 emptyObj) (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))).invertSquare)).trans (Eq.trans ?_
      (hom_comp_homMk (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmpty f
        (𝟙 emptyObj) (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))).invertSquare) _).symm)
  refine homMk_eq_iff.2 (squareDiffeo_natural _ _ M (M.sum E)
    (CornerBordism.isEquivalentVia_sum_empty_symm M.bordism E.bordism _ _) fun c ↦ ?_)
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- The associator square of composites is the composite of the squares. -/
theorem associatorNat_comp {a a' a'' b b' b'' c c' c'' : SignatureBordismBicategory} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c'') :
    whiskerRightIso (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (CategoryTheory.Iso.refl _)) _ ≪≫
        associatorNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.comp (associatorNat f g h) (associatorNat f' g' h') ≪≫
        whiskerLeftIso _ (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (CategoryTheory.Iso.refl _) (tensorComp g h g' h')) :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.associatorNat_comp
      (a := a.underlying) (a' := a'.underlying) (a'' := a''.underlying) (b := b.underlying)
        (b' := b'.underlying) (b'' := b''.underlying) (c := c.underlying) (c' := c'.underlying)
        (c'' := c''.underlying) f.bordism f'.bordism g.bordism g'.bordism h.bordism h'.bordism)
    exact e)

/-- The exchange square of composites is the composite of the squares. -/
theorem braidingNat_comp {a a' a'' b b' b'' : SignatureBordismBicategory} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    whiskerRightIso (tensorComp f g f' g') _ ≪≫ braidingNat (f ≫ f') (g ≫ g') =
      BicatSquare.comp (braidingNat f g) (braidingNat f' g') ≪≫
        whiskerLeftIso _ (tensorComp g f g' f') :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.braidingNat_comp
      (a := a.underlying) (a' := a'.underlying) (a'' := a''.underlying) (b := b.underlying)
        (b' := b'.underlying) (b'' := b''.underlying) f.bordism f'.bordism g.bordism g'.bordism)
    exact e)

/-- The left unitor square of a composite is the composite of the squares. -/
theorem leftUnitorNat_comp {a a' a'' : SignatureBordismBicategory} (f : a ⟶ a') (f' : a' ⟶ a'') :
    whiskerRightIso (compTensorLeft unit f f') _ ≪≫ leftUnitorNat (f ≫ f') =
      BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f') :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.leftUnitorNat_comp
      (a := a.underlying) (a' := a'.underlying) (a'' := a''.underlying) f.bordism f'.bordism)
    exact e)

/-- The right unitor square of a composite is the composite of the squares. -/
theorem rightUnitorNat_comp {a a' a'' : SignatureBordismBicategory} (f : a ⟶ a') (f' : a' ⟶ a'') :
    rightUnitorNat (f ≫ f') =
      BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f') ≪≫
        whiskerLeftIso _ (compTensorRight f f' unit) :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.rightUnitorNat_comp
      (a := a.underlying) (a' := a'.underlying) (a'' := a''.underlying) f.bordism f'.bordism)
    exact e)

/-- The associator squares of surfaces with signature structure respect identities. -/
theorem associatorNat_id (a b c : SignatureBordismBicategory) :
    associatorNat (𝟙 a) (𝟙 b) (𝟙 c) ≪≫
        whiskerLeftIso _ (tensorIso (CategoryTheory.Iso.refl _) (tensorId b c) ≪≫
          tensorId a (tensorObj b c)) =
      whiskerRightIso (tensorIso (tensorId a b) (CategoryTheory.Iso.refl _) ≪≫
        tensorId (tensorObj a b) c) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.associatorNat_id
      (a := a.underlying) (b := b.underlying) (c := c.underlying))
    exact e)

/-- The left unitor squares of surfaces with signature structure respect identities. -/
theorem leftUnitorNat_id (a : SignatureBordismBicategory) :
    leftUnitorNat (𝟙 a) =
      whiskerRightIso (tensorId (unit : SignatureBordismBicategory) a) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.leftUnitorNat_id
      (a := a.underlying))
    exact e)

/-- The right unitor squares of surfaces with signature structure respect identities. -/
theorem rightUnitorNat_id (a : SignatureBordismBicategory) :
    rightUnitorNat (𝟙 a) ≪≫ whiskerLeftIso _ (tensorId a (unit : SignatureBordismBicategory)) =
      λ_ _ ≪≫ (ρ_ _).symm :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.rightUnitorNat_id
      (a := a.underlying))
    exact e)

/-- The braiding squares of surfaces with signature structure respect identities. -/
theorem braidingNat_id (a b : SignatureBordismBicategory) :
    braidingNat (𝟙 a) (𝟙 b) ≪≫ whiskerLeftIso _ (tensorId b a) =
      whiskerRightIso (tensorId a b) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsStructural.iso_eq (by
    have e := congrArg Iso.hom (BordismBicategory.braidingNat_id
      (a := a.underlying) (b := b.underlying))
    exact e)

end SignatureBordismBicategory

end Canon

end
