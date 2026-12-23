import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderCoherence
import Canon.Other.Proofs.TQFT.CornerBordism.Square

/-!
# Naturality and identities of squares from diffeomorphisms

The square of a diffeomorphism of bordisms over diffeomorphisms of their ends is natural in
bordisms with corners that commute with the diffeomorphism. Over an identity cylinder it is the
square of the unitors.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X X' Y Y' : ClosedOrientedManifold d}
  {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}

/-- The square of a diffeomorphism is the class of one composite diffeomorphism. -/
theorem squareIso_eq {f : Bordism X X'} {g : Bordism Y Y'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) :
    squareIso Φ =
      (((compCylinder f β hβ).trans Φ).trans (cylinderComp α hα g).symm).toCategoryIso := by
  refine CategoryTheory.Iso.ext ?_
  rw [toCategoryIso_trans]
  refine congrArg (((compCylinder f β hβ).trans Φ).toCategoryIso.hom ≫ ·) ?_
  change ((cylinderShift α hα g).toCategoryIso.symm ≪≫
    (leftUnit (g.precomp α hα)).toCategoryIso).inv = (cylinderComp α hα g).toCategoryIso.inv
  refine congrArg CategoryTheory.Iso.inv (CategoryTheory.Iso.ext ?_)
  exact (toCategoryIso_trans _ _).symm

/-- The square of a diffeomorphism as a composite of absorptions. -/
theorem squareIso_hom {f : Bordism X X'} {g : Bordism Y Y'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) :
    (squareIso Φ).hom = (compCylinder f β hβ).toCategoryIso.hom ≫ Φ.toCategoryIso.hom ≫
      (cylinderComp α hα g).toCategoryIso.inv := by
  rw [squareIso_eq, toCategoryIso_trans, toCategoryIso_trans, Category.assoc]
  rfl

/-- The square of a diffeomorphism is natural at bordisms with corners that commute with it. -/
theorem squareIso_natural {f f' : Bordism X X'} {g g' : Bordism Y Y'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) (Φ' : Iso (f'.postcomp β hβ) (g'.precomp α hα))
    (M : CornerBordism f f') (N : CornerBordism g g')
    (h : homMk (M.postcompTarget β hβ) ≫ Φ'.toCategoryIso.hom =
      Φ.toCategoryIso.hom ≫ homMk (N.precompSource α hα)) :
    hcompHom (homMk M) (𝟙 (Bordism.cylinder β hβ)) ≫ (squareIso Φ').hom =
      (squareIso Φ).hom ≫ hcompHom (𝟙 (Bordism.cylinder α hα)) (homMk N) := by
  have hs : ∀ W : Bordism Y Y', (cylinderComp α hα W).symm.toCategoryIso.hom =
      (cylinderComp α hα W).toCategoryIso.inv := fun _ ↦ rfl
  simp only [squareIso_eq, toCategoryIso_trans, hs]
  rw [← cancel_mono (cylinderComp α hα g').toCategoryIso.hom]
  simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.comp_id]
  rw [hcompHom_cylinderComp, CategoryTheory.Iso.inv_hom_id_assoc,
    ← Category.assoc (hcompHom _ _), hcompHom_compCylinder, Category.assoc, h]

/-- The square over the identity cylinders of a diffeomorphism which moves the manifold coordinate
along it is the square of the unitors. -/
theorem squareIso_idCylinder (Φ : Iso (X.idCylinder.postcomp α hα) (Y.idCylinder.precomp α hα))
    (hΦ : ∀ q, (Φ.toDiffeomorph q).1 = α q.1) :
    squareIso Φ = (leftUnit (Bordism.cylinder α hα)).toCategoryIso ≪≫
      (rightUnit (Bordism.cylinder α hα)).toCategoryIso.symm := by
  set C := Bordism.cylinder α hα
  let e : Iso C (Y.idCylinder.precomp α hα) :=
    cylinderPrecomp α hα (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (isOrientationPreserving_id _) hα
  have h₁ : ((compCylinder X.idCylinder α hα).trans (Φ.trans e.symm)).toCategoryIso =
      (leftUnit C).toCategoryIso := by
    refine toCategoryIso_eq_of_fst _ _ fun z ↦ ?_
    refine ((congrArg α.symm (hΦ _)).trans (α.symm_apply_apply _)).trans ?_
    exact ((preserves_compCylinder (Projection.cylinder _ (isOrientationPreserving_id _)) α hα)
      z).trans (preserves_leftUnit (Projection.cylinder α hα) z).symm
  have h₂ : ((cylinderComp α hα Y.idCylinder).trans e.symm).toCategoryIso =
      (rightUnit C).toCategoryIso := by
    refine toCategoryIso_eq_of_fst _ _ fun z ↦ ?_
    exact (((preserves_cylinderComp α hα (Projection.cylinder _
      (isOrientationPreserving_id _))).trans (preserves_cylinderPrecomp α hα _
        (isOrientationPreserving_id _) hα).symm) z).trans
      (preserves_rightUnit (Projection.cylinder α hα) z).symm
  rw [← h₁, ← h₂]
  refine CategoryTheory.Iso.ext ?_
  have hs : (cylinderComp α hα Y.idCylinder).symm.toCategoryIso.hom =
      (cylinderComp α hα Y.idCylinder).toCategoryIso.inv := rfl
  have hs' : ((cylinderComp α hα Y.idCylinder).trans e.symm).toCategoryIso.inv =
      (e.symm.symm.trans (cylinderComp α hα Y.idCylinder).symm).toCategoryIso.hom := rfl
  have he : e.symm.toCategoryIso.hom ≫ e.symm.symm.toCategoryIso.hom = 𝟙 _ :=
    e.symm.toCategoryIso.hom_inv_id
  simp only [squareIso_eq, CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, hs',
    toCategoryIso_trans, hs, Category.assoc, reassoc_of% he]

/-- The square of an identity map over identities is the square of the unitors. -/
theorem squareIso_refl (f : Bordism X X')
    (Φ : Iso (f.postcomp (Diffeomorph.refl (𝓡 d) X'.carrier ∞) (isOrientationPreserving_id _))
      (f.precomp (Diffeomorph.refl (𝓡 d) X.carrier ∞) (isOrientationPreserving_id _)))
    (hΦ : ∀ w, Φ.toDiffeomorph w = w) :
    squareIso Φ = (rightUnit f).toCategoryIso ≪≫ (leftUnit f).toCategoryIso.symm := by
  have hd : cylinderComp (Diffeomorph.refl (𝓡 d) X.carrier ∞) (isOrientationPreserving_id _) f =
      leftUnit f := by
    refine (cylinderComp_eq _ _ f).trans (Iso.ext fun z ↦ congrArg (leftUnit f).toDiffeomorph ?_)
    rcases (X.idCylinder.gluing f).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  have h : (compCylinder f (Diffeomorph.refl (𝓡 d) X'.carrier ∞)
      (isOrientationPreserving_id _)).trans Φ = rightUnit f :=
    Iso.ext fun z ↦ hΦ _
  refine (squareIso_eq Φ).trans (CategoryTheory.Iso.ext ?_)
  simp only [h, hd, CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom]
  exact toCategoryIso_trans _ _

end Canon.Bordism.Iso
