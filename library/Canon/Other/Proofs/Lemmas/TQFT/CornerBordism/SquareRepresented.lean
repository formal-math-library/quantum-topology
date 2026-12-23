import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ProjectionHom
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquarePaste
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareSum
import Canon.Other.Proofs.TQFT.CornerBordism.SymmetricMonoidalData

/-!
# Squares represented by diffeomorphisms

A square of 1-morphisms of the bordism bicategory whose vertical sides project like cylinders is
represented by a map of bordisms if, along 2-morphisms over the projections, it is the square of a
diffeomorphism with the values of that map. Squares of diffeomorphisms are so represented, the
class is closed under pasting and tensor products, and two squares represented by the same map
are compatible along every pair of 2-morphisms over the projections.

## Main definitions

* `Canon.BordismBicategory.IsSquareOf s P Q F`.
-/

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BordismBicategory

open Canon.Manifold CornerBordism Bordism.Iso

variable {d : ℕ} {A A' B B' C C' : BordismBicategory d}

/-- A square is represented by a map of bordisms: along 2-morphisms over the projections of its
vertical sides it is the square of a diffeomorphism with the values of the map. -/
def IsSquareOf {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier} {u : A ⟶ B} {v : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (s : BicatSquare u v f g) (P : Bordism.Projection u φ)
    (Q : Bordism.Projection v ψ) (F : Bordism.carrier f → Bordism.carrier g) : Prop :=
  ∃ (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ)
    (hψ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation ψ)
    (Φ : Bordism.Iso (Bordism.postcomp f ψ hψ) (Bordism.precomp φ hφ g))
    (p : u ≅ cylinderHom φ hφ) (q : v ≅ cylinderHom ψ hψ),
    Bordism.Projection.IsOver p.hom P (Bordism.Projection.cylinder φ hφ) ∧
    Bordism.Projection.IsOver q.hom Q (Bordism.Projection.cylinder ψ hψ) ∧
    (∀ w, Φ.toDiffeomorph w = F w) ∧ BicatSquare.IsCompatible s (squareIso Φ) p q

/-- The square of a diffeomorphism is represented by it. -/
theorem isSquareOf_squareIso {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ}
    {ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hψ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation ψ}
    {f : A ⟶ A'} {g : B ⟶ B'}
    (Φ : Bordism.Iso (Bordism.postcomp f ψ hψ) (Bordism.precomp φ hφ g)) :
    IsSquareOf (u := cylinderHom φ hφ) (v := cylinderHom ψ hψ) (squareIso Φ)
      (Bordism.Projection.cylinder φ hφ) (Bordism.Projection.cylinder ψ hψ) Φ.toDiffeomorph :=
  ⟨hφ, hψ, Φ, CategoryTheory.Iso.refl _, CategoryTheory.Iso.refl _,
    Bordism.Projection.isOver_id _, Bordism.Projection.isOver_id _, fun _ ↦ rfl,
    BicatSquare.isCompatible_refl _⟩

/-- The square of unitors is represented by the identity. -/
theorem isSquareOf_id (f : A ⟶ A') :
    IsSquareOf (BicatSquare.id f)
      (Bordism.Projection.cylinder (Diffeomorph.refl (𝓡 d) A.manifold.carrier ∞)
        (isOrientationPreserving_id A.manifold.orientation))
      (Bordism.Projection.cylinder (Diffeomorph.refl (𝓡 d) A'.manifold.carrier ∞)
        (isOrientationPreserving_id A'.manifold.orientation)) id := by
  let Φ : Bordism.Iso
      (Bordism.postcomp f (Diffeomorph.refl (𝓡 d) A'.manifold.carrier ∞)
        (isOrientationPreserving_id _))
      (Bordism.precomp (Diffeomorph.refl (𝓡 d) A.manifold.carrier ∞)
        (isOrientationPreserving_id _) f) :=
    ⟨Diffeomorph.refl (collarModel d) (Bordism.carrier f) ∞, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have h : BicatSquare.id f = squareIso Φ := (squareIso_refl f Φ fun _ ↦ rfl).symm
  rw [h]
  exact isSquareOf_squareIso Φ

section

variable {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
  {ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier} {u : A ⟶ B} {v : A' ⟶ B'}
  {f : A ⟶ A'} {g : B ⟶ B'} {s : BicatSquare u v f g} {P : Bordism.Projection u φ}
  {Q : Bordism.Projection v ψ} {F : Bordism.carrier f → Bordism.carrier g}

/-- Squares represented by maps paste to a square represented by the composite. -/
theorem IsSquareOf.paste {φ' : B.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ C.manifold.carrier}
    {ψ' : B'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ C'.manifold.carrier} {u' : B ⟶ C}
    {v' : B' ⟶ C'} {h : C ⟶ C'} {t : BicatSquare u' v' g h} {P' : Bordism.Projection u' φ'}
    {Q' : Bordism.Projection v' ψ'} {G : Bordism.carrier g → Bordism.carrier h}
    (hs : IsSquareOf s P Q F) (ht : IsSquareOf t P' Q' G) :
    IsSquareOf (BicatSquare.paste s t) (P.comp P') (Q.comp Q') (G ∘ F) := by
  obtain ⟨hφ, hψ, Φ, p, q, hp, hq, hF, hc⟩ := hs
  obtain ⟨hφ', hψ', Ψ, p', q', hp', hq', hG, hc'⟩ := ht
  have hφφ' := IsOrientationPreserving.trans_diffeomorph hφ hφ'
  have hψψ' := IsOrientationPreserving.trans_diffeomorph hψ hψ'
  refine ⟨hφφ', hψψ', squareTrans Φ Ψ hφφ' hψψ',
    (whiskerRightIso p u' ≪≫ whiskerLeftIso (cylinderHom φ hφ) p') ≪≫
      (cylinderTrans φ hφ φ' hφ' hφφ').toCategoryIso,
    (whiskerRightIso q v' ≪≫ whiskerLeftIso (cylinderHom ψ hψ) q') ≪≫
      (cylinderTrans ψ hψ ψ' hψ' hψψ').toCategoryIso,
    ((hp.whiskerRight P').comp (hp'.whiskerLeft _)).comp
      (Bordism.Projection.isOver_hom (preserves_cylinderTrans φ hφ φ' hφ' hφφ')),
    ((hq.whiskerRight Q').comp (hq'.whiskerLeft _)).comp
      (Bordism.Projection.isOver_hom (preserves_cylinderTrans ψ hψ ψ' hψ' hψψ')),
    fun w ↦ ((congrArg Ψ.toDiffeomorph (hF w)).trans (hG (F w))),
    (hc.paste hc').trans ?_⟩
  rw [BicatSquare.IsCompatible, paste_squareIso Φ Ψ hφφ' hψψ']
  simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, Category.assoc, Bicategory.inv_hom_whiskerRight]
  congr 1
  exact (Category.comp_id _).symm

/-- The tensor product of squares represented by maps is represented by their sum. -/
theorem IsSquareOf.tensor {φ' : C.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ C'.manifold.carrier}
    {D D' : BordismBicategory d}
    {ψ' : D.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ D'.manifold.carrier} {u' : C ⟶ C'}
    {v' : D ⟶ D'} {f' : C ⟶ D} {g' : C' ⟶ D'} {t : BicatSquare u' v' f' g'}
    {P' : Bordism.Projection u' φ'} {Q' : Bordism.Projection v' ψ'}
    {G : Bordism.carrier f' → Bordism.carrier g'}
    (hs : IsSquareOf s P Q F) (ht : IsSquareOf t P' Q' G) :
    IsSquareOf (A := sumObj A C) (A' := sumObj A' D) (B := sumObj B C') (B' := sumObj B' D')
      (φ := φ.sumCongr φ') (ψ := ψ.sumCongr ψ') (BicatSquare.tensor s t) (P.sum P') (Q.sum Q')
      (Sum.map F G) := by
  obtain ⟨hφ, hψ, Φ, p, q, hp, hq, hF, hc⟩ := hs
  obtain ⟨hφ', hψ', Φ', p', q', hp', hq', hG, hc'⟩ := ht
  have hφφ' := isOrientationPreserving_sumCongr hφ hφ'
  have hψψ' := isOrientationPreserving_sumCongr hψ hψ'
  have hpair : BicatSquare.IsCompatible (B := BordismBicategory d × BordismBicategory d)
      (a := (A, C)) (a' := (A', D)) (b := (B, C')) (b' := (B', D')) (u := u ×ₘ u')
      (u' := cylinderHom φ hφ ×ₘ cylinderHom φ' hφ') (v := v ×ₘ v')
      (v' := cylinderHom ψ hψ ×ₘ cylinderHom ψ' hψ') (f := f ×ₘ f') (g := g ×ₘ g')
      (CategoryTheory.Iso.prod s t) (CategoryTheory.Iso.prod (squareIso Φ) (squareIso Φ'))
      (CategoryTheory.Iso.prod p p') (CategoryTheory.Iso.prod q q') := Prod.ext hc hc'
  refine ⟨hφφ', hψψ', squareSum Φ Φ' hφφ' hψψ',
    SymmetricMonoidalBicategoryData.tensorIso p p' ≪≫ cylinderSumIso φ hφ φ' hφ',
    SymmetricMonoidalBicategoryData.tensorIso q q' ≪≫ cylinderSumIso ψ hψ ψ' hψ',
    (hp.sumHom hp').comp
      (Bordism.Projection.isOver_inv (preserves_cylinderSum φ hφ φ' hφ' hφφ')),
    (hq.sumHom hq').comp
      (Bordism.Projection.isOver_inv (preserves_cylinderSum ψ hψ ψ' hψ' hψψ')),
    fun w ↦ ?_, (hpair.mapPseudofunctor SymmetricMonoidalBicategoryData.tensor).trans ?_⟩
  · rcases (w : Bordism.carrier f ⊕ Bordism.carrier f') with w | w
    exacts [congrArg Sum.inl (hF w), congrArg Sum.inr (hG w)]
  · simp only [BicatSquare.IsCompatible, BicatSquare.mapPseudofunctor_hom, Category.assoc]
    exact squareIso_squareSum Φ Φ' hφφ' hψψ'

/-- Two squares represented by the same map are compatible along every pair of 2-morphisms over
the projections. -/
theorem IsSquareOf.isCompatible {φ₁ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {ψ₁ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier} {u₁ : A ⟶ B}
    {v₁ : A' ⟶ B'} {t : BicatSquare u₁ v₁ f g} {P₁ : Bordism.Projection u₁ φ₁}
    {Q₁ : Bordism.Projection v₁ ψ₁} {G : Bordism.carrier f → Bordism.carrier g}
    (hs : IsSquareOf s P Q F) (ht : IsSquareOf t P₁ Q₁ G) (hFG : ∀ w, F w = G w) {r : u ≅ u₁}
    (hr : Bordism.Projection.IsOver r.hom P P₁) {r' : v ≅ v₁}
    (hr' : Bordism.Projection.IsOver r'.hom Q Q₁) : BicatSquare.IsCompatible s t r r' := by
  obtain ⟨hφ, hψ, Φ, p, q, hp, hq, hF, hc⟩ := hs
  obtain ⟨hφ₁, hψ₁, Φ₁, p₁, q₁, hp₁, hq₁, hG, hc₁⟩ := ht
  obtain rfl : φ₁ = φ := by
    obtain ⟨θ, hθ, -⟩ := hr
    refine Diffeomorph.ext fun x ↦ φ.symm.injective ?_
    exact (hθ.symm_apply_eq (φ₁ x)).symm.trans
      ((φ₁.symm_apply_apply x).trans (φ.symm_apply_apply x).symm)
  obtain rfl : ψ₁ = ψ := by
    obtain ⟨θ, hθ, -⟩ := hr'
    refine Diffeomorph.ext fun x ↦ ψ.symm.injective ?_
    exact (hθ.symm_apply_eq (ψ₁ x)).symm.trans
      ((ψ₁.symm_apply_apply x).trans (ψ.symm_apply_apply x).symm)
  obtain rfl : Φ₁ = Φ := Bordism.Iso.ext fun w ↦ (hG w).trans ((hFG w).symm.trans (hF w).symm)
  have er : p.hom = r.hom ≫ p₁.hom :=
    hp.unique (Bordism.Projection.isCylinder_cylinder _ hφ) (hr.comp hp₁)
  have er' : q.hom = r'.hom ≫ q₁.hom :=
    hq.unique (Bordism.Projection.isCylinder_cylinder _ hψ) (hr'.comp hq₁)
  obtain rfl : r = p ≪≫ p₁.symm := CategoryTheory.Iso.ext (by simp [er])
  obtain rfl : r' = q ≪≫ q₁.symm := CategoryTheory.Iso.ext (by simp [er'])
  exact hc.trans hc₁.symm

end

/-! ### The structure squares of disjoint union -/

section

open SymmetricMonoidalBicategoryData

variable {a a' b b' c c' : BordismBicategory d}

/-- The associator square is represented by the reassociation. -/
theorem isSquareOf_associatorNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsSquareOf (associatorNat f g h)
      (Bordism.Projection.cylinder _ (isOrientationPreserving_associatorDiffeomorph a b c))
      (Bordism.Projection.cylinder _ (isOrientationPreserving_associatorDiffeomorph a' b' c'))
      (Bordism.Iso.sumAssoc f g h (isOrientationPreserving_associatorDiffeomorph a b c)
        (isOrientationPreserving_associatorDiffeomorph a' b' c')).toDiffeomorph :=
  isSquareOf_squareIso _

/-- The exchange square is represented by the exchange. -/
theorem isSquareOf_braidingNat (f : a ⟶ a') (g : b ⟶ b') :
    IsSquareOf (braidingNat f g)
      (Bordism.Projection.cylinder _ (isOrientationPreserving_exchangeDiffeomorph a b))
      (Bordism.Projection.cylinder _ (isOrientationPreserving_exchangeDiffeomorph a' b'))
      (Bordism.Iso.sumComm f g (isOrientationPreserving_exchangeDiffeomorph a b)
        (isOrientationPreserving_exchangeDiffeomorph a' b')).toDiffeomorph :=
  isSquareOf_squareIso _

/-- The left unitor square is represented by the removal of the empty summand. -/
theorem isSquareOf_leftUnitorNat (f : a ⟶ a') :
    IsSquareOf (leftUnitorNat f)
      (Bordism.Projection.cylinder _ (isOrientationPreserving_leftUnitorDiffeomorph a))
      (Bordism.Projection.cylinder _ (isOrientationPreserving_leftUnitorDiffeomorph a'))
      (Bordism.Iso.sumEmptyLeft (Bord.emptyCylinder d) f
        (isOrientationPreserving_leftUnitorDiffeomorph a)
        (isOrientationPreserving_leftUnitorDiffeomorph a')).toDiffeomorph :=
  isSquareOf_squareIso _

/-- The right unitor square is represented by the inclusion of the first summand. -/
theorem isSquareOf_rightUnitorNat (f : a ⟶ a') :
    IsSquareOf (rightUnitorNat f)
      (Bordism.Projection.cylinder _ (isOrientationPreserving_rightUnitorDiffeomorph a))
      (Bordism.Projection.cylinder _ (isOrientationPreserving_rightUnitorDiffeomorph a'))
      (Bordism.Iso.invertSquare (Bordism.Iso.sumEmpty f (Bord.emptyCylinder d)
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))).toDiffeomorph :=
  isSquareOf_squareIso _

end

end Canon.BordismBicategory

end
