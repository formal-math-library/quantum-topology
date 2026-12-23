import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ProjectionHom
import Canon.Other.Proofs.TQFT.CornerBordism.SymmetricMonoidalData

/-!
# Coherence of disjoint union on bordisms with corners

The 1-morphisms in the equations of a symmetric monoidal bicategory are made of identities,
associators, unitors and braidings by composition and disjoint union, so they carry projections
which make them cylinders. Every structural 2-morphism lies over these projections, hence two
composites of structural 2-morphisms with the same ends are equal.

## Main results

* `Canon.BordismBicategory.IsCanonical.eq`;
* `Canon.BordismBicategory.sm₁` to `Canon.BordismBicategory.sm₇`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism.Iso

variable {d : ℕ} {X Y X' Y' U V : ClosedOrientedManifold d}

/-- Removing an empty first summand preserves projections. -/
theorem preserves_sumEmptyLeft [IsEmpty U.carrier] [IsEmpty V.carrier] {e : Bordism U V}
    [IsEmpty e.carrier] {W : Bordism X Y} {k : U.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ V.carrier}
    {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier} (P₀ : Projection e k) (P : Projection W f)
    (hl : IsOrientationPreserving (U.disjointUnion X).orientation X.orientation
      ((Diffeomorph.sumComm (𝓡 d) U.carrier ∞ X.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞)))
    (hl' : IsOrientationPreserving (V.disjointUnion Y).orientation Y.orientation
      ((Diffeomorph.sumComm (𝓡 d) V.carrier ∞ Y.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞))) :
    (sumEmptyLeft e W hl hl').Preserves ((P₀.sum P).postcomp _ hl') (P.precomp _ hl) := by
  rintro (w | w)
  exacts [isEmptyElim w, rfl]

/-- The inverse of a square preserves projections if the square does. -/
theorem Preserves.invertSquare {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hα : IsOrientationPreserving X.orientation Y.orientation α}
    {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
    {W : Bordism X X'} {W' : Bordism Y Y'} {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X'.carrier}
    {g : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier} {P : Projection W f} {Q : Projection W' g}
    {Φ : Iso (W.postcomp β hβ) (W'.precomp α hα)}
    (h : Φ.Preserves (P.postcomp β hβ) (Q.precomp α hα)) :
    (invertSquare Φ).Preserves (Q.postcomp β.symm hβ.symm_diffeomorph)
      (P.precomp α.symm hα.symm_diffeomorph) := fun w ↦ by
  obtain ⟨v, rfl⟩ := Φ.toDiffeomorph.surjective w
  refine (congrArg (fun u ↦ α.symm.symm (P.toFun u)) (Φ.toDiffeomorph.symm_apply_apply v)).trans ?_
  exact (congrArg α (h v).symm).trans (α.apply_symm_apply _)

/-- Cylinders of diffeomorphisms with the same values have the same projection. -/
theorem preserves_cylinderCongr {φ φ' : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (hφ' : IsOrientationPreserving X.orientation Y.orientation φ') (h : ∀ x, φ x = φ' x) :
    (cylinderCongr hφ hφ' h).Preserves (Projection.cylinder φ hφ) (Projection.cylinder φ' hφ') :=
  fun _ ↦ rfl

end Canon.Bordism.Iso

namespace Canon.BordismBicategory

open Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData Bordism.Iso
open Bordism (Projection)

variable {d : ℕ} {A A' A'' B B' B'' C D : BordismBicategory d}

/-- A projection of a 1-morphism which makes it a cylinder. -/
class CylinderProjection (f : A ⟶ B) where
  /-- The diffeomorphism under the projection. -/
  diffeomorph : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier
  /-- The projection. -/
  toProjection : Projection f diffeomorph
  isCylinder : toProjection.IsCylinder

namespace CylinderProjection

/-- The projection of a 1-morphism. -/
abbrev projection (f : A ⟶ B) [P : CylinderProjection f] : Projection f P.diffeomorph :=
  P.toProjection

/-- The projection of the cylinder of a diffeomorphism. -/
instance cylinder (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ) :
    CylinderProjection (cylinderHom φ hφ) :=
  ⟨φ, Projection.cylinder φ hφ, Projection.isCylinder_cylinder φ hφ⟩

/-- The projection of an identity. -/
instance id (A : BordismBicategory d) : CylinderProjection (𝟙 A) :=
  ⟨_, Projection.cylinder _ (isOrientationPreserving_id _), Projection.isCylinder_cylinder _ _⟩

/-- The projection of a composite. -/
instance comp (f : A ⟶ B) (g : B ⟶ C) [CylinderProjection f] [CylinderProjection g] :
    CylinderProjection (f ≫ g) :=
  ⟨_, (projection f).comp (projection g), (isCylinder (f := f)).comp (isCylinder (f := g))⟩

/-- The projection of a disjoint union. -/
instance tensor (f : A ⟶ A') (g : B ⟶ B') [CylinderProjection f] [CylinderProjection g] :
    CylinderProjection (tensorHom f g) :=
  ⟨_, (projection f).sum (projection g), (isCylinder (f := f)).sum (isCylinder (f := g))⟩

/-- The projection of an associator. -/
instance associator_hom (A B C : BordismBicategory d) :
    CylinderProjection (associator A B C).hom :=
  cylinder (A := sumObj (sumObj A B) C) (B := sumObj A (sumObj B C)) _
    (isOrientationPreserving_associatorDiffeomorph A B C)

/-- The projection of an inverse associator. -/
instance associator_inv (A B C : BordismBicategory d) :
    CylinderProjection (associator A B C).inv :=
  cylinder (A := sumObj A (sumObj B C)) (B := sumObj (sumObj A B) C) _
    (isOrientationPreserving_associatorDiffeomorph A B C).symm_diffeomorph

/-- The projection of a left unitor. -/
instance leftUnitor_hom (A : BordismBicategory d) : CylinderProjection (leftUnitor A).hom :=
  cylinder (A := sumObj (emptyObj d) A) _ (isOrientationPreserving_leftUnitorDiffeomorph A)

/-- The projection of a right unitor. -/
instance rightUnitor_hom (A : BordismBicategory d) : CylinderProjection (rightUnitor A).hom :=
  cylinder (B := sumObj A (emptyObj d)) _ (isOrientationPreserving_rightUnitorDiffeomorph A)

/-- The projection of a braiding. -/
instance braiding_hom (A B : BordismBicategory d) : CylinderProjection (braiding A B) :=
  cylinder (A := sumObj A B) (B := sumObj B A) _
    (isOrientationPreserving_exchangeDiffeomorph A B)

end CylinderProjection

open CylinderProjection (projection)

/-- A 2-morphism is canonical if it lies over the projections of its source and target. -/
class IsCanonical {f g : A ⟶ B} [CylinderProjection f] [CylinderProjection g] (η : f ⟶ g) :
    Prop where
  isOver : Projection.IsOver η (projection f) (projection g)

namespace IsCanonical

variable {f f₁ f₂ : A ⟶ B} [CylinderProjection f] [CylinderProjection f₁] [CylinderProjection f₂]
  {g g₁ : B ⟶ C} [CylinderProjection g] [CylinderProjection g₁] {k k₁ : A' ⟶ B'}
  [CylinderProjection k] [CylinderProjection k₁]

/-- Two canonical 2-morphisms with the same ends are equal. -/
theorem eq (η θ : f ⟶ f₁) [IsCanonical η] [IsCanonical θ] : η = θ :=
  Projection.IsOver.unique (CylinderProjection.isCylinder (f := f₁)) isOver isOver

/-- Two invertible canonical 2-morphisms with the same ends are equal. -/
theorem iso_eq (η θ : f ≅ f₁) [IsCanonical η.hom] [IsCanonical θ.hom] : η = θ :=
  CategoryTheory.Iso.ext (eq _ _)

instance id (f : A ⟶ B) [CylinderProjection f] : IsCanonical (𝟙 f) :=
  ⟨Projection.isOver_id _⟩

instance comp (η : f ⟶ f₁) (θ : f₁ ⟶ f₂) [IsCanonical η] [IsCanonical θ] :
    IsCanonical (η ≫ θ) :=
  ⟨(isOver (η := η)).comp (isOver (η := θ))⟩

instance inv (e : f ≅ f₁) [IsCanonical e.hom] : IsCanonical e.inv :=
  ⟨(isOver (η := e.hom)).inv⟩

instance iso_refl (f : A ⟶ B) [CylinderProjection f] :
    IsCanonical (CategoryTheory.Iso.refl f).hom :=
  ⟨Projection.isOver_id _⟩

instance iso_symm (e : f ≅ f₁) [IsCanonical e.hom] : IsCanonical e.symm.hom :=
  ⟨(isOver (η := e.hom)).inv⟩

instance iso_trans (e : f ≅ f₁) (e' : f₁ ≅ f₂) [IsCanonical e.hom] [IsCanonical e'.hom] :
    IsCanonical (e ≪≫ e').hom :=
  ⟨(isOver (η := e.hom)).comp (isOver (η := e'.hom))⟩

instance whiskerLeft (f : A ⟶ B) [CylinderProjection f] (η : g ⟶ g₁) [IsCanonical η] :
    IsCanonical (f ◁ η) :=
  ⟨(isOver (η := η)).whiskerLeft (projection f)⟩

instance whiskerRight (η : f ⟶ f₁) (g : B ⟶ C) [CylinderProjection g] [IsCanonical η] :
    IsCanonical (η ▷ g) :=
  ⟨(isOver (η := η)).whiskerRight (projection g)⟩

instance whiskerLeftIso (f : A ⟶ B) [CylinderProjection f] (e : g ≅ g₁) [IsCanonical e.hom] :
    IsCanonical (Bicategory.whiskerLeftIso f e).hom :=
  ⟨(isOver (η := e.hom)).whiskerLeft (projection f)⟩

instance whiskerRightIso (e : f ≅ f₁) (g : B ⟶ C) [CylinderProjection g] [IsCanonical e.hom] :
    IsCanonical (Bicategory.whiskerRightIso e g).hom :=
  ⟨(isOver (η := e.hom)).whiskerRight (projection g)⟩

instance assoc (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) [CylinderProjection f] [CylinderProjection g]
    [CylinderProjection h] : IsCanonical (α_ f g h).hom :=
  ⟨Projection.isOver_assoc (projection f) (projection g) (projection h)⟩

instance leftUnit (f : A ⟶ B) [CylinderProjection f] : IsCanonical (λ_ f).hom :=
  ⟨Projection.isOver_leftUnit (projection f)⟩

instance rightUnit (f : A ⟶ B) [CylinderProjection f] : IsCanonical (ρ_ f).hom :=
  ⟨Projection.isOver_rightUnit (projection f)⟩

/-! ### Coherence cells of the bicategory -/

instance bicategoricalComp {f₃ : A ⟶ B} [CylinderProjection f₃] [BicategoricalCoherence f₁ f₂]
    [IsCanonical (BicategoricalCoherence.iso (f := f₁) (g := f₂)).hom] (η : f ⟶ f₁) (θ : f₂ ⟶ f₃)
    [IsCanonical η] [IsCanonical θ] : IsCanonical (η ⊗≫ θ) :=
  comp η _

instance bicategoricalIsoComp {f₃ : A ⟶ B} [CylinderProjection f₃]
    [BicategoricalCoherence f₁ f₂]
    [IsCanonical (BicategoricalCoherence.iso (f := f₁) (g := f₂)).hom] (η : f ≅ f₁)
    (θ : f₂ ≅ f₃) [IsCanonical η.hom] [IsCanonical θ.hom] : IsCanonical (η ≪⊗≫ θ).hom :=
  iso_trans η _

instance coherence_refl (f : A ⟶ B) [CylinderProjection f] :
    IsCanonical (BicategoricalCoherence.refl f).iso.hom :=
  iso_refl f

instance coherence_whiskerLeft (f : A ⟶ B) [CylinderProjection f] [BicategoricalCoherence g g₁]
    [IsCanonical (BicategoricalCoherence.iso (f := g) (g := g₁)).hom] :
    IsCanonical (BicategoricalCoherence.whiskerLeft f g g₁).iso.hom :=
  whiskerLeftIso f _

instance coherence_whiskerRight (g : B ⟶ C) [CylinderProjection g] [BicategoricalCoherence f f₁]
    [IsCanonical (BicategoricalCoherence.iso (f := f) (g := f₁)).hom] :
    IsCanonical (BicategoricalCoherence.whiskerRight f f₁ g).iso.hom :=
  whiskerRightIso _ g

instance coherence_tensorRight (f : A ⟶ B) (u : B ⟶ B) [CylinderProjection f]
    [CylinderProjection u] [BicategoricalCoherence (𝟙 B) u]
    [IsCanonical (BicategoricalCoherence.iso (f := 𝟙 B) (g := u)).hom] :
    IsCanonical (BicategoricalCoherence.tensorRight f u).iso.hom :=
  iso_trans (ρ_ f).symm _

instance coherence_tensorRight' (f : A ⟶ B) (u : B ⟶ B) [CylinderProjection f]
    [CylinderProjection u] [BicategoricalCoherence u (𝟙 B)]
    [IsCanonical (BicategoricalCoherence.iso (f := u) (g := 𝟙 B)).hom] :
    IsCanonical (BicategoricalCoherence.tensorRight' f u).iso.hom :=
  iso_trans _ (ρ_ f)

section

variable [BicategoricalCoherence f f₁]
  [IsCanonical (BicategoricalCoherence.iso (f := f) (g := f₁)).hom]

instance coherence_left : IsCanonical (BicategoricalCoherence.left f f₁).iso.hom :=
  iso_trans (λ_ f) _

instance coherence_left' : IsCanonical (BicategoricalCoherence.left' f f₁).iso.hom :=
  iso_trans _ (λ_ f₁).symm

instance coherence_right : IsCanonical (BicategoricalCoherence.right f f₁).iso.hom :=
  iso_trans (ρ_ f) _

instance coherence_right' : IsCanonical (BicategoricalCoherence.right' f f₁).iso.hom :=
  iso_trans _ (ρ_ f₁).symm

end

instance coherence_assoc (h : C ⟶ D) [CylinderProjection h] {i : A ⟶ D} [CylinderProjection i]
    [BicategoricalCoherence (f ≫ g ≫ h) i]
    [IsCanonical (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := i)).hom] :
    IsCanonical (BicategoricalCoherence.assoc f g h i).iso.hom :=
  iso_trans (α_ f g h) _

instance coherence_assoc' (h : C ⟶ D) [CylinderProjection h] {i : A ⟶ D} [CylinderProjection i]
    [BicategoricalCoherence i (f ≫ g ≫ h)]
    [IsCanonical (BicategoricalCoherence.iso (f := i) (g := f ≫ g ≫ h)).hom] :
    IsCanonical (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  iso_trans _ (α_ f g h).symm

/-! ### The tensor product -/

instance tensorHom₂ (η : f ⟶ f₁) (θ : k ⟶ k₁) [IsCanonical η] [IsCanonical θ] :
    IsCanonical (SymmetricMonoidalBicategoryData.tensorHom₂ η θ) :=
  ⟨(isOver (η := η)).sumHom (isOver (η := θ))⟩

instance tensorIso (η : f ≅ f₁) (θ : k ≅ k₁) [IsCanonical η.hom] [IsCanonical θ.hom] :
    IsCanonical (SymmetricMonoidalBicategoryData.tensorIso η θ).hom :=
  ⟨(isOver (η := η.hom)).sumHom (isOver (η := θ.hom))⟩

instance tensorId (A B : BordismBicategory d) :
    IsCanonical (SymmetricMonoidalBicategoryData.tensorId A B).hom :=
  ⟨Projection.isOver_inv (θ := idCylinderSum A.manifold B.manifold)
    (by rintro ⟨a | a, t⟩ <;> rfl)⟩

instance tensorComp (f : A ⟶ B) (g : B ⟶ C) (f' : A' ⟶ B') (g' : B' ⟶ B'')
    [CylinderProjection f] [CylinderProjection g] [CylinderProjection f'] [CylinderProjection g'] :
    IsCanonical (SymmetricMonoidalBicategoryData.tensorComp f f' g g').hom :=
  ⟨Projection.isOver_inv (preserves_sumCompSum (projection f) (projection g) (projection f')
    (projection g'))⟩

instance adjointifyCounit {g' : B ⟶ A} [CylinderProjection g'] (η : 𝟙 A ≅ f ≫ g')
    (ε : g' ≫ f ≅ 𝟙 B) [IsCanonical η.hom] [IsCanonical ε.hom] :
    IsCanonical (Bicategory.adjointifyCounit η ε).hom := by
  unfold Bicategory.adjointifyCounit Bicategory.rightZigzagIso
  infer_instance

end IsCanonical

/-! ### Cylinders -/

section Cylinders

variable (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A'.manifold.carrier)
  (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)

/-- A disjoint union of cylinders is identified with a cylinder over the projections. -/
theorem isOver_cylinderSumIso (ψ : B.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier)
    (hψ : IsOrientationPreserving B.manifold.orientation B'.manifold.orientation ψ) :
    Projection.IsOver (cylinderSumIso φ hφ ψ hψ).hom
      ((Projection.cylinder φ hφ).sum (Projection.cylinder ψ hψ))
      (Projection.cylinder (X := (sumObj A B).manifold) (Y := (sumObj A' B').manifold)
        (φ.sumCongr ψ) (isOrientationPreserving_sumCongr hφ hψ)) :=
  Projection.isOver_inv (preserves_cylinderSum φ hφ ψ hψ _)

variable (ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A''.manifold.carrier)
  (hψ : IsOrientationPreserving A'.manifold.orientation A''.manifold.orientation ψ)

/-- Composing two cylinders lies over the projections. -/
theorem isOver_cylinderCompIso :
    Projection.IsOver (cylinderCompIso φ hφ ψ hψ).hom
      ((Projection.cylinder φ hφ).comp (Projection.cylinder ψ hψ))
      (Projection.cylinder (φ.trans ψ) (IsOrientationPreserving.trans_diffeomorph hφ hψ)) :=
  Projection.isOver_hom (preserves_cylinderTrans φ hφ ψ hψ _)

/-- Cylinders of diffeomorphisms with the same values are identified over
the projections. -/
theorem isOver_cylinderPathIso (ξ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A''.manifold.carrier)
    (hξ : IsOrientationPreserving A.manifold.orientation A''.manifold.orientation ξ)
    (h : ∀ x, ψ (φ x) = ξ x := by
      intro x; repeat' first | rfl | exact isEmptyElim x | rcases x with x | x) :
    Projection.IsOver (cylinderPathIso φ hφ ψ hψ ξ hξ h).hom
      ((Projection.cylinder φ hφ).comp (Projection.cylinder ψ hψ))
      (Projection.cylinder ξ hξ) :=
  Projection.isOver_hom
    ((preserves_compCylinder (Projection.cylinder φ hφ) ψ hψ).trans fun _ ↦ rfl)

instance isCanonical_cylinderEquivalence_unit :
    IsCanonical (f := 𝟙 A) (g := cylinderHom φ hφ ≫ cylinderHom φ.symm hφ.symm_diffeomorph)
      (cylinderEquivalence φ hφ).unit.hom :=
  ⟨(Projection.isOver_hom (preserves_cylinderCongr _ _ _)).comp
    (isOver_cylinderCompIso φ hφ φ.symm _).inv⟩

instance isCanonical_cylinderEquivalence_counit :
    IsCanonical (f := cylinderHom φ.symm hφ.symm_diffeomorph ≫ cylinderHom φ hφ) (g := 𝟙 A')
      (cylinderEquivalence φ hφ).counit.hom :=
  @IsCanonical.adjointifyCounit _ _ _ _ _ _ _ _ _
    ⟨(Projection.isOver_hom (preserves_cylinderCongr _ _ _)).comp
      (isOver_cylinderCompIso φ hφ φ.symm _).inv⟩
    ⟨(isOver_cylinderCompIso φ.symm _ φ hφ).comp
      (Projection.isOver_hom (preserves_cylinderCongr _ _ _))⟩

end Cylinders

/-! ### The cells of the symmetric monoidal structure -/

section Data

variable (a b c e : BordismBicategory d)

instance isCanonical_associator_unit : IsCanonical (associator a b c).unit.hom :=
  ⟨(isCanonical_cylinderEquivalence_unit (associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a b c)).isOver⟩

instance isCanonical_associator_counit : IsCanonical (associator a b c).counit.hom :=
  ⟨(isCanonical_cylinderEquivalence_counit (associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a b c)).isOver⟩

instance isCanonical_associatorNat {a' b' c' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') [CylinderProjection f] [CylinderProjection g] [CylinderProjection h] :
    IsCanonical (associatorNat f g h).hom :=
  ⟨Projection.isOver_squareIso (preserves_sumAssoc (projection f) (projection g) (projection h)
    _ _)⟩

instance isCanonical_leftUnitorNat {a' : BordismBicategory d} (f : a ⟶ a')
    [CylinderProjection f] : IsCanonical (leftUnitorNat f).hom :=
  ⟨Projection.isOver_squareIso (preserves_sumEmptyLeft (e := Bord.emptyCylinder d)
    (projection (𝟙 (emptyObj d)))
    (projection f) _ _)⟩

instance isCanonical_rightUnitorNat {a' : BordismBicategory d} (f : a ⟶ a')
    [CylinderProjection f] : IsCanonical (rightUnitorNat f).hom :=
  ⟨Projection.isOver_squareIso (preserves_sumEmpty (W' := Bord.emptyCylinder d) (projection f)
    (projection (𝟙 (emptyObj d)))
    _ _).invertSquare⟩

instance isCanonical_braidingNat {a' b' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b')
    [CylinderProjection f] [CylinderProjection g] : IsCanonical (braidingNat f g).hom :=
  ⟨Projection.isOver_squareIso (preserves_sumComm (projection f) (projection g) _ _)⟩

instance isCanonical_pentagonator : IsCanonical (pentagonator a b c e).hom :=
  ⟨((isOver_cylinderSumIso _ _ _ _).whiskerRight _).comp
    ((((isOver_cylinderSumIso _ _ _ _).whiskerLeft _).whiskerLeft _).comp
      (((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
        ((isOver_cylinderPathIso _ _ _ _ _ _).comp (isOver_cylinderPathIso _ _ _ _ _ _).inv)))⟩

instance isCanonical_middleUnit : IsCanonical (middleUnit a b).hom :=
  ⟨((isOver_cylinderSumIso _ _ _ _).whiskerRight _).comp
    ((((isOver_cylinderSumIso _ _ _ _).whiskerLeft _).whiskerLeft _).comp
      (((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
        (isOver_cylinderPathIso _ _ _ _ _ _)))⟩

instance isCanonical_leftUnit : IsCanonical (leftUnit a b).hom :=
  ⟨(isOver_cylinderSumIso _ _ _ _).comp (isOver_cylinderPathIso _ _ _ _ _ _).inv⟩

instance isCanonical_rightUnit : IsCanonical (rightUnit a b).hom :=
  ⟨(isOver_cylinderSumIso _ _ _ _).comp (isOver_cylinderPathIso _ _ _ _ _ _).inv⟩

instance isCanonical_hexagonatorForward : IsCanonical (hexagonatorForward a b c).hom :=
  ⟨((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
    ((isOver_cylinderPathIso _ _ _ _ _ _).comp
      (((isOver_cylinderSumIso _ _ _ _).whiskerRight _).comp
        ((((isOver_cylinderSumIso _ _ _ _).whiskerLeft _).whiskerLeft _).comp
          (((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
            (isOver_cylinderPathIso _ _ _ _ _ _)))).inv)⟩

instance isCanonical_hexagonatorReverse : IsCanonical (hexagonatorReverse a b c).hom :=
  ⟨((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
    ((isOver_cylinderPathIso _ _ _ _ _ _).comp
      (((isOver_cylinderSumIso _ _ _ _).whiskerRight _).comp
        ((((isOver_cylinderSumIso _ _ _ _).whiskerLeft _).whiskerLeft _).comp
          (((isOver_cylinderPathIso _ _ _ _ _ _).whiskerLeft _).comp
            (isOver_cylinderPathIso _ _ _ _ _ _)))).inv)⟩

instance isCanonical_syllepsis : IsCanonical (syllepsis a b).hom :=
  ⟨(isOver_cylinderPathIso _ _ _ _ _ _).inv⟩

end Data

/-! ### The equations -/

section Equations

-- The pastings are long, so the search for their instances is long.
set_option synthInstance.maxSize 2000

variable (a b c e e' : BordismBicategory d)

/-- The equation (SM1) holds for bordisms with corners. -/
theorem sm₁ : SM1 a b c e e' := by
  unfold SM1
  exact IsCanonical.eq _ _

/-- The equation (SM2.i) holds for bordisms with corners. -/
theorem sm₂i : SM2i a b c := by
  unfold SM2i
  exact IsCanonical.eq _ _

/-- The equation (SM2.ii) holds for bordisms with corners. -/
theorem sm₂ii : SM2ii a b c := by
  unfold SM2ii
  exact IsCanonical.eq _ _

/-- The equation (SM3.i) holds for bordisms with corners. -/
theorem sm₃i : SM3i a b c e := by
  unfold SM3i
  exact IsCanonical.eq _ _

set_option synthInstance.maxHeartbeats 100000 in
/-- The equation (SM3.ii) holds for bordisms with corners. -/
theorem sm₃ii : SM3ii a b c e := by
  unfold SM3ii
  exact IsCanonical.eq _ _

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 20000 in
/-- The equation (SM4) holds for bordisms with corners. -/
theorem sm₄ : SM4 a b c e := by
  unfold SM4
  exact IsCanonical.eq _ _

/-- The equation (SM5) holds for bordisms with corners. -/
theorem sm₅ : SM5 a b c := by
  unfold SM5
  exact IsCanonical.eq _ _

/-- The equation (SM6.i) holds for bordisms with corners. -/
theorem sm₆i : SM6i a b c := by
  unfold SM6i
  exact IsCanonical.iso_eq _ _

/-- The equation (SM6.ii) holds for bordisms with corners. -/
theorem sm₆ii : SM6ii a b c := by
  unfold SM6ii
  exact IsCanonical.iso_eq _ _

/-- The equation (SM7) holds for bordisms with corners. -/
theorem sm₇ : SM7 a b := by
  unfold SM7
  exact IsCanonical.eq _ _

/-- The associator squares of bordisms with corners respect identities. -/
theorem associatorNat_id :
    associatorNat (𝟙 a) (𝟙 b) (𝟙 c) ≪≫
        whiskerLeftIso _ (tensorIso (CategoryTheory.Iso.refl _) (tensorId b c) ≪≫
          tensorId a (tensorObj b c)) =
      whiskerRightIso (tensorIso (tensorId a b) (CategoryTheory.Iso.refl _) ≪≫
        tensorId (tensorObj a b) c) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsCanonical.iso_eq _ _

/-- The left unitor squares of bordisms with corners respect identities. -/
theorem leftUnitorNat_id :
    leftUnitorNat (𝟙 a) =
      whiskerRightIso (tensorId (unit : BordismBicategory d) a) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsCanonical.iso_eq _ _

/-- The right unitor squares of bordisms with corners respect identities. -/
theorem rightUnitorNat_id :
    rightUnitorNat (𝟙 a) ≪≫ whiskerLeftIso _ (tensorId a (unit : BordismBicategory d)) =
      λ_ _ ≪≫ (ρ_ _).symm :=
  IsCanonical.iso_eq _ _

/-- The braiding squares of bordisms with corners respect identities. -/
theorem braidingNat_id :
    braidingNat (𝟙 a) (𝟙 b) ≪≫ whiskerLeftIso _ (tensorId b a) =
      whiskerRightIso (tensorId a b) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  IsCanonical.iso_eq _ _

end Equations

end Canon.BordismBicategory
