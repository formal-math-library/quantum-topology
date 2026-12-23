import Canon.RingTheory.CompleteIntersection.NumericalCriterion.Sanity

noncomputable section

universe u v

namespace Algebra.NumericalCriterionAgreement

open CategoryTheory IsLocalRing

section Objects

variable (O : Type u) [CommRing O] (A : Type v) [CommRing A] [Algebra O A]

/-- The printed object condition of `C_O` over a local ring `O` with residue field `k`: `A` is a
local ring, noetherian, complete and Hausdorff for `𝔪_A`, its structure map `O → A` is local,
and the induced map `k → A/𝔪_A` is bijective.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5, opening, p. 137, prose. -/
def IsPrintedObject [IsLocalRing O] : Prop :=
  ∃ _ : IsLocalRing A, IsNoetherianRing A ∧ IsAdicComplete (maximalIdeal A) A ∧
    ∃ _ : IsLocalHom (algebraMap O A), Function.Bijective (ResidueField.map (algebraMap O A))

/-- For local `O` and `A`, the map `O → A/𝔪_A` is surjective exactly when the structure map is
local and the induced map `k → A/𝔪_A` is bijective. -/
theorem surjective_residue_iff [IsLocalRing O] [IsLocalRing A] :
    (Function.Surjective fun x : O ↦ Ideal.Quotient.mk (maximalIdeal A) (algebraMap O A x)) ↔
      ∃ _ : IsLocalHom (algebraMap O A),
        Function.Bijective (ResidueField.map (algebraMap O A)) :=
  surjective_mk_algebraMap_iff O A

/-- For local `O`, `A` is an object of `C_O` in the sense of the module (`IsCompleteLocalNoetherian`)
exactly when it satisfies the printed object condition `IsPrintedObject`, with residue field `k`. -/
theorem isCompleteLocalNoetherian_iff [IsLocalRing O] :
    IsCompleteLocalNoetherian O A ↔ IsPrintedObject O A :=
  NumericalCriterionSanity.isCompleteLocalNoetherian_iff_bijective_residueField_map O A

end Objects

section Augmented

variable {O : Type u} [CommRing O]

/-- The printed object of `C_O^•`: a pair `(A, π_A)` where `A` is an object of `C_O` and
`π_A : A → O` is a surjective `O`-algebra map.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, p. 138, prose. -/
def IsPrintedAugmentedRing {A : Type v} [CommRing A] [Algebra O A] (π : A →ₐ[O] O) : Prop :=
  IsCompleteLocalNoetherian O A ∧ Function.Surjective π

/-- The printed morphism of `C_O^•` from `(A, π_A)` to `(B, π_B)`: a map of `C_O` (an
`O`-algebra map, as in §2.6) that is a local ring homomorphism and satisfies `π_B ∘ f = π_A`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, p. 138, prose. -/
def IsPrintedMorphism {A B : Type v} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    (πA : A →ₐ[O] O) (πB : B →ₐ[O] O) (f : A →ₐ[O] B) : Prop :=
  IsLocalHom (f : A →+* B) ∧ πB.comp f = πA

/-- An augmentation is a retraction of the structure map: `π_A (r · 1) = r`. -/
theorem augmentation_algebraMap {A : Type v} [CommRing A] [Algebra O A] (π : A →ₐ[O] O)
    (r : O) : π (algebraMap O A r) = r :=
  π.commutes r

/-- Every augmentation `π : A → O` is surjective, being a retraction of `O → A`. -/
theorem surjective_augmentation {A : Type v} [CommRing A] [Algebra O A] (π : A →ₐ[O] O) :
    Function.Surjective π :=
  fun r ↦ ⟨algebraMap O A r, augmentation_algebraMap π r⟩

/-- Surjectivity of the augmentation is automatic: `(A, π)` is a printed augmented ring exactly
when `A` is an object of `C_O`. -/
theorem isPrintedAugmentedRing_iff {A : Type v} [CommRing A] [Algebra O A] (π : A →ₐ[O] O) :
    IsPrintedAugmentedRing π ↔ IsCompleteLocalNoetherian O A :=
  ⟨And.left, fun h ↦ ⟨h, surjective_augmentation π⟩⟩

/-- The augmentation `π_A` of every object of `C_O^•` is surjective, being a retraction of the
structure map `O → A`. -/
theorem surjective_hom (X : AugmentedCompleteLocalAlgCat O) :
    Function.Surjective X.obj.hom.hom :=
  surjective_augmentation X.obj.hom.hom

/-- Every object of `C_O^•` is a printed augmented ring. -/
theorem isPrintedAugmentedRing (X : AugmentedCompleteLocalAlgCat O) :
    IsPrintedAugmentedRing X.obj.hom.hom :=
  ⟨X.property, surjective_hom X⟩

/-- The base ring `O` is local as soon as `C_O^•` has an object, so the hypothesis ⸢`O` local⸣
costs nothing in statements about `C_O^•`. -/
theorem isLocalRing_base (X : AugmentedCompleteLocalAlgCat O) : IsLocalRing O :=
  by_contra fun h ↦ (NumericalCriterionSanity.isEmpty_augmentedCompleteLocalAlgCat h).false X

/-- The augmentation of every object of `C_O^•` is a local ring homomorphism. -/
theorem isLocalHom_augmentation (X : AugmentedCompleteLocalAlgCat O) :
    IsLocalHom (X.obj.hom.hom : X.obj.left →+* O) := by
  have := X.property.isLocalRing
  have : Nontrivial O := (algebraMap O X.obj.left).domain_nontrivial
  exact IsLocalHom.of_surjective _ (surjective_hom X)

/-- Every morphism of `C_O^•` commutes with the augmentations: `π_Y ∘ f = π_X`. -/
theorem augmentation_comp {X Y : AugmentedCompleteLocalAlgCat O} (f : X ⟶ Y) :
    Y.obj.hom.hom.comp f.hom.left.hom = X.obj.hom.hom :=
  congrArg CommAlgCat.Hom.hom (Over.w f.hom)

/-- Every morphism of `C_O^•` is a local ring homomorphism. No hypothesis on `O` is needed. -/
theorem isLocalHom_hom {X Y : AugmentedCompleteLocalAlgCat O} (f : X ⟶ Y) :
    IsLocalHom (f.hom.left.hom : X.obj.left →+* Y.obj.left) :=
  NumericalCriterionSanity.isLocalHom_hom f

/-- For local `O`, every morphism of `C_O^•` is a local ring homomorphism. -/
theorem isLocalHom_hom_of_isLocalRing [IsLocalRing O] {X Y : AugmentedCompleteLocalAlgCat O}
    (f : X ⟶ Y) : IsLocalHom (f.hom.left.hom : X.obj.left →+* Y.obj.left) :=
  isLocalHom_hom f

/-- Every morphism of `C_O^•` is a printed morphism. -/
theorem isPrintedMorphism_hom {X Y : AugmentedCompleteLocalAlgCat O} (f : X ⟶ Y) :
    IsPrintedMorphism X.obj.hom.hom Y.obj.hom.hom f.hom.left.hom :=
  ⟨isLocalHom_hom f, augmentation_comp f⟩

/-- The morphisms of `C_O^•` are exactly the printed morphisms: `O`-algebra maps that are local
and compatible with the augmentations. -/
def homEquiv (X Y : AugmentedCompleteLocalAlgCat O) :
    (X ⟶ Y) ≃
      {f : X.obj.left →ₐ[O] Y.obj.left // IsPrintedMorphism X.obj.hom.hom Y.obj.hom.hom f} where
  toFun g := ⟨g.hom.left.hom, isPrintedMorphism_hom g⟩
  invFun f := ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom f.1) (by
    ext x
    exact DFunLike.congr_fun f.2.2 x))
  left_inv g := by
    ext x
    rfl
  right_inv f := rfl

/-- `homEquiv` sends a morphism to its underlying `O`-algebra map. -/
theorem homEquiv_apply_coe {X Y : AugmentedCompleteLocalAlgCat O} (g : X ⟶ Y) :
    (homEquiv X Y g : X.obj.left →ₐ[O] Y.obj.left) = g.hom.left.hom :=
  rfl

end Augmented

end Algebra.NumericalCriterionAgreement
