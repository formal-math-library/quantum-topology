/-
Images of pointings under pseudofunctors and a change of objects.
-/
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Invariance
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Valid and good images

A pointing of a bicategory `M` has images under pseudofunctors into the bicategory read by a
comparison. Changing the objects of a pointing along invertible 1-morphisms of `M` does not
change whether its image is valid, nor whether the image of a 2-morphism is good.

* `BraidedDualizability.RigidField.IsValidFrom`, `IsGoodFrom`: validity out of an object equal to
  the label of the vector spaces.
* `BraidedDualizability.RigidField.IsValid.of_postcompose`: validity is reflected.
* `BraidedDualizability.RigidField.isValidFrom_transport`, `isGoodFrom_transport`: the invariance.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u' w₂ w₂' u₂

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- Invertible 1-morphisms go to invertible ones. -/
theorem isInvertible_map {M : Type u₂} [Bicategory.{w₂, w₂'} M] (F : Pseudofunctor M B) {a b : M}
    {f : a ⟶ b} (hf : IsInvertible f) : IsInvertible (F.map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨F.map g, ⟨(F.mapId a).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp f g⟩,
    ⟨(F.mapComp g f).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId b⟩⟩

section Reflect

variable {x y : B} {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {q' : labelObj P C₀ (vectObj P C₀) ⟶ y}

/-- The inverse of an equivalence. -/
abbrev inverseEquivalence (w : Bicategory.Equivalence x y) : Bicategory.Equivalence y x :=
  Bicategory.Equivalence.mkOfAdjointifyCounit w.counit.symm w.unit.symm

/-- Composing with an equivalence and its inverse. -/
def cancelIso (w : Bicategory.Equivalence x y) (t : labelObj P C₀ (vectObj P C₀) ⟶ x) :
    (t ≫ w.hom) ≫ w.inv ≅ t :=
  α_ _ _ _ ≪≫ whiskerLeftIso t w.unit.symm ≪≫ ρ_ t

/-- Cancelling an equivalence is natural. -/
theorem cancelIso_naturality (w : Bicategory.Equivalence x y) (π : q ⟶ t) :
    (cancelIso w q).inv ≫ π ▷ w.hom ▷ w.inv ≫ (cancelIso w t).hom = π := by
  simp only [cancelIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  simp

/-- A pointing is valid when its composite with an equivalence is. -/
theorem IsValid.of_postcompose {π : q ⟶ t} (w : Bicategory.Equivalence x y)
    (ι : q ≫ w.hom ≅ q') {t'' : labelObj P C₀ (vectObj P C₀) ⟶ y} (e : t ≫ w.hom ≅ t'')
    (h : IsValid P C₀ R (ι.inv ≫ π ▷ w.hom ≫ e.hom)) : IsValid P C₀ R π := by
  have h₁ := ((h.comp_iso e.symm).postcompose (inverseEquivalence w)
    (whiskerRightIso ι.symm w.inv ≪≫ cancelIso w q)).comp_iso (cancelIso w t)
  convert h₁ using 1
  refine (cancelIso_naturality w π).symm.trans ?_
  simp [inverseEquivalence, Bicategory.Equivalence.mkOfAdjointifyCounit]

/-- A 2-morphism is good when its composite with an equivalence is. -/
theorem IsGood.of_postcompose {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'}
    (w : Bicategory.Equivalence x y) (ι : q ≫ w.hom ≅ q')
    {s s' : labelObj P C₀ (vectObj P C₀) ⟶ y} (e : t ≫ w.hom ≅ s) (e' : t' ≫ w.hom ≅ s')
    (h : IsGood P C₀ R (ι.inv ≫ π ▷ w.hom ≫ e.hom) (ι.inv ≫ σ ▷ w.hom ≫ e'.hom)
      (e.inv ≫ μ ▷ w.hom ≫ e'.hom)) : IsGood P C₀ R π σ μ := by
  have h₁ := ((((h.comp_iso e'.symm).iso_comp e).postcompose (inverseEquivalence w)
    (whiskerRightIso ι.symm w.inv ≪≫ cancelIso w q)).comp_iso (cancelIso w t')).iso_comp
      (cancelIso w t).symm
  have hμ : (cancelIso w t).inv ≫ μ ▷ w.hom ▷ w.inv ≫ (cancelIso w t').hom = μ := by
    simp only [cancelIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
    simp
  convert h₁ using 1
  · refine (cancelIso_naturality w π).symm.trans ?_
    simp [inverseEquivalence, Bicategory.Equivalence.mkOfAdjointifyCounit]
  · refine (cancelIso_naturality w σ).symm.trans ?_
    simp [inverseEquivalence, Bicategory.Equivalence.mkOfAdjointifyCounit]
  · refine hμ.symm.trans ?_
    simp [inverseEquivalence, Bicategory.Equivalence.mkOfAdjointifyCounit]

end Reflect

variable (P C₀ R) in
/-- A valid pointing out of an object equal to the label of the vector spaces. -/
def IsValidFrom {b x : B} (hb : labelObj P C₀ (vectObj P C₀) = b) {q t : b ⟶ x} (π : q ⟶ t) :
    Prop := by
  subst hb
  exact IsValid P C₀ R π

variable (P C₀ R) in
/-- A good 2-morphism out of an object equal to the label of the vector spaces. -/
def IsGoodFrom {b x : B} (hb : labelObj P C₀ (vectObj P C₀) = b) {q t t' : b ⟶ x} (π : q ⟶ t)
    (σ : q ⟶ t') (μ : t ⟶ t') : Prop := by
  subst hb
  exact IsGood P C₀ R π σ μ

section Transport

variable {M : Type u₂} [Bicategory.{w₂, w₂'} M] (F : Pseudofunctor M B)
  {b x y x' y' : M} {p : b ⟶ x} {q : b ⟶ y} {f g : x ⟶ y} {p' : b ⟶ x'} {q' : b ⟶ y'}
  {f' g' : x' ⟶ y'} {wx : x ⟶ x'} {wy : y ⟶ y'}

/-- The image of a pointing. -/
abbrev imagePointing (π : q ⟶ p ≫ f) : F.map q ⟶ F.map p ≫ F.map f :=
  F.map₂ π ≫ (F.mapComp p f).hom

/-- A pointing moved to other objects. -/
abbrev transportPointing (ip : p ≫ wx ≅ p') (iq : q ≫ wy ≅ q') (θ : f ≫ wy ≅ wx ≫ f')
    (π : q ⟶ p ≫ f) : q' ⟶ p' ≫ f' :=
  iq.inv ≫ π ▷ wy ≫ (α_ p f wy).hom ≫ p ◁ θ.hom ≫ (α_ p wx f').inv ≫ ip.hom ▷ f'

/-- The comparison of the two images of a moved 1-morphism. -/
def transportIso (ip : p ≫ wx ≅ p') (θ : f ≫ wy ≅ wx ≫ f') :
    (F.map p ≫ F.map f) ≫ F.map wy ≅ F.map p' ≫ F.map f' :=
  α_ _ _ _ ≪≫ whiskerLeftIso (F.map p)
      ((F.mapComp f wy).symm ≪≫ F.map₂Iso θ ≪≫ F.mapComp wx f') ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((F.mapComp p wx).symm ≪≫ F.map₂Iso ip) (F.map f')

/-- The comparison is natural. -/
theorem transportIso_naturality (ip : p ≫ wx ≅ p') (θ : f ≫ wy ≅ wx ≫ f')
    (θ' : g ≫ wy ≅ wx ≫ g') {μ : f ⟶ g} {μ' : f' ⟶ g'}
    (hμ : μ ▷ wy ≫ θ'.hom = θ.hom ≫ wx ◁ μ') :
    (transportIso F ip θ).inv ≫ (F.map p ◁ F.map₂ μ) ▷ F.map wy ≫
      (transportIso F ip θ').hom = F.map p' ◁ F.map₂ μ' := by
  rw [Iso.inv_comp_eq]
  have h := congrArg F.map₂ hμ
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc] at h
  have h' : F.map₂ μ ▷ F.map wy ≫ ((F.mapComp g wy).inv ≫ F.map₂ θ'.hom ≫
      (F.mapComp wx g').hom) = ((F.mapComp f wy).inv ≫ F.map₂ θ.hom ≫
        (F.mapComp wx f').hom) ≫ F.map wx ◁ F.map₂ μ' := by
    rw [← cancel_epi (F.mapComp f wy).hom, ← cancel_mono (F.mapComp wx g').inv]
    simpa using h
  simp only [transportIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  rw [associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc] at h' ⊢
  rw [h']
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange]

/-- The image of a moved pointing is the moved image. -/
theorem imagePointing_transport (ip : p ≫ wx ≅ p') (iq : q ≫ wy ≅ q')
    (θ : f ≫ wy ≅ wx ≫ f') (π : q ⟶ p ≫ f) :
    imagePointing F (transportPointing ip iq θ π) =
      ((F.mapComp q wy).symm ≪≫ F.map₂Iso iq).inv ≫ imagePointing F π ▷ F.map wy ≫
        (transportIso F ip θ).hom := by
  have h : F.map₂ (α_ p wx f').inv =
      (F.mapComp p (wx ≫ f')).hom ≫ F.map p ◁ (F.mapComp wx f').hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp p wx).inv ▷ F.map f' ≫ (F.mapComp (p ≫ wx) f').inv := by
    rw [← cancel_epi (F.map₂ (α_ p wx f').hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_associator]
    simp
  simp [imagePointing, transportPointing, transportIso, h]

/-- **Moving a pointing does not change whether its image is valid.** -/
theorem isValidFrom_transport (hb : labelObj P C₀ (vectObj P C₀) = F.obj b)
    (hwy : IsInvertible wy) (ip : p ≫ wx ≅ p') (iq : q ≫ wy ≅ q') (θ : f ≫ wy ≅ wx ≫ f')
    (π : q ⟶ p ≫ f) :
    IsValidFrom P C₀ R hb (imagePointing F (transportPointing ip iq θ π)) ↔
      IsValidFrom P C₀ R hb (imagePointing F π) := by
  rw [imagePointing_transport]
  obtain ⟨w, hw⟩ := isInvertible_iff_exists_equivalence.1 (isInvertible_map F hwy)
  have key : ∀ {b₀ : B} (hb₀ : labelObj P C₀ (vectObj P C₀) = b₀) {q₁ t : b₀ ⟶ F.obj y}
      {q₂ t₂ : b₀ ⟶ F.obj y'} (π₁ : q₁ ⟶ t) (i : q₁ ≫ F.map wy ≅ q₂) (e : t ≫ F.map wy ≅ t₂),
      IsValidFrom P C₀ R hb₀ (i.inv ≫ π₁ ▷ F.map wy ≫ e.hom) ↔ IsValidFrom P C₀ R hb₀ π₁ := by
    rw [← hw]
    rintro _ rfl q₁ t q₂ t₂ π₁ i e
    change IsValid P C₀ R _ ↔ IsValid P C₀ R _
    exact ⟨IsValid.of_postcompose w i e, fun h => by
      simpa using (h.postcompose w i).comp_iso e⟩
  exact key hb _ _ _

/-- **Moving pointings does not change whether the image of a 2-morphism is good.** -/
theorem isGoodFrom_transport (hb : labelObj P C₀ (vectObj P C₀) = F.obj b)
    (hwy : IsInvertible wy) (ip : p ≫ wx ≅ p') (iq : q ≫ wy ≅ q') (θ : f ≫ wy ≅ wx ≫ f')
    (θ' : g ≫ wy ≅ wx ≫ g') (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g) {μ : f ⟶ g} {μ' : f' ⟶ g'}
    (hμ : μ ▷ wy ≫ θ'.hom = θ.hom ≫ wx ◁ μ') :
    IsGoodFrom P C₀ R hb (imagePointing F (transportPointing ip iq θ π))
        (imagePointing F (transportPointing ip iq θ' σ)) (F.map p' ◁ F.map₂ μ') ↔
      IsGoodFrom P C₀ R hb (imagePointing F π) (imagePointing F σ) (F.map p ◁ F.map₂ μ) := by
  rw [imagePointing_transport, imagePointing_transport, ← transportIso_naturality F ip θ θ' hμ]
  obtain ⟨w, hw⟩ := isInvertible_iff_exists_equivalence.1 (isInvertible_map F hwy)
  have key : ∀ {b₀ : B} (hb₀ : labelObj P C₀ (vectObj P C₀) = b₀) {q₁ t t' : b₀ ⟶ F.obj y}
      {q₂ t₂ t₂' : b₀ ⟶ F.obj y'} (π₁ : q₁ ⟶ t) (σ₁ : q₁ ⟶ t') (ν : t ⟶ t')
      (i : q₁ ≫ F.map wy ≅ q₂) (e : t ≫ F.map wy ≅ t₂) (e' : t' ≫ F.map wy ≅ t₂'),
      IsGoodFrom P C₀ R hb₀ (i.inv ≫ π₁ ▷ F.map wy ≫ e.hom) (i.inv ≫ σ₁ ▷ F.map wy ≫ e'.hom)
          (e.inv ≫ ν ▷ F.map wy ≫ e'.hom) ↔ IsGoodFrom P C₀ R hb₀ π₁ σ₁ ν := by
    rw [← hw]
    rintro _ rfl q₁ t t' q₂ t₂ t₂' π₁ σ₁ ν i e e'
    change IsGood P C₀ R _ _ _ ↔ IsGood P C₀ R _ _ _
    exact ⟨IsGood.of_postcompose w i e e', fun h => by
      simpa using ((h.postcompose w i).comp_iso e').iso_comp e.symm⟩
  exact key hb _ _ _ _ _ _

end Transport

end BraidedDualizability.RigidField

end
