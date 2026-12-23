/-
Relabelled presentations of the 3-category of finite tensor categories.
-/
import Canon.Lemmas.HigherCat.GammaLevelwise
import Canon.Lemmas.TensorCat.TC.IsTCTarget
import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.UnitLifts
import Canon.TensorCat.TC.Presentation.Proofs.Transport

/-!
# Relabelled presentations

The labels of a presentation of the 3-category of finite tensor categories can be carried along a
levelwise weak equivalence, and lifted along a levelwise trivial fibration; in both cases the new
labels are a presentation.

## Main results

* `FusionFieldTheory.presentationOfImage`, `FusionFieldTheory.exists_presentation_of_image`: the
  images of the labels of a presentation along a levelwise weak equivalence are a presentation.
* `FusionFieldTheory.presentationOfLifts`: labels over those of a presentation along a
  levelwise trivial fibration are a presentation.
* `FusionFieldTheory.exists_lifts_two_three`: lifts of the labels of the higher cells.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Bicategory
open TensorCat (oneHom twoHom FinTensorCat FinBimodCat TCPresentation)
open BraidedDualizability.Transport (IsLevelTrivialFibration IsCompleteEquivalence
  exists_label_of_fibration isEquivalentObj_named isHomotopyDiscrete_of_source
  isHomotopyDiscrete_of_target isCompositeArrow_of_mapOfEq)
open BraidedDualizability.FFT (exists_lifts)
open FusionFieldTheory.Transport (IsImage oneMap twoMap threeMap)

noncomputable section

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {φ : A ⟶ A'}

/-- Along a levelwise weak equivalence of symmetric monoidal complete 3-fold Segal spaces the
images of the labels of a presentation are the labels of one. -/
def presentationOfImage (hφ : ∀ M, IsWeakEquivalence ((φ.app (1 : ℕ)).app M))
    (hA' : IsSymmetricMonoidalComplete A') (Q : TCPresentation k A)
    {obj' : FinTensorCat.{w, w, w + 1} k → (A'.obj (1 : ℕ)).Obj}
    {one' : ∀ {C D}, FinBimodCat k C D → (oneHom (A'.obj (1 : ℕ)) (obj' C) (obj' D)).Obj}
    {two' : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).Obj}
    {three' : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).homSpace (two' f) (two' g)).Obj}
    (L : IsImage φ Q.obj @Q.one @Q.two @Q.three obj' @one' @two' @three') :
    TCPresentation k A' := by
  have h₀ : IsCompleteEquivalence (φ.app (1 : ℕ)) := ⟨Q.complete, hA'.2 _, hφ⟩
  have h₁ : ∀ C D, IsCompleteEquivalence (oneMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D)) :=
    fun C D => h₀.homSpaceMapOfEq _ _
  have h₂ : ∀ {C D} (M N : FinBimodCat k C D),
      IsCompleteEquivalence (twoMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D) (L.one M) (L.one N)) :=
    fun M N => (h₁ _ _).homSpaceMapOfEq _ _
  have h₃ : ∀ {C D} {M N : FinBimodCat k C D} (f g : M ⟶ N), IsCompleteEquivalence
      (threeMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D) (L.one M) (L.one N) (L.two f) (L.two g)) :=
    fun f g => (h₂ _ _).homSpaceMapOfEq _ _
  exact {
    monoidal := hA'
    obj := obj'
    one := one'
    two := two'
    three := three'
    one_regular := fun C => by
      rw [← L.one]
      exact objMap_homSpaceMapOfEq_idHom (φ.app (1 : ℕ)) (L.obj C) ▸
        isEquivalentObj_objMap _ (Q.one_regular C)
    composition := fun B C D => L.composition B C D (Q.composition B C D)
    cells := ⟨h₀.exists_label L.obj Q.obj_essSurj, (h₁ _ _).exists_label L.one Q.one_essSurj,
      (h₂ _ _).exists_label L.two Q.two_essSurj, (h₃ _ _).exists_label L.three Q.three_surjective,
      Iff.trans ⟨h₀.isEquivalentObj_of_named L.obj, isEquivalentObj_named L.obj⟩ Q.obj_equiv_iff,
      Iff.trans ⟨(h₁ _ _).isEquivalentObj_of_named L.one, isEquivalentObj_named L.one⟩
        Q.one_equiv_iff,
      Iff.trans ⟨(h₂ _ _).isEquivalentObj_of_named L.two, isEquivalentObj_named L.two⟩
        Q.two_equiv_iff,
      fun η θ h => Q.three_injective η θ ((h₃ _ _).isEquivalentObj_of_named L.three h),
      fun f g => isHomotopyDiscrete_of_source ((h₃ f g).2.2 _) (Q.three_discrete f g)⟩
    two_id := fun M => by
      rw [← L.two]
      exact objMap_homSpaceMapOfEq_idHom (oneMap (φ.app (1 : ℕ)) (L.obj _) (L.obj _)) (L.one M) ▸
        isEquivalentObj_objMap _ (Q.two_id M)
    three_id := fun f => by
      rw [← L.three]
      exact objMap_homSpaceMapOfEq_idHom
        (twoMap (φ.app (1 : ℕ)) (L.obj _) (L.obj _) (L.one _) (L.one _)) (L.two f) ▸
        isEquivalentObj_objMap _ (Q.three_id f)
    three_hcomp := fun M N R => L.hcomp M N R (Q.three_hcomp M N R)
    three_comp := fun η θ => L.comp η θ (Q.three_comp η θ)
    product := L.product hA'.1 Q.product
    isTC := Q.isTC.target φ (isWeakEquivalence_app_of_one φ (fun K => (Q.monoidal.2 _).2.1 K.unop)
      (fun K => (hA'.2 _).2.1 K.unop) Q.monoidal.1.2 hA'.1.2 hφ) fun m K => (hA'.2 m).2.1 K.unop }

/-- A presentation goes along a levelwise weak equivalence of symmetric monoidal complete 3-fold
Segal spaces, with any names of the images of the labels of objects. -/
theorem exists_presentation_of_image (hφ : ∀ M, IsWeakEquivalence ((φ.app (1 : ℕ)).app M))
    (hA' : IsSymmetricMonoidalComplete A') (Q : TCPresentation k A)
    {obj' : FinTensorCat.{w, w, w + 1} k → (A'.obj (1 : ℕ)).Obj}
    (h : ∀ C, objMap (φ.app (1 : ℕ)) (Q.obj C) = obj' C) :
    ∃ Q' : TCPresentation k A', Q'.obj = obj' := by
  obtain ⟨one', h₁⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (A'.obj (1 : ℕ)) (obj' C) (obj' D)).Obj, ∀ {C D} (M : FinBimodCat k C D),
      objMap (oneMap (φ.app (1 : ℕ)) (h C) (h D)) (Q.one M) = o M := ⟨_, fun _ => rfl⟩
  obtain ⟨two', three', L⟩ := IsImage.exists_of_one (two := @Q.two) (three := @Q.three) h h₁
  exact ⟨presentationOfImage hφ hA' Q L, rfl⟩

/-- Labels over those of a presentation along a levelwise trivial fibration are the labels of a
presentation. -/
def presentationOfLifts (hφ : ∀ m, IsLevelTrivialFibration (φ.app m))
    (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A')
    {obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {C D}, FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj}
    {two : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj}
    {three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj}
    (L : IsImage φ obj @one @two @three P.obj @P.one @P.two @P.three) : TCPresentation k A := by
  have h₁ : ∀ C D, IsLevelTrivialFibration (oneMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D)) :=
    fun C D => (hφ _).homSpaceMapOfEq _ _
  have h₂ : ∀ {C D} (M N : FinBimodCat k C D),
      IsLevelTrivialFibration (twoMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D) (L.one M) (L.one N)) :=
    fun M N => (h₁ _ _).homSpaceMapOfEq _ _
  have h₃ : ∀ {C D} {M N : FinBimodCat k C D} (f g : M ⟶ N), IsLevelTrivialFibration
      (threeMap (φ.app (1 : ℕ)) (L.obj C) (L.obj D) (L.one M) (L.one N) (L.two f) (L.two g)) :=
    fun f g => (h₂ _ _).homSpaceMapOfEq _ _
  exact {
    monoidal := hA
    obj := obj
    one := one
    two := two
    three := three
    one_regular := fun C => ((h₁ C C).isEquivalentObj_iff (L.one _)
      (objMap_homSpaceMapOfEq_idHom _ (L.obj C))).1 (P.one_regular C)
    composition := fun B C D => L.composition_of_image B C D (hφ _) (P.composition B C D)
    cells := ⟨exists_label_of_fibration L.obj (hφ _) P.obj_essSurj,
      exists_label_of_fibration L.one (h₁ _ _) P.one_essSurj,
      exists_label_of_fibration L.two (h₂ _ _) P.two_essSurj,
      exists_label_of_fibration L.three (h₃ _ _) P.three_surjective,
      ((hφ _).isEquivalentObj_iff (L.obj _) (L.obj _)).symm.trans P.obj_equiv_iff,
      ((h₁ _ _).isEquivalentObj_iff (L.one _) (L.one _)).symm.trans P.one_equiv_iff,
      ((h₂ _ _).isEquivalentObj_iff (L.two _) (L.two _)).symm.trans P.two_equiv_iff,
      fun η θ h => P.three_injective η θ (isEquivalentObj_named L.three h),
      fun f g => isHomotopyDiscrete_of_target ((h₃ f g).isWeakEquivalence_app _)
        (P.three_discrete f g)⟩
    two_id := fun M => ((h₂ M M).isEquivalentObj_iff (L.two _)
      (objMap_homSpaceMapOfEq_idHom _ (L.one M))).1 (P.two_id M)
    three_id := fun f => ((h₃ f f).isEquivalentObj_iff (L.three _)
      (objMap_homSpaceMapOfEq_idHom _ (L.two f))).1 (P.three_id f)
    three_hcomp := fun M N R => L.hcomp_of_image (hφ _) M N R (P.three_hcomp M N R)
    three_comp := fun η θ => L.comp_of_image (hφ _) η θ (P.three_comp η θ)
    product := L.product_of_image hφ hA P.monoidal P.product
    isTC := P.isTC.source φ (fun m => (hφ m).isWeakEquivalence_app) fun m K => (hA.2 m).2.1 K.unop }

/-- The labels of bimodule functors and transformations of a presentation lift along a levelwise
trivial fibration over given lifts of the other labels, one functor label prescribed. -/
theorem exists_lifts_two_three (t : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (P : TCPresentation k A') {obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj}
    (hobj : ∀ C, objMap (φ.app (1 : ℕ)) (obj C) = P.obj C)
    {one : ∀ {C D}, FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj}
    (hone : ∀ {C D} (M : FinBimodCat k C D),
      objMap (oneMap (φ.app (1 : ℕ)) (hobj C) (hobj D)) (one M) = P.one M)
    {C₀ D₀ : FinTensorCat.{w, w, w + 1} k} {M₀ N₀ : FinBimodCat k C₀ D₀} (f₀ : M₀ ⟶ N₀)
    (G : (twoHom (A.obj (1 : ℕ)) (one M₀) (one N₀)).Obj)
    (hG : objMap (twoMap (φ.app (1 : ℕ)) (hobj C₀) (hobj D₀) (hone M₀) (hone N₀)) G = P.two f₀) :
    ∃ (two : ∀ {C D} {M N : FinBimodCat k C D},
        (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
      (three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
        (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj),
      IsImage φ obj @one @two @three P.obj @P.one @P.two @P.three ∧ two f₀ = G := by
  have t₂ : ∀ {C D} (M N : FinBimodCat k C D), IsLevelTrivialFibration
      (twoMap (φ.app (1 : ℕ)) (hobj C) (hobj D) (hone M) (hone N)) :=
    fun M N => (t.homSpaceMapOfEq (hobj _) (hobj _)).homSpaceMapOfEq (hone M) (hone N)
  obtain ⟨two, htwo, hu⟩ : ∃ o : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj,
      (∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N),
        objMap (twoMap (φ.app (1 : ℕ)) (hobj C) (hobj D) (hone M) (hone N)) (o f) = P.two f) ∧
      o f₀ = G := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ (C D : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k C D), M ⟶ N =>
        objMap (twoMap (φ.app (1 : ℕ)) (hobj i.1) (hobj i.2.1) (hone i.2.2.1) (hone i.2.2.2.1)))
      (fun i => (t₂ i.2.2.1 i.2.2.2.1).exists_objMap_eq) (fun i => P.two i.2.2.2.2)
      ⟨_, _, _, _, f₀⟩ G hG
    exact ⟨fun f => o ⟨_, _, _, _, f⟩, fun f => ho ⟨_, _, _, _, f⟩, hu⟩
  have t₃ : ∀ {C D} {M N : FinBimodCat k C D} (f g : M ⟶ N), IsLevelTrivialFibration
      (threeMap (φ.app (1 : ℕ)) (hobj C) (hobj D) (hone M) (hone N) (htwo f) (htwo g)) :=
    fun f g => (t₂ _ _).homSpaceMapOfEq _ _
  exact ⟨two, fun η => ((t₃ _ _).exists_objMap_eq (P.three η)).choose,
    ⟨hobj, hone, htwo, fun η => ((t₃ _ _).exists_objMap_eq (P.three η)).choose_spec⟩, hu⟩

end FusionFieldTheory
