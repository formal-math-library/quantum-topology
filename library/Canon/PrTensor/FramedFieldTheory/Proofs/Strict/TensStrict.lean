import Canon.BraidedDualizability.TensExistence.Proofs
import Canon.PrTensor.FramedFieldTheory
import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.BrTensStrict

/-!
# Presentations of the Morita 3-category strict at a unit

Labels lift along the first evaluation of the space of paths, the unit object and its identity
1-morphism to paths that end at a unit and at its identity arrow; their images along the second
evaluation are a presentation of the same space that is strict at that unit.

## Main results

* `BraidedDualizability.FFT.exists_isStrictAtUnit`: every presented space has such a
  presentation.
* `BraidedDualizability.FFT.exists_isStrictAtUnit_of_image`: named images along a levelwise
  weak equivalence.
* `BraidedDualizability.FFT.exists_strict_tens`: a symmetric monoidal complete 3-fold Segal space
  with such a presentation exists.
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat PrTensor
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace BraidedDualizability.FFT

open Transport

variable {k : Type u} [Field k]

/-- Along a levelwise weak homotopy equivalence of symmetric monoidal complete 3-fold Segal
spaces named images of the labels are a presentation, strict at a unit at which they are. -/
theorem exists_isStrictAtUnit_of_image {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (φ : A ⟶ A') (obj' : TensCat k → (A'.obj (1 : ℕ)).Obj)
    (one' : ∀ {C D : TensCat k}, BimodCatB C D →
      Obj (n := 1 + 1) ((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)))
    (two' : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) → Obj (n := 0 + 1)
      (((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).homSpace (one' M) (one' N)))
    (three' : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}, (f ⟶ g) →
      ((((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).homSpace (one' M) (one' N)).homSpace
        (two' f) (two' g)).Obj)
    (hφ : ∀ m M, IsWeakEquivalence ((φ.app m).app M))
    (hA' : IsSymmetricMonoidalComplete A') (hM : IsMoritaPr k 1 A') (P : TensLabels k A)
    (hobj : ∀ C, objMap (φ.app (1 : ℕ)) (P.obj C) = obj' C)
    (hone : ∀ {C D : TensCat k} (M : BimodCatB C D),
      objMap (m := 1 + 1) (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (P.one M) = one' M)
    (htwo : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
      objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D))
        (hone M) (hone N)) (P.two f) = two' f)
    (hthree : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
      objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D))
        (hone M) (hone N)) (htwo f) (htwo g)) (P.three η) = three' η)
    (e : (A'.obj (0 : ℕ)).Obj)
    (hu : TensPresentation.IsStrictAtUnit.IsUnitCellsAt A' e (obj' (BrTensCat.vect k).toTensCat)
      (one' (TensPresentation.unitBimod k))) :
    ∃ P' : TensPresentation k A', P'.IsStrictAtUnit e :=
  have h₀ : IsCompleteEquivalence (φ.app (1 : ℕ)) := ⟨P.monoidal.2 _, hA'.2 _, hφ _⟩
  have h₁ := fun C D : TensCat k => IsCompleteEquivalence.homSpaceMapOfEq h₀ (hobj C) (hobj D)
  have h₂ := fun (C D : TensCat k) (M N : BimodCatB C D) =>
    IsCompleteEquivalence.homSpaceMapOfEq (h₁ C D) (hone M) (hone N)
  have h₃ := fun (C D : TensCat k) (M N : BimodCatB C D) (f g : M ⟶ N) =>
    IsCompleteEquivalence.homSpaceMapOfEq (h₂ C D M N) (htwo f) (htwo g)
  ⟨TensLabels.presentation {
     obj := obj'
     one := @one'
     two := @two'
     three := @three'
     obj_essSurj := IsCompleteEquivalence.exists_label hobj h₀ P.obj_essSurj
     one_essSurj := fun {C D} => IsCompleteEquivalence.exists_label hone (h₁ C D) P.one_essSurj
     two_essSurj := fun {C D M N} =>
       IsCompleteEquivalence.exists_label htwo (h₂ C D M N) P.two_essSurj
     three_surjective := fun {C D M N f g} =>
       IsCompleteEquivalence.exists_label hthree (h₃ C D M N f g) P.three_surjective
     three_injective := fun {C D M N f g} η θ h => P.three_injective η θ
       (IsCompleteEquivalence.isEquivalentObj_of_named hthree (h₃ C D M N f g) h)
     three_discrete := fun {C D M N} f g =>
       isHomotopyDiscrete_of_source ((h₃ C D M N f g).2.2 _) (P.three_discrete f g)
     labelsIdentities := TensPresentation.labelsIdentities_objMap φ P.obj @P.one @P.two @P.three
       obj' @one' @two' @three' hobj @hone @htwo @hthree P.labelsIdentities
     matchesComposition := TensPresentation.matchesComposition_objMap φ P.obj @P.one @P.two
       @P.three obj' @one' @two' @three' hobj @hone @htwo @hthree (hA'.2 _) P.matchesComposition
     monoidal := hA'
     obj_vect := hobj _ ▸ isUnitObj_objMap φ hA'.1 P.obj_vect
     matchesProduct := TensPresentation.matchesProduct_objMap φ P.obj @P.one @P.two @P.three obj'
       @one' @two' @three' hobj @hone @htwo @hthree hA'.1 P.matchesProduct } hM, hu⟩

/-- Every presented space has a presentation strict at one of its units. -/
theorem exists_isStrictAtUnit {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) :
    ∃ (P' : TensPresentation k A) (e : (A.obj (0 : ℕ)).Obj), P'.IsStrictAtUnit e := by
  have hA := P.monoidal
  have hB := isSymmetricMonoidalComplete_pathsGamma hA
  have t := fun m => isLevelTrivialFibration_evGamma hA m 0
  obtain ⟨e, he⟩ := P.obj_vect.2
  obtain ⟨p, hp₀, hp₁⟩ := exists_path hA
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he).symm)
  -- lift the objects, the unit to the chosen path
  obtain ⟨obj, hobj, hu₀⟩ := exists_lifts
    (fun _ : TensCat k => objMap ((evGamma A 0).app (1 : ℕ))) (fun _ => (t _).exists_objMap_eq)
    P.obj (BrTensCat.vect k).toTensCat p hp₀
  obtain ⟨obj', hobj'⟩ : ∃ o : TensCat k → (A.obj (1 : ℕ)).Obj,
      ∀ C, objMap ((evGamma A 1).app (1 : ℕ)) (obj C) = o C := ⟨_, fun _ => rfl⟩
  -- lift the 1-morphisms, the identity of the unit to an arrow ending at an identity
  obtain ⟨L, hL₀, hL₁⟩ := exists_arrow_named (isPairFibration_evGamma hA (1 : ℕ))
    (hA.2 _) (hA.2 _)
    (obj (BrTensCat.vect k).toTensCat) (hobj (BrTensCat.vect k).toTensCat) (hobj' _)
    (P.labelsIdentities.1 (BrTensCat.vect k).toTensCat)
  obtain ⟨one, hone, hu₁⟩ : ∃ o : ∀ {C D : TensCat k}, BimodCatB C D →
      Obj (n := 1 + 1) (((pathsGamma A).obj (1 : ℕ)).homSpace (obj C) (obj D)),
      (∀ {C D : TensCat k} (M : BimodCatB C D),
        objMap (m := 1 + 1) (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj C) (hobj D))
          (o M) = P.one M) ∧ o (TensPresentation.unitBimod k) = L := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ C D : TensCat k, BimodCatB C D =>
        objMap (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj i.1) (hobj i.2.1)))
      (fun i => ((t _).homSpaceMapOfEq _ _).exists_objMap_eq) (fun i => P.one i.2.2)
      ⟨_, _, TensPresentation.unitBimod k⟩ L hL₀
    exact ⟨fun {C D} M => o ⟨C, D, M⟩, fun {C D} M => ho ⟨C, D, M⟩, hu⟩
  obtain ⟨one', hone'⟩ : ∃ o : ∀ {C D : TensCat k}, BimodCatB C D →
      Obj (n := 1 + 1) ((A.obj (1 : ℕ)).homSpace (obj' C) (obj' D)),
      ∀ {C D : TensCat k} (M : BimodCatB C D),
        objMap (m := 1 + 1) (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) (hobj' C) (hobj' D))
          (one M) = o M :=
    ⟨fun {_ _} _ => _, fun _ => rfl⟩
  -- 2- and 3-morphisms
  have t₂ := fun (C D : TensCat k) (M N : BimodCatB C D) =>
    (((t (1 : ℕ)).homSpaceMapOfEq (hobj C) (hobj D)).homSpaceMapOfEq (hone M) (hone N))
  obtain ⟨two, htwo⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) →
      Obj (n := 0 + 1)
        ((((pathsGamma A).obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)),
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
        objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ))
          (hobj C) (hobj D)) (hone M) (hone N)) (o f) = P.two f :=
    ⟨fun {_ _ _ _} _ => _, fun {C D M N} f =>
      ((t₂ C D M N).exists_objMap_eq (P.two f)).choose_spec⟩
  obtain ⟨three, hthree⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → (((((pathsGamma A).obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M)
        (one N)).homSpace (two f) (two g)).Obj,
      ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ))
          (hobj C) (hobj D)) (hone M) (hone N)) (htwo f) (htwo g)) (o η) = P.three η :=
    ⟨fun {_ _ _ _ _ _} _ => _, fun {C D M N f g} η =>
      (((t₂ C D M N).homSpaceMapOfEq (htwo f) (htwo g)).exists_objMap_eq
        (P.three η)).choose_spec⟩
  let Q := tensLabelsOfLifts (evGamma A 0) t hB P.toTensLabels hobj @hone @htwo @hthree
  obtain ⟨two', htwo'⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) →
      Obj (n := 0 + 1) (((A.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).homSpace (one' M) (one' N)),
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
        objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ))
          (hobj' C) (hobj' D)) (hone' M) (hone' N)) (two f) = o f :=
    ⟨fun {_ _ _ _} _ => _, fun _ => rfl⟩
  obtain ⟨P', hP'⟩ := exists_isStrictAtUnit_of_image (evGamma A 1) obj' @one' @two' _
    (fun _ M => (isLevelTrivialFibration_evGamma hA _ 1).isWeakEquivalence_app M) hA P.isMoritaPr Q
    hobj' @hone' @htwo' (fun _ => rfl) e
    ⟨((hobj' _).symm.trans (congrArg (objMap _) hu₀)).trans hp₁,
      ((hone' _).symm.trans (congrArg (objMap _) hu₁)).trans hL₁⟩
  exact ⟨P', e, hP'⟩

variable (k) in
/-- A symmetric monoidal complete 3-fold Segal space presented as the Morita 3-category of tensor
categories strictly at a unit exists. -/
theorem exists_strict_tens :
    ∃ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
      (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T ∧ P.IsStrictAtUnit e := by
  obtain ⟨T, hT, ⟨P⟩⟩ := (exists_tens_and_isKDualizable_one_proved k).1
  obtain ⟨P', e, hP⟩ := exists_isStrictAtUnit P
  exact ⟨T, P', e, hT, hP⟩

end BraidedDualizability.FFT
