/-
Every presentation of the 3-category of finite tensor categories has a relabelling that is strict
at the unit.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.BrTensStrict
import Canon.TensorCat.TC.Presentation.Proofs.Relabel
import Canon.TensorCat.TC.StrictUnit

/-!
# Relabelling a presentation to one that is strict at the unit

The labels of a presentation lift along the first evaluation of the space of paths, the object of
`Vect`, its regular bimodule category and the identity functor to paths that end at the unit and
at identities.  The images along the second evaluation are a presentation of the same functor,
strict at the unit, whose cells are joined to the old ones by cells of paths.

The levels of spaces of arrows are spelled `n + 1` where their objects bound further spaces of
arrows.

## Main results

* `FusionFieldTheory.exists_isStrictAtUnit_relabel`: the strict relabelling.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Bicategory
open TensorCat (oneHom twoHom FinTensorCat FinBimodCat TCPresentation)
open BraidedDualizability.Transport (IsLevelTrivialFibration)
open BraidedDualizability.FFT (pathsGamma evGamma isLevelTrivialFibration_evGamma
  isSymmetricMonoidalComplete_pathsGamma isPairFibration_evGamma exists_path exists_lifts
  exists_arrow_named)
open FusionFieldTheory.Transport (IsImage oneMap twoMap)

noncomputable section

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k]

/-- Cells of paths join the cells on `Vect` of the presentation `P` to those of `P'`: a path of
objects, an arrow of paths over the regular bimodule category, an arrow of those over the identity
functor and, over every endomorphism of it, an arrow of those, each with the cell of `P` at one
end and the cell of `P'` at the other. -/
def IsJoinedAtVect {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P P' : TCPresentation k A) :
    Prop :=
  ∃ (γ : ((pathsGamma A).obj (1 : ℕ)).Obj)
    (h₀ : objMap ((evGamma A 0).app (1 : ℕ)) γ = P.obj (FinTensorCat.vect k))
    (h₁ : objMap ((evGamma A 1).app (1 : ℕ)) γ = P'.obj (FinTensorCat.vect k))
    (F : Obj (n := 1 + 1) (((pathsGamma A).obj (1 : ℕ)).homSpace γ γ))
    (F₀ : objMap (m := 1 + 1) (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) h₀ h₀) F =
      P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (F₁ : objMap (m := 1 + 1) (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) h₁ h₁) F =
      P'.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (G : Obj (n := 0 + 1) ((((pathsGamma A).obj (1 : ℕ)).homSpace γ γ).homSpace F F))
    (G₀ : objMap (m := 0 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) h₀ h₀) F₀ F₀) G =
      P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
    (G₁ : objMap (m := 0 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) h₁ h₁) F₁ F₁) G =
      P'.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))),
    ∀ η : (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) :
        FinBimodCat.regular (FinTensorCat.vect k) ⟶ _) ⟶ 𝟙 _,
      ∃ W : (((((pathsGamma A).obj (1 : ℕ)).homSpace γ γ).homSpace F F).homSpace G G).Obj,
        objMap (homSpaceMapOfEq (homSpaceMapOfEq
            (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) h₀ h₀) F₀ F₀) G₀ G₀) W = P.three η ∧
          objMap (homSpaceMapOfEq (homSpaceMapOfEq
            (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) h₁ h₁) F₁ F₁) G₁ G₁) W =
            P'.three η

/-- **Relabelling to a presentation that is strict at the unit.** For a presentation `P` some
presentation `P'` of the same functor is strict at a unit point and labels objects equivalent to
those of `P`, and cells of paths join the cells on `Vect` of `P` to those of `P'`. -/
theorem exists_isStrictAtUnit_relabel {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (P : TCPresentation k A) :
    ∃ (P' : TCPresentation k A) (e : (A.obj (0 : ℕ)).Obj),
      P'.IsStrictAtUnit e ∧ (∀ C, IsEquivalentObj (A.obj (1 : ℕ)) (P'.obj C) (P.obj C)) ∧
      IsJoinedAtVect P P' := by
  have hA := P.monoidal
  have hB := isSymmetricMonoidalComplete_pathsGamma hA
  have t := fun m => isLevelTrivialFibration_evGamma hA m 0
  obtain ⟨e, he⟩ := P.obj_vect.2
  obtain ⟨p, hp₀, hp₁⟩ := exists_path hA
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he).symm)
  -- lift the objects, the unit to the chosen path
  obtain ⟨obj, hobj, hu₀⟩ := exists_lifts
    (fun _ : FinTensorCat.{w, w, w + 1} k => objMap ((evGamma A 0).app (1 : ℕ)))
    (fun _ => (t _).exists_objMap_eq) P.obj (FinTensorCat.vect k) p hp₀
  obtain ⟨obj', hobj'⟩ : ∃ o : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj,
      ∀ C, objMap ((evGamma A 1).app (1 : ℕ)) (obj C) = o C := ⟨_, fun _ => rfl⟩
  have t₁ : ∀ C D, IsLevelTrivialFibration
      (oneMap ((evGamma A 0).app (1 : ℕ)) (hobj C) (hobj D)) :=
    fun C D => (t (1 : ℕ)).homSpaceMapOfEq _ _
  -- lift the 1-morphisms, the identity of the unit to an arrow ending at an identity
  let U := FinTensorCat.vect k
  let R := FinBimodCat.regular U
  obtain ⟨F, hF₀, hF₁⟩ := exists_arrow_named (isPairFibration_evGamma hA (1 : ℕ)) (hA.2 _)
    (hA.2 _) (obj U) (hobj U) (hobj' U) (P.one_regular U)
  obtain ⟨one, hone, hu₁⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom ((pathsGamma A).obj (1 : ℕ)) (obj C) (obj D)).Obj,
      (∀ {C D} (M : FinBimodCat k C D),
        objMap (oneMap ((evGamma A 0).app (1 : ℕ)) (hobj C) (hobj D)) (o M) = P.one M) ∧
      o R = F := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ C D : FinTensorCat.{w, w, w + 1} k, FinBimodCat k C D =>
        objMap (oneMap ((evGamma A 0).app (1 : ℕ)) (hobj i.1) (hobj i.2.1)))
      (fun i => (t₁ i.1 i.2.1).exists_objMap_eq) (fun i => P.one i.2.2) ⟨_, _, R⟩ F hF₀
    exact ⟨fun M => o ⟨_, _, M⟩, fun M => ho ⟨_, _, M⟩, hu⟩
  obtain ⟨one', hone'⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (A.obj (1 : ℕ)) (obj' C) (obj' D)).Obj, ∀ {C D} (M : FinBimodCat k C D),
        objMap (oneMap ((evGamma A 1).app (1 : ℕ)) (hobj' C) (hobj' D)) (one M) = o M :=
    ⟨_, fun _ => rfl⟩
  -- lift the 2-morphisms, the identity functor to an arrow ending at an identity
  have hp := BraidedDualizability.FFT.isPairFibration_homSpaceMapOfEq
    (isPairFibration_evGamma hA (1 : ℕ)) (x := obj U) (y := obj U) (hobj U) (hobj U)
  have hc : ∀ x y : (A.obj (1 : ℕ)).Obj, IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x y) :=
    fun x y => isCompleteNFoldSegal_homSpace (hA.2 _) x y
  obtain ⟨G, hG₀, hG₁⟩ : ∃ G,
      objMap (twoMap ((evGamma A 0).app (1 : ℕ)) (hobj U) (hobj U) (hone R) (hone R)) G =
        P.two (𝟙 R) ∧
      objMap (twoMap ((evGamma A 1).app (1 : ℕ)) (hobj' U) (hobj' U) (hone' R) (hone' R)) G =
        (oneHom (A.obj (1 : ℕ)) (obj' U) (obj' U)).idHom (one' R) := by
    obtain rfl : obj' = fun C => objMap ((evGamma A 1).app (1 : ℕ)) (obj C) :=
      funext fun C => (hobj' C).symm
    exact exists_arrow_named (X := ((pathsGamma A).obj (1 : ℕ)).homSpace (obj U) (obj U)) hp
      (hc _ _) (hc _ _) (one R) (hone R) (hone' R) (P.two_id R)
  obtain ⟨two, three, L, hu₂⟩ := exists_lifts_two_three (t (1 : ℕ)) P hobj hone (𝟙 R) G hG₀
  obtain ⟨two', three', L'⟩ := IsImage.exists_of_one (two := @two) (three := @three) hobj' hone'
  refine ⟨presentationOfImage
    (fun M => (isLevelTrivialFibration_evGamma hA _ 1).isWeakEquivalence_app M) hA
    (presentationOfLifts t hB P L) L', e, ⟨?_, ?_, ?_⟩, fun C => ?_, obj U, hobj U, hobj' U, one R,
    hone R, hone' R, two (𝟙 R), L.two (𝟙 R), L'.two (𝟙 R),
    fun η => ⟨three η, L.three η, L'.three η⟩⟩
  · exact ((hobj' U).symm.trans (congrArg (objMap _) hu₀)).trans hp₁
  · exact ((hone' R).symm.trans (congrArg (objMap _) hu₁)).trans hF₁
  · exact ((L'.two (𝟙 R)).symm.trans (congrArg (objMap _) hu₂)).trans hG₁
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 ?_
    change SSet.π₀.mk (obj' C) = SSet.π₀.mk (P.obj C)
    rw [← hobj' C, ← hobj C]
    have he : ∀ i, SSet.yonedaEquiv.symm (obj C) ≫ pathSpace.ev _ i =
        SSet.const (objMap ((evGamma A i).app (1 : ℕ)) (obj C)) := fun i =>
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ (obj C))).trans (SSet.yonedaEquiv_const _).symm))
    obtain ⟨c⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
    exact (SSet.π₀.sound c).symm

end FusionFieldTheory

end
