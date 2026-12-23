/-
Values of cells from isomorphisms in a comparison bicategory.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.DegenerateSides
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares

/-!
# Values of arrows from a comparison

A comparison of a complete fold Segal space with a bicategory reflects composites of arrows. An
arrow isomorphic to another one between equivalences is therefore equivalent to it in the space
of all arrows.

* `BraidedDualizability.FFT.homMk_eq_of_hom_iso`, `exists_hom_comp_iso`: classes and composites.
* `BraidedDualizability.FFT.isEquivalentObj_homSpaceArrow_of_iso`: values of arrows.
-/

noncomputable section

universe v w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.FFT

open Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} {hX : IsCompleteNFoldSegal X}
  {B : Type u'} [Bicategory.{w, w'} B] (C : Comparison hX B) {x y z : X.Obj}

/-- Arrows with isomorphic images have one class. -/
theorem homMk_eq_of_hom_iso {g g' : (X.homSpace x y).Obj}
    (i : (C.hom x y).obj (hoCat.mk g) ≅ (C.hom x y).obj (hoCat.mk g')) :
    hoCat.homMk g = hoCat.homMk g' :=
  have := C.full x y
  have := C.faithful x y
  hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (isCompleteNFoldSegal_homSpace hX x y) ((C.hom x y).preimageIso i))

/-- A composite of arrows has the composite image. -/
theorem exists_hom_comp_iso (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) :
    ∃ c : (X.homSpace x z).Obj, hoCat.homMk c = hoCat.homMk f ≫ hoCat.homMk g ∧
      Nonempty ((C.hom x z).obj (hoCat.mk c) ≅
        (C.hom x y).obj (hoCat.mk f) ≫ (C.hom y z).obj (hoCat.mk g)) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_witness_of_classes hX f g
  obtain ⟨i₁⟩ := Reading.nonempty_iso_of_homMk_eq hX h₁
  obtain ⟨i₂⟩ := Reading.nonempty_iso_of_homMk_eq hX h₂
  exact ⟨_, h₃, ⟨(C.hom x z).mapIso (((compFunctorIso hX x y z).app (hoCat.mk t)).symm ≪≫
    (compFunctor hX x y z).mapIso (i₁.prod i₂)) ≪≫ C.compIso _ _⟩⟩

/-- Arrows with inverse images are inverse isomorphisms. -/
theorem isIso_homMk_of_hom_iso (a : (X.homSpace x y).Obj) (r : (X.homSpace y x).Obj)
    (i : (C.hom x y).obj (hoCat.mk a) ≫ (C.hom y x).obj (hoCat.mk r) ≅ 𝟙 (C.obj x))
    (j : (C.hom y x).obj (hoCat.mk r) ≫ (C.hom x y).obj (hoCat.mk a) ≅ 𝟙 (C.obj y)) :
    IsIso (hoCat.homMk a) := by
  obtain ⟨c, hc, ⟨ic⟩⟩ := exists_hom_comp_iso C a r
  obtain ⟨d, hd, ⟨id'⟩⟩ := exists_hom_comp_iso C r a
  refine ⟨⟨hoCat.homMk r, ?_, ?_⟩⟩
  · rw [← hc, homMk_eq_of_hom_iso C (ic ≪≫ i ≪≫ (C.idIso x).symm), hoCat.homMk_idHom]
  · rw [← hd, homMk_eq_of_hom_iso C (id' ≪≫ j ≪≫ (C.idIso y).symm), hoCat.homMk_idHom]

variable [∀ x y, (C.hom x y).EssSurj]

/-- An equivalence between images of objects is the image of an invertible arrow. -/
theorem exists_isIso_arrow (u : Bicategory.Equivalence (C.obj x) (C.obj y)) :
    (∃ a : (X.homSpace x y).Obj, IsIso (hoCat.homMk a) ∧
      Nonempty ((C.hom x y).obj (hoCat.mk a) ≅ u.hom)) ∧
    ∃ r : (X.homSpace y x).Obj, IsIso (hoCat.homMk r) ∧
      Nonempty ((C.hom y x).obj (hoCat.mk r) ≅ u.inv) := by
  obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 ((C.hom x y).objPreimage u.hom)
  obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 ((C.hom y x).objPreimage u.inv)
  let ia : (C.hom x y).obj (hoCat.mk a) ≅ u.hom :=
    (C.hom x y).mapIso (eqToIso ha) ≪≫ (C.hom x y).objObjPreimageIso _
  let ir : (C.hom y x).obj (hoCat.mk r) ≅ u.inv :=
    (C.hom y x).mapIso (eqToIso hr) ≪≫ (C.hom y x).objObjPreimageIso _
  have i := whiskerRightIso ia _ ≪≫ whiskerLeftIso _ ir ≪≫ u.unit.symm
  have j := whiskerRightIso ir _ ≪≫ whiskerLeftIso _ ia ≪≫ u.counit
  exact ⟨⟨a, isIso_homMk_of_hom_iso C a r i j, ⟨ia⟩⟩, r, isIso_homMk_of_hom_iso C r a j i, ⟨ir⟩⟩

/-- **An arrow isomorphic to another between equivalences is equivalent to it among all
arrows.** -/
theorem isEquivalentObj_homSpaceArrow_of_iso {x' y' : X.Obj} (g : (X.homSpace x y).Obj)
    (g' : (X.homSpace x' y').Obj) (u : Bicategory.Equivalence (C.obj x') (C.obj x))
    (v : Bicategory.Equivalence (C.obj y') (C.obj y))
    (e : (C.hom x y).obj (hoCat.mk g) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g') ≫ v.hom) :
    IsEquivalentObj (X.curry.obj (op ⦋1⦌)) (objMap (homSpaceArrow X x y) g)
      (objMap (homSpaceArrow X x' y') g') := by
  obtain ⟨-, a, _, ⟨ia⟩⟩ := exists_isIso_arrow C u
  obtain ⟨⟨b, _, ⟨ib⟩⟩, -⟩ := exists_isIso_arrow C v
  obtain ⟨c, hc, ⟨ic⟩⟩ := exists_hom_comp_iso C g' b
  obtain ⟨d, hd, ⟨id'⟩⟩ := exists_hom_comp_iso C a c
  have h : hoCat.homMk g = hoCat.homMk a ≫ hoCat.homMk g' ≫ hoCat.homMk b := by
    rw [← hc, ← hd]
    exact homMk_eq_of_hom_iso C (e ≪≫ whiskerRightIso ia.symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ib.symm ≪≫ ic.symm) ≪≫ id'.symm)
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (BrTensModel.isCompleteNFoldSegal_arrows hX ⦋1⦌) _ _).2 (π₀_arrowVertex_conj hX a g' b h)

end BraidedDualizability.FFT

end
