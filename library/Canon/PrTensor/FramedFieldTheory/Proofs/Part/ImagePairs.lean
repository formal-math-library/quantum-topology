/-
Adjoint pairs of classes read between images.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelBicat

/-!
# Adjoint pairs of classes read between images

Let a comparison read the arrows of a complete fold Segal space in a bicategory, reaching all
1-morphisms between images of objects. Two opposite 2-morphisms between such 1-morphisms are an
image pair when they are, up to isomorphisms of their ends, the images of an adjoint pair of
classes. Identities are image pairs, and image pairs are kept by isomorphisms of the ends and by
horizontal composition.

* `BraidedDualizability.FramedPart.IsImagePair`: the relation.
* `BraidedDualizability.FramedPart.IsImagePair.hcomp`, `IsImagePair.conj`: the closure.
* `BraidedDualizability.FramedPart.IsImagePair.isAdjointPair`: back to classes.
-/

noncomputable section

universe v w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped CategoryTheory.Prod

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 3)} {hV : IsCompleteNFoldSegal V}
  {B : Type u'} [Bicategory.{w, w'} B] (C : Comparison hV B) {x y z : V.Obj}

/-- Opposite 2-morphisms between images which are the images of an adjoint pair of classes. -/
def IsImagePair {f f' : C.obj x ⟶ C.obj y} (μ : f ⟶ f') (ν : f' ⟶ f) : Prop :=
  ∃ (p p' : (V.homSpace x y).Obj) (i : (C.hom x y).obj (hoCat.mk p) ≅ f)
    (i' : (C.hom x y).obj (hoCat.mk p') ≅ f') (φ : hoCat.mk p ⟶ hoCat.mk p')
    (ψ : hoCat.mk p' ⟶ hoCat.mk p),
    (C.hom x y).map φ = i.hom ≫ μ ≫ i'.inv ∧ (C.hom x y).map ψ = i'.hom ≫ ν ≫ i.inv ∧
      IsAdjointPair (isCompleteNFoldSegal_homSpace hV x y) φ ψ

variable {C}

/-- An image pair of images is the image of an adjoint pair of classes. -/
theorem IsImagePair.isAdjointPair {p p' : (V.homSpace x y).Obj} {φ : hoCat.mk p ⟶ hoCat.mk p'}
    {ψ : hoCat.mk p' ⟶ hoCat.mk p}
    (h : IsImagePair C ((C.hom x y).map φ) ((C.hom x y).map ψ)) :
    IsAdjointPair (isCompleteNFoldSegal_homSpace hV x y) φ ψ := by
  obtain ⟨q, q', i, i', φ', ψ', hφ, hψ, hp⟩ := h
  have := C.full x y
  have := C.faithful x y
  let a := (C.hom x y).preimageIso i
  let a' := (C.hom x y).preimageIso i'
  refine isAdjointPair_congr ?_ ?_ (hp.conj a.symm a'.symm) <;>
    · apply (C.hom x y).map_injective
      simp [a, a', hφ, hψ]

/-- An identity is an image pair with itself. -/
theorem isImagePair_id [(C.hom x y).EssSurj] (f : C.obj x ⟶ C.obj y) :
    IsImagePair C (𝟙 f) (𝟙 f) := by
  obtain ⟨p, hp⟩ := hoCat.mk_bijective.2 ((C.hom x y).objPreimage f)
  let i : (C.hom x y).obj (hoCat.mk p) ≅ f :=
    (C.hom x y).mapIso (eqToIso hp) ≪≫ (C.hom x y).objObjPreimageIso f
  refine ⟨p, p, i, i, 𝟙 _, 𝟙 _, by simp, by simp, ?_⟩
  simpa using isAdjointPair_of_isIso (isCompleteNFoldSegal_homSpace hV x y) (𝟙 (hoCat.mk p))

/-- The images of an adjoint pair of classes are an image pair. -/
theorem isImagePair_map {p p' : (V.homSpace x y).Obj} {φ : hoCat.mk p ⟶ hoCat.mk p'}
    {ψ : hoCat.mk p' ⟶ hoCat.mk p}
    (h : IsAdjointPair (isCompleteNFoldSegal_homSpace hV x y) φ ψ) :
    IsImagePair C ((C.hom x y).map φ) ((C.hom x y).map ψ) :=
  ⟨p, p', Iso.refl _, Iso.refl _, φ, ψ, by simp, by simp, h⟩

/-- Image pairs pass along isomorphisms of their ends. -/
theorem IsImagePair.conj {f f' g g' : C.obj x ⟶ C.obj y} {μ : f ⟶ f'} {ν : f' ⟶ f}
    (h : IsImagePair C μ ν) (j : g ≅ f) (j' : g' ≅ f') {μ' : g ⟶ g'} {ν' : g' ⟶ g}
    (hμ : μ' = j.hom ≫ μ ≫ j'.inv) (hν : ν' = j'.hom ≫ ν ≫ j.inv) : IsImagePair C μ' ν' := by
  obtain ⟨p, p', i, i', φ, ψ, hφ, hψ, hp⟩ := h
  refine ⟨p, p', i ≪≫ j.symm, i' ≪≫ j'.symm, φ, ψ, ?_, ?_, hp⟩ <;> simp [hμ, hν, hφ, hψ]

/-- The image of a morphism between isomorphic objects, through a comparison of the images. -/
theorem map_conj_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {P P' r r' : 𝒞}
    (e : P ≅ r) (e' : P' ≅ r') {t : P ⟶ P'} {X X' Y Y' : 𝒟} (c : F.obj P ≅ X)
    (c' : F.obj P' ≅ X') {T : X ⟶ X'} (h : F.map t ≫ c'.hom = c.hom ≫ T) (d : X ≅ Y)
    (d' : X' ≅ Y') {U : Y ⟶ Y'} (hT : T ≫ d'.hom = d.hom ≫ U) :
    F.map (e.inv ≫ t ≫ e'.hom) =
      (F.mapIso e.symm ≪≫ c ≪≫ d).hom ≫ U ≫ (F.mapIso e'.symm ≪≫ c' ≪≫ d').inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc, Functor.map_comp]
  rw [← reassoc_of% hT, Iso.hom_inv_id_assoc, ← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Horizontal composition commutes with changes of the ends. -/
theorem hcomp_conj {a b c : B} {P P' f f' : a ⟶ b} {Q Q' g g' : b ⟶ c} (i : P ≅ f) (i' : P' ≅ f')
    (j : Q ≅ g) (j' : Q' ≅ g') {F : P ⟶ P'} {G : Q ⟶ Q'} {μ : f ⟶ f'} {κ : g ⟶ g'}
    (hF : F = i.hom ≫ μ ≫ i'.inv) (hG : G = j.hom ≫ κ ≫ j'.inv) :
    (F ▷ Q ≫ P' ◁ G) ≫ (whiskerRightIso i' Q' ≪≫ whiskerLeftIso f' j').hom =
      (whiskerRightIso i Q ≪≫ whiskerLeftIso f j).hom ≫ μ ▷ g ≫ f' ◁ κ := by
  subst hF hG
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  simp [whisker_exchange, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp]

/-- Horizontal composition with identities on both sides is whiskering. -/
theorem id_hcomp_id {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    𝟙 f ▷ (g ≫ h) ≫ f ◁ (η ▷ h ≫ g' ◁ 𝟙 h) = f ◁ η ▷ h := by
  simp

/-- Horizontal composites of image pairs are image pairs. -/
theorem IsImagePair.hcomp {f f' : C.obj x ⟶ C.obj y} {g g' : C.obj y ⟶ C.obj z}
    {μ : f ⟶ f'} {ν : f' ⟶ f} {κ : g ⟶ g'} {l : g' ⟶ g}
    (h : IsImagePair C μ ν) (h' : IsImagePair C κ l) :
    IsImagePair C (μ ▷ g ≫ f' ◁ κ) (ν ▷ g' ≫ f ◁ l) := by
  obtain ⟨p, p', i, i', φ, φ', hφ, hφ', hp⟩ := h
  obtain ⟨q, q', j, j', ψ, ψ', hψ, hψ', hq⟩ := h'
  have hn := C.compIso_natural φ ψ
  have hn' := C.compIso_natural φ' ψ'
  obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 ((compFunctor hV x y z).obj (hoCat.mk p, hoCat.mk q))
  obtain ⟨r', hr'⟩ := hoCat.mk_bijective.2 ((compFunctor hV x y z).obj (hoCat.mk p', hoCat.mk q'))
  exact ⟨r, r', _, _, _, _,
    map_conj_eq (C.hom x z) (eqToIso hr.symm) (eqToIso hr'.symm) _ _ hn _ _
        (hcomp_conj i i' j j' hφ hψ),
    map_conj_eq (C.hom x z) (eqToIso hr'.symm) (eqToIso hr.symm) _ _ hn' _ _
      (hcomp_conj i' i j' j hφ' hψ'),
    IsAdjointPair.compFunctor hV (eqToIso hr.symm) (eqToIso hr'.symm) hp hq⟩

end BraidedDualizability.FramedPart

end
