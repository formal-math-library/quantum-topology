/-
The bicategory of labelled 1-morphisms of a space presented as Tens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCentred
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelBicat
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Labels
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Centring
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.VectAlgebra
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.NaturalSpan

/-!
# Labelled 1-morphisms of a space presented as Tens

A tensor category is a loop of the vector spaces and a bimodule category between two of them has
one centred structure, which every bimodule functor keeps. So in a space presented as Tens the
tensor categories and the centred bimodule categories of their loops label objects and arrows, and
centred functors give the 2-morphisms of the bicategory of these labels.

* `BraidedDualizability.RigidTensField.tensLabels`: the labels.
* `BraidedDualizability.RigidTensField.functorMor` and its rules: functors as 2-morphisms.
* `BraidedDualizability.RigidTensField.exists_whiskerLeft`, `exists_whiskerRight`: whiskering is
  given by induced functors.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidTensField

open AdjointOne Reading

variable {k : Type u} [Field k]

/-- A bimodule category between tensor categories, with its centred structure over the vector
spaces. -/
abbrev Cell (C D : TensCat k) : Type _ :=
  CenteredBimod (vectLoop C) (vectLoop D)

/-- A bimodule functor between cells, as a centred one. -/
def liftHom {C D : TensCat k} {M N : Cell C D} (F : M.toBimodCatB ⟶ N.toBimodCatB) : M ⟶ N :=
  ⟨F, LevelOne.centering_comm_of_vect F⟩

/-- Two cells have a composite. -/
theorem exists_cellComposite {B C D : TensCat k} (M : Cell B C) (N : Cell C D) :
    ∃ Q : Cell B D, Nonempty (CenteredBimod.Composite M N Q) := by
  obtain ⟨_, ⟨c⟩⟩ := exists_bimodComposite M.toBimodCatB N.toBimodCatB
  exact ⟨CenteredBimod.ofBimodComposite M N c, ⟨⟨c, rfl⟩⟩⟩

/-- The chosen composite. -/
def cellComp {B C D : TensCat k} (M : Cell B C) (N : Cell C D) : Cell B D :=
  (exists_cellComposite M N).choose

/-- Its presentation. -/
def cellComposite {B C D : TensCat k} (M : Cell B C) (N : Cell C D) :
    CenteredBimod.Composite M N (cellComp M N) :=
  (exists_cellComposite M N).choose_spec.some

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (P : TensPresentation k A)

/-- The reading of composition along an object. -/
def tensReading (B C D : TensCat k) :=
  (nonempty_spanReading (P.one_hcomp B C D)).some

/-- The identification of a presented composite with the composite of the space. -/
def tensComposeIso {B C D : TensCat k} {M : Cell B C} {N : Cell C D} {Q : Cell B D}
    (c : CenteredBimod.Composite M N Q) :
    (compFunctor P.complete (P.obj B) (P.obj C) (P.obj D)).obj
        (hoCat.mk (P.one M.toBimodCatB), hoCat.mk (P.one N.toBimodCatB)) ≅
      hoCat.mk (P.one Q.toBimodCatB) :=
  (tensReading P B C D).composeIso (compFunctorIso P.complete _ _ _)
    ⟨(M.toBimodCatB, N.toBimodCatB, Q.toBimodCatB), c.toComposite⟩

/-- The labels of objects and 1-morphisms. -/
def tensLabels : Reading.Labels P.complete (TensCat k) where
  obj := P.obj
  Arr := Cell
  arr M := P.one M.toBimodCatB
  id C := CenteredBimod.regular (vectLoop C)
  idIso C := (hoCat.nonempty_iso_of_isEquivalentObj (P.one_regular C)).some
  comp := cellComp
  compIso M N := tensComposeIso P (cellComposite M N)

variable {B₀ : Type u'} [Bicategory.{w, w'} B₀] (C₀ : Comparison P.complete B₀)
  {i j l : (tensLabels P).Bicat C₀}

/-- The bimodule category of a 1-morphism of the bicategory of labels. -/
abbrev cellOf (f : i ⟶ j) : Cell i.val j.val :=
  (tensLabels P).label C₀ f

/-- The chosen composite of two 1-morphisms. -/
abbrev chosen (f : i ⟶ j) (g : j ⟶ l) :
    CenteredBimod.Composite (cellOf P C₀ f) (cellOf P C₀ g) (cellOf P C₀ (f ≫ g)) :=
  cellComposite (cellOf P C₀ f) (cellOf P C₀ g)

/-- The 2-morphism of a functor. -/
def functorMor {f g : i ⟶ j} (F : cellOf P C₀ f ⟶ cellOf P C₀ g) : f ⟶ g :=
  (tensLabels P).cell C₀ (TensBridge.functorClass P F.toHom)

variable {P C₀}

/-- Every 2-morphism between labels comes from a functor. -/
theorem exists_functorMor_eq {f g : i ⟶ j} (φ : f ⟶ g) : ∃ F, functorMor P C₀ F = φ := by
  obtain ⟨x, hx⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice
      (isCompleteNFoldSegal_homSpace P.complete (P.obj i.val) (P.obj j.val))).1
    ((tensLabels P).cellHom C₀ φ)
  obtain ⟨F, hF⟩ := P.two_essSurj x
  exact ⟨liftHom F, (tensLabels P).cellHom_injective C₀
    ((hoCat.homMk_eq_of_isEquivalentObj hF).trans hx)⟩

/-- The identity functor gives the identity 2-morphism. -/
theorem functorMor_id (f : i ⟶ j) : functorMor P C₀ (𝟙 (cellOf P C₀ f)) = 𝟙 f :=
  (tensLabels P).cellHom_injective C₀ (TensBridge.functorClass_id P)

/-- The 2-morphisms of two functors compose to that of their composite. -/
theorem functorMor_comp {f g h : i ⟶ j} (F : cellOf P C₀ f ⟶ cellOf P C₀ g)
    (G : cellOf P C₀ g ⟶ cellOf P C₀ h) :
    functorMor P C₀ F ≫ functorMor P C₀ G = functorMor P C₀ (F ≫ G) :=
  (tensLabels P).cellHom_injective C₀ (TensBridge.functorClass_comp P F.toHom G.toHom)

/-- Two functors give one 2-morphism exactly when they are isomorphic. -/
theorem functorMor_eq_iff {f g : i ⟶ j} (F G : cellOf P C₀ f ⟶ cellOf P C₀ g) :
    functorMor P C₀ F = functorMor P C₀ G ↔ Nonempty (F ≅ G) := by
  refine ⟨fun e => ?_, fun ⟨a⟩ => (tensLabels P).cellHom_injective C₀
    (TensBridge.functorClass_congr P ((CenteredBimod.toHomFunctor _ _).mapIso a))⟩
  obtain ⟨a⟩ := TensBridge.nonempty_iso_of_functorClass_eq P
    (congrArg ((tensLabels P).cellHom C₀) e)
  exact ⟨⟨a.hom, a.inv, a.hom_inv_id, a.inv_hom_id⟩⟩

/-- A functor induced on chosen composites gives the horizontal composite. -/
theorem functorMor_hcomp {f f' : i ⟶ j} {g g' : j ⟶ l} (F : cellOf P C₀ f ⟶ cellOf P C₀ f')
    (G : cellOf P C₀ g ⟶ cellOf P C₀ g') (H : cellOf P C₀ (f ≫ g) ⟶ cellOf P C₀ (f' ≫ g'))
    (h : CenteredBimod.IsInducedFunctor (chosen P C₀ f g) (chosen P C₀ f' g') F G H) :
    functorMor P C₀ F ▷ g ≫ f' ◁ functorMor P C₀ G = functorMor P C₀ H :=
  (tensLabels P).cell_hcomp C₀ _ _ _
    ((tensReading P i.val j.val l.val).composeIso_natural (compFunctorIso P.complete _ _ _)
      (τ := ⟨(_, _, _), (chosen P C₀ f g).toComposite⟩)
      (τ' := ⟨(_, _, _), (chosen P C₀ f' g').toComposite⟩) ⟨(F.toHom, G.toHom, H.toHom), h⟩)

/-- Whiskering on the right is given by an induced functor. -/
theorem exists_whiskerRight {f f' : i ⟶ j} (F : cellOf P C₀ f ⟶ cellOf P C₀ f') (g : j ⟶ l) :
    ∃ H, functorMor P C₀ (f := f ≫ g) (g := f' ≫ g) H = functorMor P C₀ F ▷ g ∧
      CenteredBimod.IsInducedFunctor (chosen P C₀ f g) (chosen P C₀ f' g) F (𝟙 _) H := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor (chosen P C₀ f g) (chosen P C₀ f' g) F
    (𝟙 _)
  refine ⟨H, (functorMor_hcomp F (𝟙 _) H hH).symm.trans ?_, hH⟩
  rw [functorMor_id, Bicategory.whiskerLeft_id, Category.comp_id]

/-- Whiskering on the left is given by an induced functor. -/
theorem exists_whiskerLeft (f : i ⟶ j) {g g' : j ⟶ l} (G : cellOf P C₀ g ⟶ cellOf P C₀ g') :
    ∃ H, functorMor P C₀ (f := f ≫ g) (g := f ≫ g') H = f ◁ functorMor P C₀ G ∧
      CenteredBimod.IsInducedFunctor (chosen P C₀ f g) (chosen P C₀ f g') (𝟙 _) G H := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor (chosen P C₀ f g) (chosen P C₀ f g')
    (𝟙 _) G
  refine ⟨H, (functorMor_hcomp (𝟙 _) G H hH).symm.trans ?_, hH⟩
  rw [functorMor_id, id_whiskerRight, Category.id_comp]

end BraidedDualizability.RigidTensField

end
