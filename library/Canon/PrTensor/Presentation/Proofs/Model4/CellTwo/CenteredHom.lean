import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredFunctorCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeSystemHom

/-!
# Centered bimodule functors as morphisms of centred collages

A centered bimodule functor gives a morphism between the centred collages of the two bimodule
categories that is the identity at the two points. Its transformations are the icons that fix
the ends, and every morphism that is the identity at the two points arises so up to such an icon.

## Main definitions

* `BraidedDualizability.BrTensModel.centeredHomFunctor`: the functor.

## Main results

* `BraidedDualizability.BrTensModel.centeredHomFunctor_map_bijective`: transformations.
* `BraidedDualizability.BrTensModel.exists_centeredHomFunctor_iso`: its image.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open scoped MonoidalLeftAction MonoidalRightAction
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  (M N : PrTensor.CenteredBimod C D)

/-- The identity comparisons at the two points of the centred collages of two centered bimodule
categories. -/
abbrev centeredEnds :
    EdgeEnds (centeredLeftSystem M) (centeredRightSystem M) (centeredLeftSystem N)
      (centeredRightSystem N) where
  leftSource := CentralSystem.Compat.id (leftSystem C)
  leftTarget := CentralSystem.Compat.id (leftSystem D)
  rightSource := CentralSystem.Compat.id (rightSystem C)
  rightTarget := CentralSystem.Compat.id (rightSystem D)

variable {M N}

/-- With identities at the points, carrying the crossings is carrying the coded centerings. -/
theorem carries_centeredEnds_iff (F : CodedBimHom M N) :
    (centeredEnds M N).Carries F ↔ CarriesCenterings F :=
  ⟨fun h ↦ ⟨(carriesEdge_edgeSystem_iff _ _ _ _ _ _ F).1 h.left,
      (carriesEdge_edgeSystem_iff _ _ _ _ _ _ F).1 h.right⟩,
    fun h ↦ ⟨(carriesEdge_edgeSystem_iff _ _ _ _ _ _ F).2 h.left,
      (carriesEdge_edgeSystem_iff _ _ _ _ _ _ F).2 h.right⟩⟩

/-- The code of a centered functor carries the crossings. -/
theorem carries_codedHom (f : M ⟶ N) : (centeredEnds M N).Carries ((codedHom M N).obj f) :=
  (carries_centeredEnds_iff _).2 (carriesCenterings_codedHom f)

variable (M N)

/-- Centered bimodule functors and their transformations as morphisms of centred collages and
icons. -/
def centeredHomFunctor :
    (M ⟶ N) ⥤ CentredCollage.Hom (centeredCollage M) (centeredCollage N) where
  obj f := (centeredEnds M N).edgeHom (centeredCollage M).centralize (centeredCollage N).centralize
    (carries_codedHom f)
  map {f g} η := (centeredEnds M N).edgeHomMap _ _ (carries_codedHom f) (carries_codedHom g)
    ((codedHom M N).map η)
  map_id f := CentredCollage.Hom.hom_ext
    ((codedHom M N ⋙ Collage.edgeFunctor _ _ _ _).map_id f)
  map_comp η θ := CentredCollage.Hom.hom_ext
    ((codedHom M N ⋙ Collage.edgeFunctor _ _ _ _).map_comp η θ)

/-- The morphism of a centered functor is the identity at the source. -/
theorem centeredHomFunctor_source (f : M ⟶ N) :
    ((centeredHomFunctor M N).obj f).restrict sourcePoint =
      CentredCollage.Hom.id (centralCollage C) :=
  (centeredEnds M N).edgeHom_source _ _ (carries_codedHom f)

/-- The morphism of a centered functor is the identity at the target. -/
theorem centeredHomFunctor_target (f : M ⟶ N) :
    ((centeredHomFunctor M N).obj f).restrict targetPoint =
      CentredCollage.Hom.id (centralCollage D) :=
  (centeredEnds M N).edgeHom_target _ _ (carries_codedHom f)

/-- The icon of a transformation of centered functors fixes the ends. -/
theorem centeredHomFunctor_fixesEnds {f g : M ⟶ N} (η : f ⟶ g) :
    CollageHom.FixesEnds ((centeredHomFunctor M N).map η).icon :=
  Collage.edgeIcon_fixesEnds _

/-- Transformations of centered functors are the icons fixing the ends. -/
theorem centeredHomFunctor_map_bijective (f g : M ⟶ N) :
    Function.Bijective fun η : f ⟶ g ↦
      (⟨(centeredHomFunctor M N).map η, centeredHomFunctor_fixesEnds M N η⟩ :
        { v : (centeredHomFunctor M N).obj f ⟶ (centeredHomFunctor M N).obj g //
          CollageHom.FixesEnds v.icon }) :=
  ((centeredEnds M N).edgeHomMap_bijective _ _ (carries_codedHom f) (carries_codedHom g)).comp
    (codedHom_map_bijective M N f g)

variable {M N}

/-- A morphism that is the identity at the two points is that of a centered functor, up to an icon
fixing the ends. -/
theorem exists_centeredHomFunctor_iso
    (H : CentredCollage.Hom (centeredCollage M) (centeredCollage N))
    (h₀ : H.restrict sourcePoint = CentredCollage.Hom.id (centralCollage C))
    (h₁ : H.restrict targetPoint = CentredCollage.Hom.id (centralCollage D)) :
    ∃ (f : M ⟶ N) (v : H ≅ (centeredHomFunctor M N).obj f),
      CollageHom.FixesEnds v.hom.icon := by
  obtain ⟨F, hF, v, hv⟩ := (centeredEnds M N).exists_edgeHom_iso (centeredCollage M).centralize
    (centeredCollage N).centralize H h₀ h₁
  obtain ⟨f, ⟨e⟩⟩ := exists_codedHom_iso F ((carries_centeredEnds_iff F).1 hF)
  let w : (centeredEnds M N).edgeHom (centeredCollage M).centralize (centeredCollage N).centralize
      hF ≅ (centeredHomFunctor M N).obj f :=
    { hom := (centeredEnds M N).edgeHomMap _ _ hF (carries_codedHom f) e.inv
      inv := (centeredEnds M N).edgeHomMap _ _ (carries_codedHom f) hF e.hom
      hom_inv_id := CentredCollage.Hom.hom_ext
        ((Collage.edgeFunctor _ _ _ _).mapIso e.symm).hom_inv_id
      inv_hom_id := CentredCollage.Hom.hom_ext
        ((Collage.edgeFunctor _ _ _ _).mapIso e.symm).inv_hom_id }
  refine ⟨f, v ≪≫ w, fun p ↦ ?_⟩
  rw [SimplexCategory.eq_const_of_zero p]
  generalize p.toOrderHom 0 = i
  have hi := hv (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  refine HEq.trans (heq_of_eq ((CollageHom.pullbackFunctor _).map_comp v.hom.icon w.hom.icon)) ?_
  fin_cases i
  · exact HEq.trans (heq_of_eq (Category.comp_id _)) hi
  · exact HEq.trans (heq_of_eq (Category.comp_id _)) hi

end BraidedDualizability.BrTensModel

end
