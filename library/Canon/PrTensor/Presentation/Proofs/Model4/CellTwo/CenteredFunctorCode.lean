import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.BraidedCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCrossing

/-!
# Centered bimodule functors as functors of codes

Passing to the codes is fully faithful on centered bimodule functors, and its image consists, up
to isomorphism, of the coded functors that carry the coded centerings of the decoded objects of
the two braided tensor categories.

## Main definitions

* `BraidedDualizability.BrTensModel.codedHom`: centered bimodule functors on codes.

## Main results

* `BraidedDualizability.BrTensModel.codedHom_map_bijective`: transformations are the same.
* `BraidedDualizability.BrTensModel.exists_codedHom_iso`: the image.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  (M N : PrTensor.CenteredBimod C D)

/-- Cocontinuous bimodule functors between the codes of two centered bimodule categories. -/
abbrev CodedBimHom : Type (u + 1) :=
  BimHom k (TensModel.TensorCat.code (tens C.toTensCat)).Obj
    (TensModel.TensorCat.code (tens D.toTensCat)).Obj
    (TensModel.TensorCatBimodule.code (bimod M.toBimodCatB)).Obj
    (TensModel.TensorCatBimodule.code (bimod N.toBimodCatB)).Obj

/-- Centered bimodule functors and their transformations on the codes. -/
def codedHom : (M ⟶ N) ⥤ CodedBimHom M N where
  obj f := (TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
    (bimod N.toBimodCatB)).obj (toBimHom f.toHom)
  map {f g} η := (TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
    (bimod N.toBimodCatB)).map (toBimHomTransformation (f := f.toHom) (g := g.toHom) η)
  map_id f := by
    refine Eq.trans ?_ (CategoryTheory.Functor.map_id _ _)
    rfl
  map_comp η θ := by
    refine Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _)
    rfl

/-- Transformations of centered functors are those of their codes. -/
theorem codedHom_map_bijective (f g : M ⟶ N) :
    Function.Bijective ((codedHom M N).map : (f ⟶ g) → _) := by
  have := TensModel.TensorCatBimodule.isEquivalence_codeMap (bimod M.toBimodCatB)
    (bimod N.toBimodCatB)
  exact ⟨fun η θ h ↦ (toBimHomTransformation (f := f.toHom) (g := g.toHom)).injective
      ((TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
        (bimod N.toBimodCatB)).map_injective h),
    fun v ↦ by
      obtain ⟨w, hw⟩ := (TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
        (bimod N.toBimodCatB)).map_surjective v
      obtain ⟨η, hη⟩ := (toBimHomTransformation (f := f.toHom) (g := g.toHom)).surjective w
      exact ⟨η, (congrArg (TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
        (bimod N.toBimodCatB)).map hη).trans hw⟩⟩

variable {M N}

/-- A coded functor carries the coded centerings of the decoded objects of the two braided tensor
categories. -/
structure CarriesCenterings (F : CodedBimHom M N) : Prop where
  /-- The first category. -/
  left : ∀ a : BrCode A, CarriesCrossing F.obj
    (fun n ↦ (centeredCrossing M ((brDecode A).obj a, 𝟙_ B.bop.carrier) n).hom)
    (fun n ↦ (centeredCrossing N ((brDecode A).obj a, 𝟙_ B.bop.carrier) n).hom)
  /-- The second category. -/
  right : ∀ b : BrCode B, CarriesCrossing F.obj
    (fun n ↦ (centeredCrossing M (𝟙_ A.carrier, (brDecode B).obj b) n).hom)
    (fun n ↦ (centeredCrossing N (𝟙_ A.carrier, (brDecode B).obj b) n).hom)

/-- Codes of centered functors carry the coded centerings. -/
theorem carriesCenterings_codedHom (f : M ⟶ N) : CarriesCenterings ((codedHom M N).obj f) :=
  ⟨fun _ ↦ (carriesCrossing_centeredCrossing_iff f.toHom _).2 (f.centering_comm _),
    fun _ ↦ (carriesCrossing_centeredCrossing_iff f.toHom _).2 (f.centering_comm _)⟩

/-- A bimodule functor commuting with the centering at a pair commutes with it at every
isomorphic pair. -/
theorem commutes_centering_of_iso (f : M.toBimodCatB ⟶ N.toBimodCatB)
    {p q : A.carrier × B.bop.carrier} (e : p ≅ q)
    (h : Crossing.Commutes f.toBimoduleFunctor.toFunctor (M.centering p) (N.centering p)) :
    Crossing.Commutes f.toBimoduleFunctor.toFunctor (M.centering q) (N.centering q) :=
  h.of_intertwines (inferInstanceAs (IsIso ((C.functor ⋙ Center.forget C.carrier).map e.hom)))
    (intertwines_centering M e.hom) (intertwines_centering N e.hom)

/-- A coded functor carrying the coded centerings is, up to isomorphism, the code of a centered
functor. -/
theorem exists_codedHom_iso (F : CodedBimHom M N) (hF : CarriesCenterings F) :
    ∃ f : M ⟶ N, Nonempty ((codedHom M N).obj f ≅ F) := by
  have := TensModel.TensorCatBimodule.isEquivalence_codeMap (bimod M.toBimodCatB)
    (bimod N.toBimodCatB)
  let cM := TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB) (bimod N.toBimodCatB)
  let f₀ : M.toBimodCatB ⟶ N.toBimodCatB := ofBimHom (cM.objPreimage F)
  let e : cM.obj (toBimHom f₀) ≅ F := cM.objObjPreimageIso F
  let e' : F.obj ≅ (cM.obj (toBimHom f₀)).obj :=
    ((ObjectProperty.ι _).mapIso e).symm
  have hl : ∀ a : A.carrier, Crossing.Commutes f₀.toBimoduleFunctor.toFunctor
      (M.centering (a, 𝟙_ B.bop.carrier)) (N.centering (a, 𝟙_ B.bop.carrier)) := fun a ↦
    commutes_centering_of_iso f₀
      (Iso.prod ((brDecode A).objObjPreimageIso a) (Iso.refl (𝟙_ B.bop.carrier)))
      ((carriesCrossing_centeredCrossing_iff f₀ _).1
        ((hF.left _).of_iso e' (fun g ↦ centeredCrossing_naturality N _ g)))
  have hr : ∀ b : B.bop.carrier, Crossing.Commutes f₀.toBimoduleFunctor.toFunctor
      (M.centering (𝟙_ A.carrier, b)) (N.centering (𝟙_ A.carrier, b)) := fun b ↦
    commutes_centering_of_iso f₀
      (Iso.prod (Iso.refl (𝟙_ A.carrier)) ((brDecode B).objObjPreimageIso b))
      ((carriesCrossing_centeredCrossing_iff f₀ _).1
        ((hF.right _).of_iso e' (fun g ↦ centeredCrossing_naturality N _ g)))
  exact ⟨⟨f₀, fun p m ↦ centering_comm_of_restrictions f₀ hl hr p m⟩, ⟨e⟩⟩

end BraidedDualizability.BrTensModel

end
