import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCrossing
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeSystem

/-!
# The centred collage of a centered bimodule category

The code of a centered bimodule category is a collage on an edge between the codes of its two
central algebras. The coded centerings of the pairs `(a, 𝟙)` and `(𝟙, b)` make it centred over
the codes of the two braided tensor categories, with the centred collages of the algebras at
the two points.

## Main definitions

* `BraidedDualizability.BrTensModel.centeredCollage`: the centred collage of a centered bimodule
  category.

## Main results

* `BraidedDualizability.BrTensModel.IsCenteredCrossing.coded`: centered crossings pass to codes.
* `BraidedDualizability.BrTensModel.centeredCollage_source`,
  `BraidedDualizability.BrTensModel.centeredCollage_target`: the centred collage at the two points.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

section Coded

variable {S T : Canon.TensorCat.{u, u, u + 1} k} {Z : Type (u + 1)} [Category.{u} Z]
  [MonoidalCategory Z]

/-- Decoding to a tensor category is an equivalence. -/
local instance decode_isEquivalence (S : Canon.TensorCat.{u, u, u + 1} k) :
    (TensorCat.decode S).IsEquivalence :=
  (TensorCat.codeEquivalence S).isEquivalence_functor

/-- Objects of a tensor category with half-braidings, pushed to its code. -/
abbrev codePush (S : Canon.TensorCat.{u, u, u + 1} k) :
    Center S.carrier ⥤ Center (TensorCat.code S).Obj :=
  centerPush (TensorCat.decode S) (TensorCat.encode S) (TensorCat.encodeDecodeIso S)

/-- The tensor constraint of a functor pushed to the code decodes to the one of the functor. -/
theorem decode_μ_push (L : Z ⥤ Center S.carrier) [L.Monoidal] (a b : Z) :
    μ (TensorCat.decode S) ((L ⋙ codePush S).obj a).1 ((L ⋙ codePush S).obj b).1 ≫
        (TensorCat.decode S).map (μ (L ⋙ codePush S) a b).f ≫
          ((TensorCat.encodeDecodeIso S).app (L.obj (a ⊗ b)).1).hom =
      (((TensorCat.encodeDecodeIso S).app (L.obj a).1).hom ⊗ₘ
          ((TensorCat.encodeDecodeIso S).app (L.obj b).1).hom) ≫ (μ L a b).f := by
  change μ (TensorCat.decode S) ((TensorCat.encode S).obj (L.obj a).1)
    ((TensorCat.encode S).obj (L.obj b).1) ≫
      (TensorCat.decode S).map ((μ (TensorCat.encode S) (L.obj a).1 (L.obj b).1 ≫
        (TensorCat.encode S).map (𝟙 _)) ≫ (TensorCat.encode S).map (μ L a b).f) ≫
          (pushApp (TensorCat.decode S) (TensorCat.encode S) (TensorCat.encodeDecodeIso S)
            (L.obj (a ⊗ b)).1).hom = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, Category.assoc]
  erw [pushIso_naturality, pushIso_tensor_assoc]

variable {M : Canon.TensorCatBimodule S T} {L : Z ⥤ Center S.carrier} [L.Monoidal]
  {R : Z ⥤ Center T.carrier} [R.Monoidal]

/-- A centered crossing passes to the code of the bimodule category and to the centres of the
codes of the algebras. -/
theorem IsCenteredCrossing.coded
    {e : ∀ (a : Z) (m : M.carrier), (L.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (R.obj a).1}
    (he : IsCenteredCrossing k M.carrier L R e) :
    IsCenteredCrossing k (TensorCatBimodule.code M).Obj (L ⋙ codePush S) (R ⋙ codePush T)
      (fun a ↦ codedCrossing M ((TensorCat.encodeDecodeIso S).app (L.obj a).1)
        ((TensorCat.encodeDecodeIso T).app (R.obj a).1) (e a)) where
  naturality_left {a b} f n := by
    change (TensorCatBimodule.encode M).toFunctor.map _ ≫
        (TensorCatBimodule.encode M).toFunctor.map _ =
      (TensorCatBimodule.encode M).toFunctor.map _ ≫
        (TensorCatBimodule.encode M).toFunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (TensorCatBimodule.encode M).toFunctor.map ?_
    let m : M.carrier := (TensorCatBimodule.decode M).toFunctor.obj n
    let i := fun a ↦ pushApp (TensorCat.decode S) (TensorCat.encode S) (TensorCat.encodeDecodeIso S)
      (L.obj a).1
    let j := fun a ↦ pushApp (TensorCat.decode T) (TensorCat.encode T) (TensorCat.encodeDecodeIso T)
      (R.obj a).1
    change (TensorCat.decode S).map ((TensorCat.encode S).map (L.map f).f) ⊵ₗ m ≫
        (i b).hom ⊵ₗ m ≫ (e b m).hom ≫ m ⊴ᵣ (j b).inv =
      ((i a).hom ⊵ₗ m ≫ (e a m).hom ≫ m ⊴ᵣ (j a).inv) ≫
        m ⊴ᵣ (TensorCat.decode T).map ((TensorCat.encode T).map (R.map f).f)
    have hj : (j a).inv ≫ (TensorCat.decode T).map ((TensorCat.encode T).map (R.map f).f) =
        (R.map f).f ≫ (j b).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, pushIso_naturality, Iso.inv_hom_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, pushIso_naturality,
      MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      reassoc_of% (he.naturality_left f m)]
    simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, hj, i]
  naturality_right a _ _ g :=
    codedCrossing_naturality _ _ (fun g ↦ he.naturality_right a g) g
  crossesLeft a :=
    CrossesLeft.of_carriesCrossing
      (carriesCrossing_decode (M := M) _ _ (e a))
      (fun g ↦ decodedCrossing_naturality _ _ (fun g ↦ he.naturality_right a g) g)
      (CrossesLeft.restrict (k := k) (TensorCat.decode S) (TensorCat.decode T)
        ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)
        ((TensorCat.encodeDecodeIso S).app (L.obj a).1)
          ((TensorCat.encodeDecodeIso T).app (R.obj a).1)
        (he.crossesLeft a) fun x ↦ map_pushCrossing (TensorCat.decode S) (TensorCat.encode S)
          (TensorCat.encodeDecodeIso S) _ _ x)
  crossesRight a :=
    CrossesRight.of_carriesCrossing
      (carriesCrossing_decode (M := M) _ _ (e a))
      (fun g ↦ decodedCrossing_naturality _ _ (fun g ↦ he.naturality_right a g) g)
      (CrossesRight.restrict (k := k) (TensorCat.decode S) (TensorCat.decode T)
        ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)
        ((TensorCat.encodeDecodeIso S).app (L.obj a).1)
          ((TensorCat.encodeDecodeIso T).app (R.obj a).1)
        (he.crossesRight a) fun y ↦ map_pushCrossing (TensorCat.decode T) (TensorCat.encode T)
          (TensorCat.encodeDecodeIso T) _ _ y)
  crossesTensor a b :=
    CrossesTensor.of_carriesCrossing
      (carriesCrossing_decode (M := M) _ _ (e a))
      (carriesCrossing_decode (M := M) _ _ (e b))
      (carriesCrossing_decode (M := M) _ _ (e (a ⊗ b)))
      (CrossesTensor.restrict (k := k) (TensorCat.decode S) (TensorCat.decode T)
        ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)
        _ _ (he.crossesTensor a b) _ _ _ _ (decode_μ_push L a b) (decode_μ_push R a b))

end Coded

variable (M : PrTensor.CenteredBimod C D)

/-- The centerings of the pairs of the first category form a centered crossing. -/
theorem isCenteredCrossing_left :
    IsCenteredCrossing k M.carrier C.left D.left
      (fun a ↦ M.centering (a, 𝟙_ B.bop.carrier)) where
  naturality_left f m := intertwines_centering M (Prod.mkHom f (𝟙 _)) m
  naturality_right _ _ _ g := centering_natural M _ g
  crossesLeft a x m := M.centering_left _ x m
  crossesRight a m y := M.centering_right _ m y
  crossesTensor a b m :=
    (intertwines_centering_left_tensor M a b m).trans (by
      erw [Crossing.tensor_hom]
      repeat erw [Category.assoc]
      rfl)

/-- The centerings of the pairs of the second category form a centered crossing. -/
theorem isCenteredCrossing_right :
    IsCenteredCrossing k M.carrier (C.right : B.carrier ⥤ Center C.carrier)
      (D.right : B.carrier ⥤ Center D.carrier) (fun b ↦ M.centering (𝟙_ A.carrier, b)) where
  naturality_left f m := intertwines_centering M (Prod.mkHom (𝟙 _) f) m
  naturality_right _ _ _ g := centering_natural M _ g
  crossesLeft a x m := M.centering_left _ x m
  crossesRight a m y := M.centering_right _ m y
  crossesTensor a b m :=
    (intertwines_centering_right_tensor M a b m).trans (by
      erw [Crossing.tensor_hom]
      repeat erw [Category.assoc]
      rfl)

/-- The central system of the first category on the code of a centered bimodule category. -/
def centeredLeftSystem :
    CentralSystem (TensorCatBimodule.collage (bimod M.toBimodCatB)) (BrCode A)
      (fun a a' ↦ β_ a a') :=
  edgeSystem (G₀ := codedLeftCenter C) (G₁ := codedLeftCenter D)
    (e := fun a ↦ centeredCrossing M ((brDecode A).obj a, 𝟙_ B.bop.carrier))
    (isCocontinuousLinear_codedLeft C) (isCocontinuousLinear_codedLeft D)
    (fun _ _ ↦ Functor.LaxBraided.braided _ _) (fun _ _ ↦ Functor.LaxBraided.braided _ _)
    ((IsCenteredCrossing.coded (S := tens C.toTensCat) (T := tens D.toTensCat)
      (M := bimod M.toBimodCatB) (L := C.left) (R := D.left)
      (isCenteredCrossing_left M)).precomp (brDecode A))

/-- The central system of the second category on the code of a centered bimodule category. -/
def centeredRightSystem :
    CentralSystem (TensorCatBimodule.collage (bimod M.toBimodCatB)) (BrCode B)
      (fun b b' ↦ (β_ b' b).symm) :=
  edgeSystem (G₀ := codedRightCenter C) (G₁ := codedRightCenter D)
    (e := fun b ↦ centeredCrossing M (𝟙_ A.carrier, (brDecode B).obj b))
    (isCocontinuousLinear_codedRight C) (isCocontinuousLinear_codedRight D)
    (codedRight_braided C) (codedRight_braided D)
    ((IsCenteredCrossing.coded (S := tens C.toTensCat) (T := tens D.toTensCat)
      (M := bimod M.toBimodCatB) (L := (C.right : B.carrier ⥤ Center C.carrier))
        (R := (D.right : B.carrier ⥤ Center D.carrier))
      (isCenteredCrossing_right M)).precomp (brDecode B))

/-- The centred collage on `[1]` of a centered bimodule category. -/
def centeredCollage : CentredCollage k (Fin 2) (BrCode A) (BrCode B) where
  collage := TensorCatBimodule.collage (bimod M.toBimodCatB)
  left := centeredLeftSystem M
  right := centeredRightSystem M
  centralize q a b := by
    fin_cases q
    · exact (centralCollage C).centralize 0 a b
    · exact (centralCollage D).centralize 0 a b

/-- The centred collage of a centered bimodule category begins at that of its source. -/
theorem centeredCollage_source :
    (centeredCollage M).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom =
      centralCollage C :=
  rfl

/-- The centred collage of a centered bimodule category ends at that of its target. -/
theorem centeredCollage_target :
    (centeredCollage M).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom =
      centralCollage D :=
  rfl

end BraidedDualizability.BrTensModel

end
