import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Coevaluation
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Restricted

/-!
# The labelled evaluation and coevaluation are natural in braided functors

Let `G : X ⥤ Y` be braided cocontinuous linear. Before the labelled evaluations, the label of the
identity restricted along `G` on `X` agrees with that of the identity restricted on the second
side along `G` between the reverses; after the labelled coevaluations likewise. So the zigzags
commute with these labels.

## Main results

* `BraidedDualizability.DualLabels.Labels.restricted_whiskerRight_counit_eq`
* `BraidedDualizability.DualLabels.Labels.unit_whiskerLeft_restricted_eq`
-/

universe w' w u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells
open BraidedDualizability.BrTensModel.Duals

namespace BraidedDualizability.DualLabels.Labels

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  bopFunctorBraided

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w'} C]
  [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R) {X Y WX WY U WX' WY' V : R.Obj}
  {G : X.1.carrier ⥤ Y.1.carrier} [G.Braided]
  (hG : Canon.IsCocontinuousLinear k (brFunctor G))
  (hG' : Canon.IsCocontinuousLinear k (brFunctor (bopFunctor G)))

/-- The counit after the label of a functor is the counit after that of its reverse. -/
theorem restricted_whiskerRight_counit_eq (πX : BrTensCat.Product X.1 (bopObj hR X).1 WX.1)
    (πY : BrTensCat.Product Y.1 (bopObj hR Y).1 WY.1)
    (π : BrTensCat.Product X.1 (bopObj hR Y).1 U.1) :
    L.restricted hR (brFunctor G) hG ▷ L.obj (bopObj hR Y) ≫ L.counit hR πY =
      L.obj X ◁ L.restrictedTarget hR (X := bopObj hR Y) (Y := bopObj hR X)
        (brFunctor (bopFunctor G)) hG' ≫ L.counit hR πX := by
  obtain ⟨H, _, i, hH, hi⟩ := exists_productMap πX π (𝟭 X.1.carrier)
    (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_id X.1)) (bopFunctor G)
    (isCocontinuousLinear_iff.2 hG')
  obtain ⟨HA, _, iA, hHA, hiA⟩ := exists_productMap π πY G (isCocontinuousLinear_iff.2 hG)
    (𝟭 Y.1.bop.carrier) (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_id Y.1.bop))
  replace hH : Canon.IsCocontinuousLinear k (brFunctor H) := isCocontinuousLinear_iff.1 hH
  replace hHA : Canon.IsCocontinuousLinear k (brFunctor HA) := isCocontinuousLinear_iff.1 hHA
  obtain ⟨c⟩ := exists_evaluation_exchange πX π πY G (isCocontinuousLinear_iff.2 hG) hH hHA i iA
  obtain ⟨h, e⟩ := L.exists_restricted_comp hR (brFunctor HA) hHA
    (Z := ⟨BrTensCat.vect k, R.obj_vect⟩) ⟨evaluation πY,
      hR.one_of_toTensCat_eq Y.2 WY.2 R.obj_vect rfl⟩
  rw [L.restricted_whiskerRight_counit hR hG π (H := brFunctor HA) hHA (inFstSquare iA)
      (isMonoidal_inFstSquare iA) (inSndSquare iA) (isMonoidal_inSndSquare iA),
    L.whiskerLeft_restrictedTarget_counit hR hG' π (H := brFunctor H) hH (inFstSquare i)
      (isMonoidal_inFstSquare i) (inSndSquare i) (isMonoidal_inSndSquare i),
    reassoc_of% e]
  exact congrArg (fun t => (L.productIso π).hom ≫ t)
    ((congrArg (· ≫ L.vectIso.inv) (L.arr_composite c).symm).trans (Category.assoc _ _ _))

/-- The unit before the label of a functor is the unit before that of its reverse. -/
theorem unit_whiskerLeft_restricted_eq (ρX : BrTensCat.Product (bopObj hR X).1 X.1 WX'.1)
    (ρY : BrTensCat.Product (bopObj hR Y).1 Y.1 WY'.1)
    (ρ : BrTensCat.Product (bopObj hR X).1 Y.1 V.1) :
    L.unit hR ρX ≫ L.obj (bopObj hR X) ◁ L.restricted hR (brFunctor G) hG =
      L.unit hR ρY ≫ L.restrictedTarget hR (X := bopObj hR Y) (Y := bopObj hR X)
        (brFunctor (bopFunctor G)) hG' ▷ L.obj Y := by
  obtain ⟨H, _, i, hH, hi⟩ := exists_productMap ρX ρ (𝟭 X.1.bop.carrier)
    (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_id X.1.bop)) G
    (isCocontinuousLinear_iff.2 hG)
  obtain ⟨HA, _, iA, hHA, hiA⟩ := exists_productMap ρ ρY (bopFunctor G)
    (isCocontinuousLinear_iff.2 hG') (𝟭 Y.1.carrier)
    (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_id Y.1))
  replace hH : Canon.IsCocontinuousLinear k (brFunctor H) := isCocontinuousLinear_iff.1 hH
  replace hHA : Canon.IsCocontinuousLinear k (brFunctor HA) := isCocontinuousLinear_iff.1 hHA
  obtain ⟨c⟩ :=
    exists_coevaluation_exchange ρX ρ ρY G (isCocontinuousLinear_iff.2 hG) hH hHA i iA
  obtain ⟨h, e⟩ := L.exists_comp_restrictedTarget hR (brFunctor HA) hHA
    (Z := ⟨BrTensCat.vect k, R.obj_vect⟩) ⟨coevaluation ρY,
      hR.one_of_toTensCat_eq Y.2 R.obj_vect WY'.2 rfl⟩
  rw [L.unit_whiskerLeft_restricted hR hG ρ (H := brFunctor H) hH (inFstSquare i)
      (isMonoidal_inFstSquare i) (inSndSquare i) (isMonoidal_inSndSquare i),
    L.unit_restrictedTarget_whiskerRight hR hG' ρ (H := brFunctor HA) hHA (inFstSquare iA)
      (isMonoidal_inFstSquare iA) (inSndSquare iA) (isMonoidal_inSndSquare iA),
    reassoc_of% e]
  exact congrArg (fun t => L.vectIso.hom ≫ t)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (L.productIso ρ).inv) (L.arr_composite c)))

end BraidedDualizability.DualLabels.Labels
