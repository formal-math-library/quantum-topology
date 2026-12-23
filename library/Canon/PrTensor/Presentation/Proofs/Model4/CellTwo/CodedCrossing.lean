import Canon.PrTensor.Presentation.Proofs.Model.CodeMapEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CrossingTransport

/-!
# Crossings on codes of bimodule categories

A crossing of `x` and `y` on a presentable bimodule category gives one of their codes on the code
of the category, at any objects of the codes identified with `x` and `y`. Passing cocontinuous
bimodule functors to the codes preserves and reflects the crossings they carry.

## Main definitions

* `BraidedDualizability.BrTensModel.codedCrossing`: a crossing on codes.

## Main results

* `BraidedDualizability.BrTensModel.carriesCrossing_codeMap_iff`: coded functors carry coded
  crossings exactly when the functors carry the crossings.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  (M : Canon.TensorCatBimodule S T) {N : Canon.TensorCatBimodule S T}
  {x : S.carrier} {y : T.carrier} {x' : (TensModel.TensorCat.code S).Obj}
  {y' : (TensModel.TensorCat.code T).Obj} (a : (TensModel.TensorCat.decode S).obj x' ≅ x)
  (b : (TensModel.TensorCat.decode T).obj y' ≅ y)

/-- A crossing seen at objects of the codes, in the category itself. -/
def decodedCrossing (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y) (m : M.carrier) :
    x' ⊙ₗ m ≅ m ⊙ᵣ y' :=
  ((MonoidalLeftAction.actionRight S.carrier m).mapIso a ≪≫ e m ≪≫
    ((MonoidalRightAction.actionLeft T.carrier m).mapIso b).symm :
      (TensModel.TensorCat.decode S).obj x' ⊙ₗ m ≅ m ⊙ᵣ (TensModel.TensorCat.decode T).obj y')

/-- A crossing on the code of a bimodule category. -/
def codedCrossing (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (n : (TensModel.TensorCatBimodule.code M).Obj) : x' ⊙ₗ n ≅ n ⊙ᵣ y' :=
  (TensModel.TensorCatBimodule.encode M).toFunctor.mapIso
    (decodedCrossing M a b e ((TensModel.TensorCatBimodule.decode M).toFunctor.obj n))

variable {M}

/-- The decoded crossing is natural when the crossing is. -/
theorem decodedCrossing_naturality {e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y}
    (he : ∀ {m m' : M.carrier} (g : m ⟶ m'), x ⊴ₗ g ≫ (e m').hom = (e m).hom ≫ g ⊵ᵣ y)
    {m m' : M.carrier} (g : m ⟶ m') :
    x' ⊴ₗ g ≫ (decodedCrossing M a b e m').hom = (decodedCrossing M a b e m).hom ≫ g ⊵ᵣ y' := by
  change (TensModel.TensorCat.decode S).obj x' ⊴ₗ g ≫ a.hom ⊵ₗ m' ≫ (e m').hom ≫ m' ⊴ᵣ b.inv =
    (a.hom ⊵ₗ m ≫ (e m).hom ≫ m ⊴ᵣ b.inv) ≫ g ⊵ᵣ (TensModel.TensorCat.decode T).obj y'
  rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% (he g), Category.assoc,
    Category.assoc, ← MonoidalRightAction.action_exchange]

/-- The coded crossing is natural when the crossing is. -/
theorem codedCrossing_naturality {e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y}
    (he : ∀ {m m' : M.carrier} (g : m ⟶ m'), x ⊴ₗ g ≫ (e m').hom = (e m).hom ≫ g ⊵ᵣ y)
    {n n' : (TensModel.TensorCatBimodule.code M).Obj} (g : n ⟶ n') :
    x' ⊴ₗ g ≫ (codedCrossing M a b e n').hom = (codedCrossing M a b e n).hom ≫ g ⊵ᵣ y' := by
  change (TensModel.TensorCatBimodule.encode M).toFunctor.map _ ≫
      (TensModel.TensorCatBimodule.encode M).toFunctor.map _ =
    (TensModel.TensorCatBimodule.encode M).toFunctor.map _ ≫
      (TensModel.TensorCatBimodule.encode M).toFunctor.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (TensModel.TensorCatBimodule.encode M).toFunctor.map
    (decodedCrossing_naturality a b he _)

/-- Decoding carries the coded crossing to the crossing. -/
theorem carriesCrossing_decode (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y) :
    CarriesCrossing (TensModel.TensorCatBimodule.decode M) (fun n ↦ (codedCrossing M a b e n).hom)
      fun m ↦ (decodedCrossing M a b e m).hom := by
  intro n
  exact ((TensModel.TensorCatBimodule.codeEquivalence M).symm.unit.naturality
    (decodedCrossing M a b e ((TensModel.TensorCatBimodule.decode M).toFunctor.obj n)).hom).symm

/-- Encoding carries the crossing to the coded crossing. -/
theorem carriesCrossing_encode {e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y}
    (he : ∀ {m m' : M.carrier} (g : m ⟶ m'), x ⊴ₗ g ≫ (e m').hom = (e m).hom ≫ g ⊵ᵣ y) :
    CarriesCrossing (TensModel.TensorCatBimodule.encode M)
      (fun m ↦ (decodedCrossing M a b e m).hom) fun n ↦ (codedCrossing M a b e n).hom := by
  intro m
  exact ((TensModel.TensorCatBimodule.encode M).toFunctor.map_comp _ _).symm.trans
    ((congrArg (TensModel.TensorCatBimodule.encode M).toFunctor.map
      (decodedCrossing_naturality a b he _)).trans
        ((TensModel.TensorCatBimodule.encode M).toFunctor.map_comp _ _))

/-- A coded functor carries coded crossings exactly when the functor carries the crossings. -/
theorem carriesCrossing_codeMap_iff (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    {e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y} {e' : ∀ n : N.carrier, x ⊙ₗ n ≅ n ⊙ᵣ y}
    (he : ∀ {m m' : M.carrier} (g : m ⟶ m'), x ⊴ₗ g ≫ (e m').hom = (e m).hom ≫ g ⊵ᵣ y)
    (he' : ∀ {n n' : N.carrier} (g : n ⟶ n'), x ⊴ₗ g ≫ (e' n').hom = (e' n).hom ≫ g ⊵ᵣ y) :
    CarriesCrossing ((TensModel.TensorCatBimodule.codeMap M N).obj F).obj
        (fun n ↦ (codedCrossing M a b e n).hom) (fun n ↦ (codedCrossing N a b e' n).hom) ↔
      CarriesCrossing F.obj (fun m ↦ (e m).hom) fun n ↦ (e' n).hom := by
  refine (carriesCrossing_conjugate_iff (carriesCrossing_decode a b e)
    (carriesCrossing_encode a b he') (decodedCrossing_naturality a b he)
    (decodedCrossing_naturality a b he')).trans (forall_congr' fun m ↦ ?_)
  change μₗ F.obj.toFunctor ((TensModel.TensorCat.decode S).obj x') m ≫
      F.obj.toFunctor.map (a.hom ⊵ₗ m ≫ (e m).hom ≫ m ⊴ᵣ b.inv) =
    (a.hom ⊵ₗ F.obj.toFunctor.obj m ≫ (e' (F.obj.toFunctor.obj m)).hom ≫
      F.obj.toFunctor.obj m ⊴ᵣ b.inv) ≫
        μᵣ F.obj.toFunctor m ((TensModel.TensorCat.decode T).obj y') ↔ _
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (μₗ_naturality_left F.obj.toFunctor a.hom m),
    μᵣ_naturality_right F.obj.toFunctor m b.inv, cancel_epi, ← Category.assoc,
    ← Category.assoc, cancel_mono]

end BraidedDualizability.BrTensModel

end
