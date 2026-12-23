import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.PrTensor.CenteredFunctor
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Cells
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CodedCrossing

/-!
# Centered bimodule functors and coded crossings

A bimodule functor between centered bimodule categories is centered exactly when its code carries
the coded crossings of the pairs `(a, 𝟙)` and `(𝟙, b)`: centering at a general pair follows from
these two by the multiplicativity of centered structures.

## Main definitions

* `BraidedDualizability.BrTensModel.centeredCrossing`: the centering at a pair, on codes.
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
  (M : PrTensor.CenteredBimod C D) {N : PrTensor.CenteredBimod C D}

/-- The centering at a pair, on the code of the bimodule category. -/
def centeredCrossing (p : A.carrier × B.bop.carrier)
    (n : (TensModel.TensorCatBimodule.code (bimod M.toBimodCatB)).Obj) :
    (TensModel.TensorCat.encode (tens C.toTensCat)).obj (C.functor.obj p).1 ⊙ₗ n ≅
      n ⊙ᵣ (TensModel.TensorCat.encode (tens D.toTensCat)).obj (D.functor.obj p).1 :=
  codedCrossing (bimod M.toBimodCatB)
    ((TensModel.TensorCat.encodeDecodeIso (tens C.toTensCat)).app (C.functor.obj p).1)
    ((TensModel.TensorCat.encodeDecodeIso (tens D.toTensCat)).app (D.functor.obj p).1)
    (M.centering p) n

/-- The centering at a fixed pair is natural. -/
theorem centering_natural (p : A.carrier × B.bop.carrier) {m m' : M.carrier} (g : m ⟶ m') :
    (C.functor.obj p).1 ⊴ₗ g ≫ (M.centering p m').hom =
      (M.centering p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1 := by
  simpa using M.centering_naturality (𝟙 p) g

/-- The coded centering is natural. -/
theorem centeredCrossing_naturality (p : A.carrier × B.bop.carrier)
    {n n' : (TensModel.TensorCatBimodule.code (bimod M.toBimodCatB)).Obj} (g : n ⟶ n') :
    (TensModel.TensorCat.encode (tens C.toTensCat)).obj (C.functor.obj p).1 ⊴ₗ g ≫
        (centeredCrossing M p n').hom =
      (centeredCrossing M p n).hom ≫
        g ⊵ᵣ (TensModel.TensorCat.encode (tens D.toTensCat)).obj (D.functor.obj p).1 :=
  codedCrossing_naturality _ _ (centering_natural M p) g

variable {M}

/-- The code of a bimodule functor carries the coded centering at a pair exactly when the functor
commutes with the centering there. -/
theorem carriesCrossing_centeredCrossing_iff (F : M.toBimodCatB ⟶ N.toBimodCatB)
    (p : A.carrier × B.bop.carrier) :
    CarriesCrossing ((TensModel.TensorCatBimodule.codeMap (bimod M.toBimodCatB)
          (bimod N.toBimodCatB)).obj (toBimHom F)).obj
        (fun n ↦ (centeredCrossing M p n).hom) (fun n ↦ (centeredCrossing N p n).hom) ↔
      Crossing.Commutes F.toBimoduleFunctor.toFunctor (M.centering p) (N.centering p) :=
  (carriesCrossing_codeMap_iff _ _ _ (centering_natural M p) (centering_natural N p)).trans
    (forall_congr' fun m ↦
      μ_comm_iff_δ_comm F.toBimoduleFunctor.toFunctor _ _ m _ _)

end BraidedDualizability.BrTensModel

end
