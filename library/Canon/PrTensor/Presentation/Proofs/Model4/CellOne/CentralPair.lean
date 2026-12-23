import Canon.Bridge.Proofs.PrTensor.Central

/-!
# The central algebra of a pair of functors to the centre

The central algebra of two monoidal functors to the centre whose images centralize each other
restricts on the two factors to these functors, monoidally.

## Main definitions

* `BraidedDualizability.BrTensModel.pairLeftIso`, `BraidedDualizability.BrTensModel.pairRightIso`:
  the two restrictions.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} (T : PrTensor.TensCat k)
  (L : A.carrier ⥤ Center T.carrier) [L.Braided] (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
  (hR : ∀ x y : B.carrier, μ R x y ≫ R.map (B.braided.braiding y x).inv =
    (β_ (R.obj x) (R.obj y)).hom ≫ μ R y x)
  (hc : ∀ (a : A.carrier) (b : B.carrier),
    (β_ (L.obj a) (R.obj b)).hom ≫ (β_ (R.obj b) (L.obj a)).hom = 𝟙 _)
  (hLc : PrTensor.IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
  (hRc : PrTensor.IsCocontinuousLinear k (R ⋙ Center.forget T.carrier))

/-- The central algebra of a pair restricts on the first factor to the first functor. -/
def pairLeftIso : (ofPair T L R hR hc hLc hRc).left ≅ L :=
  PrTensorLemmas.sectLCompProdCompTensorIso L (R : B.bop.carrier ⥤ Center T.carrier)

/-- The restriction to the first factor is monoidally the first functor. -/
theorem pairLeftIso_isMonoidal : NatTrans.IsMonoidal (pairLeftIso T L R hR hc hLc hRc).hom :=
  PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso L (R : B.bop.carrier ⥤ Center T.carrier)
    rfl fun _ _ ↦ rfl

/-- The central algebra of a pair restricts on the second factor to the second functor. -/
def pairRightIso : (ofPair T L R hR hc hLc hRc).right ≅ (R : B.bop.carrier ⥤ Center T.carrier) :=
  PrTensorLemmas.sectRCompProdCompTensorIso L (R : B.bop.carrier ⥤ Center T.carrier)

/-- The restriction to the second factor is monoidally the second functor. -/
theorem pairRightIso_isMonoidal :
    @NatTrans.IsMonoidal B.bop.carrier _ _ _ _ _ _ _ (pairRightIso T L R hR hc hLc hRc).hom
      _ (inferInstance : R.Monoidal).toLaxMonoidal :=
  PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso L (R : B.bop.carrier ⥤ Center T.carrier)
    rfl fun _ _ ↦ rfl

end BraidedDualizability.BrTensModel
