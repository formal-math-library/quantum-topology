import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularGamma
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.LabelMap
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Replaced

/-!
# The label map of a completion

A map from the underlying fold Segal spaces of the levels of a diagram over finite pointed sets
into a functor on Segal's category gives, on the globular parts of the levels, one natural map.
Where the first map is a completion, the second is a label map at every level.

## Main definitions and results

* `BraidedDualizability.BrTensModel.completionMap`: the natural map.
* `BraidedDualizability.BrTensModel.isLabelMap_completionMap`: it is a label map at every level.
-/

universe u

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {X : Canon.GammaSpace.{u} n}
  {B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map of the globular parts of the levels of a diagram into a completion of the underlying
fold Segal spaces. -/
def completionMap (i : ofGammaSpace X ⋙ underlyingSegal n ⟶ B) :
    ofGammaSpace (globularGamma X) ⟶ B where
  app m := (globularToUnderlying n).app ((ofGammaSpace X).obj m) ≫ i.app m
  naturality m l f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.app l) ?_).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (i.naturality f)).trans
        (Category.assoc _ _ _).symm)))
    exact (globularToUnderlying n).naturality ((ofGammaSpace X).map f)

/-- Into completions it is a label map at every level of an injectively fibrant diagram. -/
theorem isLabelMap_completionMap (hX : Canon.IsInjectivelyFibrant X)
    (i : ofGammaSpace X ⋙ underlyingSegal n ⟶ B) (hi : ∀ m, IsCompletion (i.app m))
    (m : HigherCat.SegalGamma) :
    IsLabelMap (globularι ((ofGammaSpace X).obj m)) ((completionMap i).app m) :=
  have hm : Canon.IsInjectivelyFibrant ((ofGammaSpace X).obj m) :=
    hX.gammaLevel (toCanonGamma.obj m)
  isLabelMap_globularι (X := (ofGammaSpace X).obj m) (B := B.obj m) hm (i := i.app m) (hi m)

end BraidedDualizability.BrTensModel

end
