import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.ModelTransfer

/-!
# Completeness descends along lifts to a larger universe

A diagram over `Γ` is a symmetric monoidal complete fold Segal space as soon as its lift to a
larger universe is, since the comparison with the lift is bijective.

## Main results

* `BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_of_ulift`
-/

universe w v

open CategoryTheory HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- A functor out of `Γ` whose lift to a larger universe is a symmetric monoidal complete fold
Segal space is one. -/
theorem isSymmetricMonoidalComplete_of_ulift {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : IsSymmetricMonoidalComplete
      (B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v})) :
    IsSymmetricMonoidalComplete B :=
  FFTEngine.isSymmetricMonoidalComplete_of_families (fun m => UTrans.down (B.obj m))
    (fun _ _ _ _ => rfl) (fun _ => UTrans.isBijective_down _) h

end BraidedDualizability.BrTensModel.Small
