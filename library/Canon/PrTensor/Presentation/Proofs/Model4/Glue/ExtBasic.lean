import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Separating
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Detection of natural families on composites of cells

When a composition of a collage is universal, natural families between cocontinuous linear functors
out of the composite category are equal as soon as they agree on composites of two cells. This is
the tool by which an equation between cells of a glued plane is deduced from the same equation on
the two parts.

## Main results

* `BraidedDualizability.BrTensModel.isSeparating_mul`: composites separate.
* `BraidedDualizability.BrTensModel.app_eq_of_mul`: detection of one natural family.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The composites of a universal composition of a collage separate. -/
theorem isSeparating_mul {B : Collage k P} {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct) :
    IsSeparating k (Functor.uncurry.obj (B.comp h h')) :=
  isSeparating_pairs hu

/-- Natural families out of a composite category that agree on composites are equal. -/
theorem app_eq_of_mul {B : Collage k P} {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    {S S' : B.Cell i l (h.trans h') ⥤ L} (hS : IsCocontinuousLinear k S)
    (hS' : IsCocontinuousLinear k S') (f g : ∀ X, S.obj X ⟶ S'.obj X)
    (hf : ∀ {X X'} (w : X ⟶ X'), S.map w ≫ f X' = f X ≫ S'.map w)
    (hg : ∀ {X X'} (w : X ⟶ X'), S.map w ≫ g X' = g X ≫ S'.map w)
    (e : ∀ a b, f (B.mul h h' a b) = g (B.mul h h' a b)) (X : B.Cell i l (h.trans h')) :
    f X = g X :=
  (isSeparating_mul hu).app_eq hS hS' f g hf hg (fun x ↦ e x.1 x.2) X

end BraidedDualizability.BrTensModel

end
