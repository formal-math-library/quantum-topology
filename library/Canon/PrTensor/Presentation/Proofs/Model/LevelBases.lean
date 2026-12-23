import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage

/-!
# Bases in a level diagram

Pairs are a base of a Deligne–Kelly product, so at every category of cells the pairs of cells of
two colours are a base for the cells of their sum.

## Main results

* `BraidedDualizability.TensModel.LevelData.IsMoritaLevel.isBase_pairs`.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {L : LevelData k m P}

/-- The products of a level diagram have their pairs as bases. -/
theorem LevelData.IsMoritaLevel.isBase_pairs (hL : L.IsMoritaLevel) {T U W : Fin m → Bool}
    (s : IsColourSum T U W) (i j : P) (h : i ≤ j) : IsBase k ((L.prod s).pairs i j h) :=
  TensModel.isBase_pairs ((hL.isDeligneProduct s i j h).of_iso
    (Functor.currying.unitIso.app _))

end BraidedDualizability.TensModel

end
