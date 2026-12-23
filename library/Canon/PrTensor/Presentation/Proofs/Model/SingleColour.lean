import Canon.PrTensor.Presentation.Proofs.Model.ColourInduction

/-!
# The single colour of one point

## Main results

* `BraidedDualizability.TensModel.isSingleColour_one`
-/

namespace BraidedDualizability.TensModel

/-- The only point of one is a single point. -/
theorem isSingleColour_one : IsSingleColour fun (_ : Fin 1) (_ : Fin 1) ↦ true := fun a x ↦
  iff_of_true rfl (Subsingleton.elim x a)

end BraidedDualizability.TensModel
