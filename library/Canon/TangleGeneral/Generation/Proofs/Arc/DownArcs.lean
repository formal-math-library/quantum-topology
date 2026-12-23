import Canon.TangleGeneral.Generation.Proofs.Arc.Assemble
import Canon.TangleGeneral.Generation.Proofs.Arc.SlotReadingMaximum
import Canon.TangleGeneral.Generation.Proofs.Arc.SlotSign

/-!
# The new families of the step to the maxima are downward arcs

Every new family of the step to the maxima in a slot of gaps is a centred arc which runs downwards
from its maxima, hence the family of a downward framed arc, as the reading of its slot requires.

## Main results

* `TangleGeneral.Generation.hasDownArcs`: the new families are those of downward framed arcs.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)

/-- **The new families with one maximum in a slot of gaps are those of downward framed arcs.** -/
theorem hasDownArcs : HasDownArcs K := fun c _ z ht ↦
  ((isCentredStep_oneMaximum k).isCentredArc c z (z.2.1.2.resolve_left z.2.2).2
    ht).exists_toMarked_eq (up := false) (sideSign_mul_heightDeriv_pos_maximum z)

end TangleGeneral.Generation
