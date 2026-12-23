import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.CodimensionZero.Proofs.Evaluation

/-!
# Codimension zero in the induction on the dimension

In codimension zero the pointed form holds in every dimension at once, since the levels of a
target are Kan complexes and nothing more is used.

## Main results

* `TangleGeneral.evOriginEquivalence_codimensionZero`
-/

open Opposite

namespace TangleGeneral

/-- The pointed form of the tangle hypothesis holds in codimension zero. -/
theorem evOriginEquivalence_codimensionZero (n : ℕ) : EvOriginEquivalence 0 n :=
  fun C hC x => CodimensionZero.isWeakEquivalence_evOrigin n C (fun d => hC.kanComplex d.unop) x

end TangleGeneral
