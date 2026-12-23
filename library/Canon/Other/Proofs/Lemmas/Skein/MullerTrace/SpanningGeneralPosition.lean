import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Spanning

/-!
# Spanning of the Muller algebra

Crossings can be resolved and every diagram without crossings can be moved into general position to
a given diagram, so simple multicurves span the Muller algebra of a marked surface with marked
points on the boundary.

## Main results

* `Canon.MarkedSurface.MullerAlgebra.span_irreducible`
* `Canon.MarkedSurface.MullerAlgebra.span_range_mk`
-/

noncomputable section

open Set

namespace Canon.MarkedSurface.MullerAlgebra

variable (S : MarkedSurface) (R : Type*) [CommRing R] (v : Rˣ)

/-- The classes of simple multicurves with simultaneous ends span the Muller algebra. -/
theorem span_irreducible (hS : S.BoundaryMarked) :
    Submodule.span R (mk R v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) = ⊤ :=
  span_irreducible_of_crossingCalculus S R v hS (crossingCalculus S) fun A _ hB =>
    CurveDiagram.exists_isotopic_isInGeneralPosition A hB

/-- The classes of links span the Muller algebra as a module. -/
theorem span_range_mk (hS : S.BoundaryMarked) :
    Submodule.span R (range (mk R v (S := S))) = ⊤ :=
  span_range_mk_of_crossingCalculus S R v hS (crossingCalculus S) fun A _ hB =>
    CurveDiagram.exists_isotopic_isInGeneralPosition A hB

end Canon.MarkedSurface.MullerAlgebra

end
