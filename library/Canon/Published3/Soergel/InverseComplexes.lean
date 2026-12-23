/-
Complexes of graded bimodules that are inverse to each other in the homotopy category.
-/
import Canon.Soergel.Homotopy
import Canon.Soergel.Tensor

/-!
# Inverse complexes of graded bimodules

The complexes of graded bimodules over a polynomial ring `R` have a tensor product with the unit
`R`. Rouquier's complexes `F_s` and `F_s⁻¹` of a simple reflection are inverse to each other for it
up to homotopy equivalence.

* `Published3.InverseComplexes.AreInverse`: two complexes are inverse to each other.
-/

namespace Published3.InverseComplexes

open Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- Two complexes of graded bimodules over a polynomial ring `R` are inverse to each other in the
homotopy category: both of their tensor products over `R` are homotopy equivalent to the bimodule
`R`, the unit of the tensor product. For Rouquier's complexes of a simple reflection this says that
`F_s ⊗ F_s⁻¹ ≃ R` and `F_s⁻¹ ⊗ F_s ≃ R`.

See more: jensen-2-braid-group p.11
See more: elias-khovanov-diagrammatics-soergel p.12
See more: elias-williamson-hodge-soergel p.32 -/
def AreInverse (M N : BimoduleComplex k n) : Prop :=
  (M.tensor N).HomotopyEquivalent (regular k n) ∧ (N.tensor M).HomotopyEquivalent (regular k n)

end Published3.InverseComplexes
