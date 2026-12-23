import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcSides
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordCurve
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.TQFT.BHMV.Representation
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The slice of a coloured point

The state space of genus `g + 1` whose first handle is cut off by the chord curve stands in for a
surface of genus `g` with a coloured point: the slice of colour `j` consists of the vectors on
which the chord curve acts by the value of `j` and the curve across the first hole by that of
`j / 2`.

## Main definitions

* `Canon.BHMVPlanar.petalSlice`

## Main results

* `Canon.BHMVPlanar.mem_petalSlice`
-/

noncomputable section

open Canon.Skein.Encircling (loopEigen)

namespace Canon.BHMVPlanar

variable {R : Type*} [CommRing R] (A : Rˣ) (g j : ℕ)

/-- The joint eigenspace of the chord curve and of the curve across the first hole, in genus
`g + 1`, for the colours `j` and `j / 2`. -/
def petalSlice : Submodule R (bhmvStateSpace R A [g + 1]) :=
  (Module.End.eigenspace
      (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ R A (StandardSurface.chordCurve (g + 1) g.succ_pos).flatLift))
      (loopEigen A j)) ⊓
    Module.End.eigenspace
      (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ R A (StandardSurface.arcCurve (g + 1) true g.succ_pos).flatLift))
      (loopEigen A (j / 2))

variable {A g j}

/-- A vector of the slice is one that the two curves multiply by the two values. -/
theorem mem_petalSlice {v : bhmvStateSpace R A [g + 1]} :
    v ∈ petalSlice A g j ↔
      bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ R A (StandardSurface.chordCurve (g + 1) g.succ_pos).flatLift) v =
        loopEigen A j • v ∧
      bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ R A
            (StandardSurface.arcCurve (g + 1) true g.succ_pos).flatLift) v =
        loopEigen A (j / 2) • v := by
  rw [petalSlice, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

end Canon.BHMVPlanar

end
