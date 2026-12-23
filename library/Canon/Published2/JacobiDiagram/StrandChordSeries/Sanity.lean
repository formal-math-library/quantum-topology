import Canon.Lemmas.StrandChord.Completed
import Canon.Published2.JacobiDiagram.StrandChords.Sanity
import Canon.Published2.JacobiDiagram.StrandChordSeries

/-!
# Tests for the homomorphism on series of chord diagrams
-/

namespace Published2.JacobiDiagram.StrandChordSeriesTest

open Jacobi SmallDiagram StrandChord

section

variable (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]

/-- The terms of the series of Jacobi diagrams. -/
theorem component_ofStrandChordSeries (x : CompletedChordAlgebra k X) (d : ℕ) :
    GradedCompletion.component _ d (ofStrandChordSeries k X x) =
      ofStrandChords k X (GradedCompletion.component (ChordAlgebra.degreePart k X) d x) :=
  GradedCompletion.component_map _ _ d x

/-- Every series of Jacobi diagrams on strands comes from exactly one series of chord diagrams. -/
theorem bijective_ofStrandChordSeries : Function.Bijective (ofStrandChordSeries k X) :=
  (StrandResolution.completedDownEquiv k X).bijective

/-- Exponentials go to exponentials. -/
theorem ofStrandChordSeries_exp [Algebra ℚ k] (x : CompletedChordAlgebra k X) :
    ofStrandChordSeries k X (GradedCompletion.exp x) =
      GradedCompletion.exp (ofStrandChordSeries k X x) :=
  StrandResolution.completedDownEquiv_exp x

end

/-- The exponential of half a chord between two strands has half the edge between them as its term
of degree one. -/
theorem component_one_rMatrix :
    GradedCompletion.component _ 1
        (ofStrandChordSeries ℚ (Fin 2) (CompletedChordAlgebra.rMatrix ℚ (0 : Fin 2) 1)) =
      (1 / 2 : ℚ) • TangleSpace.of ℚ (fun _ : Fin 2 => SiteKind.interval)
        (strandChord (0 : Fin 2) 1) := by
  rw [component_ofStrandChordSeries, CompletedChordAlgebra.component_one_rMatrix, map_smul,
    ← StrandChordsSanity.ofStrandChords_oneChord]
  congr 3
  exact (one_div (2 : ℚ)).symm

end Published2.JacobiDiagram.StrandChordSeriesTest
