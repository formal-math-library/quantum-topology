/-
Tests for the trivial series of chord diagrams.
-/
import Canon.Kontsevich.Integral.Sanity
import Canon.Published2.ChordSeries.TrivialSeries

/-!
# Tests for the trivial series of chord diagrams

On one circle the trivial series are the units of the completed algebras. The Kontsevich integral
of every link starts with the term of the trivial series; that of the round unknot is the trivial
series, and that of the hump is not.
-/

namespace Published2.ChordSeries.TrivialSeriesSanity

open ChordDiagram
open scoped Manifold

variable (R : Type*) [CommRing R] (k : ℕ)

/-- The term of degree zero of the trivial series of unframed diagrams is the class of the diagram
without chords, and the others vanish. -/
theorem term_trivialSeries (d : ℕ) :
    (trivialSeries R k).term 0 = ReducedSpace.of R (emptyDiagram k) ∧
      (trivialSeries R k).term (d + 1) = 0 :=
  ⟨rfl, rfl⟩

/-- The term of degree zero of the trivial series of framed diagrams is the class of the diagram
without chords, and the others vanish. -/
theorem term_framedTrivialSeries (d : ℕ) :
    (framedTrivialSeries R k).term 0 = emptyClass R k ∧
      (framedTrivialSeries R k).term (d + 1) = 0 :=
  ⟨rfl, rfl⟩

/-- On one circle the trivial series is the unit of the completed algebra of unframed chord
diagrams. -/
theorem trivialSeries_one : trivialSeries R 1 = 1 := by
  funext d
  exact Subtype.ext (Completed.one_apply d).symm

/-- On one circle the trivial series is the unit of the completed algebra of framed chord
diagrams. -/
theorem framedTrivialSeries_one : framedTrivialSeries R 1 = 1 := by
  funext d
  exact Subtype.ext (Space.Completed.one_apply d).symm

/-- The Kontsevich integral of a link starts with the term of degree zero of the trivial series. -/
theorem integral_apply_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    Kontsevich.integral L 0 = trivialSeries ℂ k 0 :=
  Subtype.ext (Kontsevich.IntegralSanity.integral_apply_zero L)

/-- The Kontsevich integral of the round unknot is the trivial series. -/
theorem integral_roundUnknot : Kontsevich.integral Kontsevich.roundUnknot = trivialSeries ℂ 1 :=
  Kontsevich.IntegralSanity.integral_roundUnknot.trans (trivialSeries_one ℂ).symm

/-- The Kontsevich integral of the hump, an unknot with four critical points of the height, is not
the trivial series: its term of degree two does not vanish. -/
theorem integral_hump_ne :
    Kontsevich.integral Kontsevich.IntegralSanity.hump ≠ trivialSeries ℂ 1 := fun h =>
  Kontsevich.IntegralSanity.integral_hump_apply_two_ne_zero
    (congrArg (fun s => (s 2 : ReducedSpace ℂ 1)) h)

end Published2.ChordSeries.TrivialSeriesSanity
