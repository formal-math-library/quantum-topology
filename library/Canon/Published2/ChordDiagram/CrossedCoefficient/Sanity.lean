import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Canon.Published2.ChordDiagram.CrossedCoefficient

/-!
# Tests for the weight system of order two

The class of the diagram with two crossing chords is a basis of the part of degree two of the space
of unframed chord diagrams, and the functional gives the coefficient. It is the symbol of the
coefficient `c_2` of the Conway polynomial.
-/

namespace Published2.CrossedCoefficientTests

open CrossedChords ChordDiagram
open scoped Manifold

variable (R : Type*) [CommRing R]

/-- The coefficient is `1` on the diagram with two crossing chords. -/
theorem coefficient_crossed : coefficient R (ReducedSpace.of R crossed) = 1 :=
  Finsupp.single_eq_same

/-- The coefficient is `0` on all other diagrams. -/
theorem coefficient_of_ne {D : OnCircles 1} (h : D ≠ crossed) :
    coefficient R (ReducedSpace.of R D) = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- The coefficient is `0` on the diagram with two parallel chords. -/
theorem coefficient_parallel :
    coefficient R (ReducedSpace.of R (.mk ![[0, 0, 1, 1]] (by decide))) = 0 :=
  coefficient_of_ne R (by decide)

/-- A chord diagram of order two other than the one with crossing chords has an isolated chord. -/
theorem hasIsolatedChord {D : OnCircles 1} (hD : D.order = 2) (h : D ≠ crossed) :
    D.HasIsolatedChord := by
  have key : ∀ D ∈ OnCircles.ofOrder 1 2, D ≠ crossed → D.HasIsolatedChord := by decide
  exact key D (OnCircles.mem_ofOrder.2 hD) h

/-- Every unframed chord diagram of degree two is the multiple of the diagram with two crossing
chords by its coefficient. -/
theorem eq_coefficient_smul {x : ReducedSpace R 1} (hx : x ∈ ReducedSpace.degree R 1 2) :
    x = coefficient R x • ReducedSpace.of R crossed := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    by_cases h : D = crossed
    · rw [h, coefficient_crossed, one_smul]
    · rw [coefficient_of_ne R h, zero_smul]
      exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hasIsolatedChord hD h)
  | zero => rw [map_zero, zero_smul]
  | add x y _ _ hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | smul r x _ hx => rw [map_smul, smul_eq_mul, mul_smul, ← hx]

/-- On the diagrams of order two the coefficient is the symbol of the Casson invariant, the
coefficient `c_2` of the Conway polynomial. -/
theorem isSymbolAt_coefficient {D : OnCircles 1} (hD : D.order = 2) :
    Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient 2 : ℚ))
      D (coefficient ℚ (ReducedSpace.of ℚ D)) := by
  by_cases h : D = crossed
  · have h' := MelvinMorton.isSymbolAt_conwayCoefficient D
    rw [hD] at h'
    subst h
    rwa [crossed, Jacobi.conwayWeight_ofChordDiagram ℚ, if_pos (by decide), ← crossed,
      ← coefficient_crossed ℚ] at h'
  · have h' := MelvinMorton.isSymbolAt_conwayCoefficient_zero_of_hasIsolatedChord
      (hasIsolatedChord hD h)
    rwa [hD, ← coefficient_of_ne ℚ h] at h'

end Published2.CrossedCoefficientTests
