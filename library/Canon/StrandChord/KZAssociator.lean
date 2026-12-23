/-
The Knizhnik–Zamolodchikov associator in the completed algebra of chord diagrams on three strands.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.KZ.Associator
import Canon.StrandChord.Completion

/-!
# The Knizhnik–Zamolodchikov associator as a series of chord diagrams

Formal power series in two noncommuting variables are evaluated at two chords on three strands.
The Knizhnik–Zamolodchikov Drinfeld associator `Φ_KZ` is the value of the series `KZ.phi` at the
chords `u₁₂ / (2 π i)` and `u₂₃ / (2 π i)`.
-/

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R]

/-- The value `φ(c u₁₂, c u₂₃)` of a formal power series `φ(A, B)` in two noncommuting
variables at the multiples by the scalar `c` of the diagrams on three strands with one chord,
`u₁₂` joining the first two strands and `u₂₃` the last two: the term of degree `d` of `φ`
becomes a combination of diagrams with `d` chords. -/
noncomputable def evalChords (c : R) :
    GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)) →ₐ[R] CompletedChordAlgebra R (Fin 3) :=
  GradedCompletion.map
    (FreeAlgebra.lift R ![c • ChordAlgebra.of R (Fin 3) (Diagram.chord 0 1),
      c • ChordAlgebra.of R (Fin 3) (Diagram.chord 1 2)])
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun x => by
      fin_cases x <;>
        exact Submodule.smul_mem _ c (ChordAlgebra.of_chord_mem_degreePart R _ _))

end CompletedChordAlgebra

open CompletedChordAlgebra

/-- The Knizhnik–Zamolodchikov Drinfeld associator `Φ_KZ = φ(u₁₂ / (2 π i), u₂₃ / (2 π i))`: the
element of the completed algebra of chord diagrams on three strands with complex coefficients
got from the series `φ(A, B)` by putting for `A` and `B` the diagrams with one chord, joining
the first two strands and the last two strands, each divided by `2 π i`.

See more: le-murakami-universal-vk p.8
Convention: `φ` is the series `KZ.phi` of the reduced Knizhnik–Zamolodchikov equation, which carries no factor `1 / (2 π i)`, and the factor is put on the two chords; a source that writes the factor in the equation and puts the chords themselves for `A` and `B` has the same element. -/
noncomputable def kzAssociator : CompletedChordAlgebra ℂ (Fin 3) :=
  evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi

end StrandChord
