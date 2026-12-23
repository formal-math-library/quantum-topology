/-
The relations of an associator in the completed algebras of chord diagrams on strands.
-/
import Canon.StrandChord.Completion

/-!
# The relations of an associator

An associator is an element `Φ` of the completed algebra of chord diagrams on three strands that
satisfies four relations.  This file states the relations one by one, for any element `Φ`, with
the two sides of the pentagon relation and of the hexagon relation.  The hexagon relation is
stated for any value `S` of a crossing of two strands; `S = exp(u / 2)` gives the hexagon relation
of an associator, and `S = exp(-u / 2)`, the value of the inverse crossing, gives the second one.
-/

namespace Published2.ChordAssociator

open StrandChord CompletedChordAlgebra

noncomputable section

variable (R : Type*) [CommRing R]

/-- The map `x ↦ x ⊗ id` from chord diagrams on `n` strands to chord diagrams on `n + 1` strands:
every diagram keeps its chords on the first `n` strands, and a strand without chords is added
behind them.

See more: cdm-vassiliev-book p.311
Convention: the source uses it for `Φ` on three strands, here the number of strands is any. -/
def tensorId {n : ℕ} :
    CompletedChordAlgebra R (Fin n) →ₐ[R] CompletedChordAlgebra R (Fin (n + 1)) :=
  addStrand R (Fin.last n)

/-- The map `x ↦ id ⊗ x` from chord diagrams on `n` strands to chord diagrams on `n + 1` strands:
a strand without chords is added in front, and every diagram keeps its chords on the other `n`
strands.

See more: cdm-vassiliev-book p.311
Convention: the source uses it for `Φ` on three strands, here the number of strands is any. -/
def idTensor {n : ℕ} :
    CompletedChordAlgebra R (Fin n) →ₐ[R] CompletedChordAlgebra R (Fin (n + 1)) :=
  addStrand R 0

/-- The left-hand side `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id)` of the pentagon relation, an element on four
strands.

See more: cdm-vassiliev-book p.311
Convention: the strands are numbered from 0, so the source's `Δ₂` is `double R 1`. -/
def pentagonLeft (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 4) :=
  idTensor R Φ * double R 1 Φ * tensorId R Φ

/-- The right-hand side `Δ₃Φ · Δ₁Φ` of the pentagon relation, an element on four strands.

See more: cdm-vassiliev-book p.311
Convention: the strands are numbered from 0, so the source's `Δ₃` and `Δ₁` are `double R 2` and `double R 0`. -/
def pentagonRight (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 4) :=
  double R 2 Φ * double R 0 Φ

/-- The left-hand side `Φ²³¹ · Δ₂S · Φ` of the hexagon relation, for a crossing of two strands with
the value `S`.

See more: cdm-vassiliev-book p.311
Convention: the strands are numbered from 0, so the source's `Δ₂` is `double R 1`; `S` is any element on two strands, where the source has `S = exp(u / 2)` for the diagram `u` with one chord. -/
def hexagonLeft (S : CompletedChordAlgebra R (Fin 2)) (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 3) :=
  permute R (finRotate 3) Φ * double R 1 S * Φ

/-- The right-hand side `S₁₃ · Φ²¹³ · S₁₂` of the hexagon relation, for a crossing of two strands
with the value `S`: here `S_ij` is `S` on the strands `i` and `j`, with a third strand without
chords.

See more: cdm-vassiliev-book p.311
Convention: `S` is any element on two strands, where the source has `S = exp(u / 2)` for the diagram `u` with one chord, and then `S_ij` is `exp(u_ij / 2)`. -/
def hexagonRight (S : CompletedChordAlgebra R (Fin 2)) (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 3) :=
  addStrand R 1 S * permute R (Equiv.swap 0 1) Φ * tensorId R S

/-- Strong invertibility of an element `Φ` on three strands: deleting any one of the strands
sends `Φ` to `1`.

See more: cdm-vassiliev-book p.311 -/
def IsStronglyInvertible (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  ∀ i : Fin 3, delete R i Φ = 1

/-- Skew symmetry of an element `Φ` on three strands: the image `Φ³²¹` of `Φ` under the exchange of
the first and the last strand is the inverse of `Φ`, on both sides.

See more: cdm-vassiliev-book p.311 -/
def IsSkewSymmetric (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  Φ * permute R (Equiv.swap 0 2) Φ = 1 ∧ permute R (Equiv.swap 0 2) Φ * Φ = 1

/-- The pentagon relation `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id) = Δ₃Φ · Δ₁Φ`.

See more: cdm-vassiliev-book p.311 -/
def SatisfiesPentagon (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  pentagonLeft R Φ = pentagonRight R Φ

variable [Algebra ℚ R]

/-- The hexagon relation `Φ²³¹ · Δ₂R · Φ = R₁₃ · Φ²¹³ · R₁₂` with `R = exp(u / 2)`, where `u` is the
diagram on two strands with one chord.

See more: cdm-vassiliev-book p.311 -/
def SatisfiesHexagon (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  hexagonLeft R (rMatrix R 0 1).val Φ = hexagonRight R (rMatrix R 0 1).val Φ

/-- The second hexagon relation, the one for the inverse crossing, whose value is
`R⁻¹ = exp(-u / 2)`: it says `Φ²³¹ · Δ₂R⁻¹ · Φ = R₁₃⁻¹ · Φ²¹³ · R₁₂⁻¹`.

See more: cdm-vassiliev-book p.316; bar-natan-dancso-w-knotted-ii p.49
Convention: for an invertible `Φ` this is the relation `(Φ³¹²)⁻¹ · Δ₁R · Φ⁻¹ = R₁₃ · (Φ¹³²)⁻¹ · R₂₃` of the first source with both sides inverted and the strands renumbered. -/
def SatisfiesInverseHexagon (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  hexagonLeft R (rMatrix R 0 1)⁻¹.val Φ = hexagonRight R (rMatrix R 0 1)⁻¹.val Φ

end

end Published2.ChordAssociator
