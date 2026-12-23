/-
Associators in the completed algebra of chord diagrams on three strands, in the form of Drinfeld.
-/
import Canon.StrandChord.Associator

/-!
# Drinfeld associators of chord diagrams

An associator is an element `Φ` of the completed algebra `Â(3)` of chord diagrams on three
strands that is strongly invertible, skew symmetric and satisfies the pentagon relation in
`Â(4)` and the hexagon relation in `Â(3)`.

## Main definitions

* `StrandChord.IsChordAssociator R Φ`: the element `Φ` is an associator.
-/

namespace StrandChord

open CompletedChordAlgebra

/-- The element `Φ` of the completed algebra `Â(3)` of chord diagrams on three numbered strands
is an **associator** in the sense of Drinfeld. With `ε_i` the deletion of the strand `i`, `Δ_i`
the doubling of the strand `i`, `Φ^{ijk}` the image of `Φ` under the permutation of the strands
written `ijk`, `R = exp (t / 2)` for the diagram `t` on two strands with one chord and
`R_ij = exp (u_ij / 2)` for the diagram `u_ij` on three strands with one chord joining the
strands `i` and `j`, four conditions are asked:

* strong invertibility, `ε₁ Φ = ε₂ Φ = ε₃ Φ = 1`;
* skew symmetry, `Φ⁻¹ = Φ^{321}`;
* the pentagon relation `(id ⊗ Φ) * Δ₂ Φ * (Φ ⊗ id) = Δ₃ Φ * Δ₁ Φ` on four strands, where
  `id ⊗ Φ` and `Φ ⊗ id` are `Φ` with a strand without chords added on the left and on the right;
* the hexagon relation `Φ^{231} * Δ₂ R * Φ = R₁₃ * Φ^{213} * R₁₂`.

See more: cdm-vassiliev-book p.311
See more: cdm-vassiliev-book p.310
Convention: the four conditions are the fields of `StrandChord.IsAssociator`, where the strands are numbered from 0 and `Φ⁻¹ = Φ^{321}` is stated as both products being 1; the coefficients form any commutative ring containing the rationals. -/
def IsChordAssociator (R : Type*) [CommRing R] [Algebra ℚ R]
    (Φ : CompletedChordAlgebra R (Fin 3)) : Prop :=
  IsAssociator R Φ

end StrandChord
