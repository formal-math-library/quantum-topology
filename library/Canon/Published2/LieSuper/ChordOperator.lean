/-
The endomorphism of a representation of a Lie superalgebra given by a chord diagram.
-/
import Canon.LieSuper.ClosedWeightSystem
import Canon.LieSuper.WeightSystem

/-!
# The operator of a chord diagram in a representation

The universal weight system of a metrized Lie superalgebra `g` sends a chord diagram to a central
element of `U(g)`, which acts in every representation of `g`. The supertrace of this operator is the
value of the weight system of the representation.

## Main definition

* `Published2.LieSuper.chordOperator hB hρ D`: the operator of the chord diagram `D`.
-/

noncomputable section

namespace Published2.LieSuper

open _root_.LieSuper

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K}

/-- The **operator of a chord diagram** `D` in a representation `ρ` of a Lie superalgebra `g`
metrized by a form `B`: the matrix `U(ρ) (φ_g D)` by which the value in `U(g)` of the universal
weight system at `D` acts. In a homogeneous basis `e_i` of `g` with dual basis `e_i^*` it is a sum
over the labellings of the chords by the indices `i`: the factors `ρ e_i` and `ρ e_i^*` stand at the
two ends of the chord with the label `i` and are multiplied in the order of the circle, with the
sign of the rearrangement of the odd factors.

See more: cdm-vassiliev-book p.175
See more: cdm-vassiliev-book p.176
Convention: Lie superalgebras over any field of characteristic zero; the source has complex Lie algebras, those without odd part, for which there are no signs. -/
def chordOperator (hB : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ)
    (D : ChordDiagram.OnCircles 1) : Matrix κ κ K :=
  hρ.envelopingMap (universalWeightSystem g B hB D)

end Published2.LieSuper
