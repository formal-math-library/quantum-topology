/-
The coproduct of the algebra of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.SplitSum

/-!
# The coproduct of the algebra of chord diagrams

A chord diagram on strands can be split by choosing some of its chords: the chosen chords form
one chord diagram on the same strands and the remaining chords another.  The coproduct sends a
diagram to the sum, over all these choices, of the tensor of the two diagrams.

## Main definitions

* `StrandChord.ChordAlgebra.comul R ι`: the coproduct `δ`, a linear map from the algebra of chord
  diagrams on the strands `ι` to its tensor square.
-/

namespace StrandChord

namespace ChordAlgebra

open TensorProduct

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The **coproduct** `δ` of the algebra of chord diagrams on the strands `ι`: the linear map
to the tensor square of the algebra whose value on the class of a chord diagram `D` is a sum
with one term for each way of dividing the chords of `D` between a first and a second part.
The term is the class of the diagram that has the chords of the first part and no others,
tensor the class of the diagram that has the chords of the second part and no others; both
diagrams lie on the strands of `D`, and their end points follow each other along each strand
as they do in `D`.  A part may have no chord, and the two parts are told apart, so that a
diagram with `n` chords gives `2 ^ n` terms.  The map is multiplicative, and with it the algebra
is a Hopf algebra.  For the strands `Fin p` this is the coproduct of the algebra `A(p)`,
`StrandChord.LinesAlgebra R p`, of chord diagrams on `p` lines.

See more: chmutov-duzhin-kontsevich-integral p.3
See more: chmutov-duzhin-kontsevich-integral p.3
Convention: any commutative ring of coefficients and any type of strands with decidable equality, where the source has `p` numbered lines; a part of the chords of a diagram is a valid chord set, so the default of `ofRaw` is not reached. -/
noncomputable def comul : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
  liftLinear R
    (fun D => ∑ C ∈ D.chords.powerset,
      of R ι (Diagram.ofRaw C) ⊗ₜ[R] of R ι (Diagram.ofRaw (D.chords \ C)))
    fun _ hT => sum_tmul_of_isFourTermQuad R hT

end ChordAlgebra

end StrandChord
