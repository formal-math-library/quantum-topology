/-
The weight system of a Lie algebra on formal sums of chord diagrams on strands.
-/
import Canon.Published3.StrandChord.LieWeight
import Canon.StrandChord.Algebra

/-!
# The weight system of a Lie algebra on formal sums of chord diagrams

The weight system of a Lie algebra on chord diagrams on strands extends to formal sums, such as the
values of Kontsevich's integral, when a variable records the number of chords.

## Main definitions

* `Published3.strandLieWeightSeries B hB b hb ι`: the extended weight system, a map of algebras to
  the power series over the tensor power of the universal enveloping algebra.
-/

noncomputable section

namespace Published3

open StrandChord
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis κ K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **weight system of a Lie algebra** `L` on formal sums of chord diagrams on the strands `ι`,
with values in the power series `U(L)^⊗ι⟦h⟧`. A diagram `D` with `d` chords goes to `h ^ d` times
its value `strandLieWeight B hB b hb ι D`, and a formal sum of diagrams goes to the sum of their
values.

See more: le-murakami-universal-vk p.21
Convention: any invariant form with an orthonormal basis over a commutative ring, in place of a Killing form. -/
def strandLieWeightSeries :
    CompletedChordAlgebra K ι →ₐ[K] PowerSeries (⨂[K] _ : ι, UniversalEnvelopingAlgebra K L) :=
  (PowerSeries.mapAlgHom (strandLieWeight B hB b hb ι)).comp
    (GradedCompletion (ChordAlgebra.degreePart K ι)).val

end Published3

end
