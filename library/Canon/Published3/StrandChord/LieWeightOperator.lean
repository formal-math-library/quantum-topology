/-
The action of chord diagrams and permutations of strands on a tensor power of a representation.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeightSeries
import Canon.Published3.ChordDiagram.StrandGroup

/-!
# The action of chord diagrams on a tensor power of a representation

A representation `V` of a Lie algebra with an invariant form turns formal sums of chord diagrams on
strands into series of operators on the tensor power of `V` with one factor for each strand.
Together with the permutations of the factors this gives, for an associator, series of operators
that represent the braid group.

## Main definitions

* `Published3.strandLieWeightOperator B hB b hb ρ ι`: the homomorphism from the semidirect product
  of the invertible formal sums and the permutations of the strands to the series of operators.
-/

noncomputable section

namespace Published3

open StrandChord CompletedChordAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis κ K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V)
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **action of chord diagrams and permutations on a tensor power** of a representation `ρ` of a
Lie algebra on `V`: the homomorphism from the pairs `(D, s)` of an invertible formal sum `D` of
chord diagrams on the strands `ι` and a permutation `s` of the strands to the power series of
operators on the tensor power of `V` with one factor for each strand.

The pair `(D, s)` goes to the product of two operators. The permutation is applied first: it moves
the factor at the strand `a` to the strand `s a`. Then the weight of `D` for the Lie algebra, a
series of tensors over its enveloping algebra, acts factor by factor through `ρ`.

See more: standard textbooks -/
def strandLieWeightOperator :
    StrandGroup K ι →* PowerSeries (Module.End K (⨂[K] _ : ι, V)) where
  toFun p := PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift K ρ)).toRingHom
    (strandLieWeightSeries B hB b hb ι p.left.val) * PowerSeries.C (permEnd p.right)
  map_one' := by simp
  map_mul' p q := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Units.val_mul,
      map_mul (strandLieWeightSeries B hB b hb ι), map_mul (PowerSeries.map _), map_mul permEnd,
      map_mul PowerSeries.C, mul_assoc, ← mul_assoc (PowerSeries.map _ _) (PowerSeries.C _)]
    exact (congrArg (_ * ·) (congrArg (· * _) (map_tensorEnd_permute_mul _ p.right _))).trans
      (by simp only [mul_assoc])

end Published3

end
