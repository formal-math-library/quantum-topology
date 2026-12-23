import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ClassBasics
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition

/-!
# The class of a free composition

The lattices realised by free compositions with loop values `φ` and `√2`, the index `2` over the
smaller factor and `(3 + √5) / 2` above it, are isomorphic to one another.

## Main results

* `FarTopology.Subfactor.IsFreeRealised.isomorphic`: they form one class.
-/

open LambdaLattice SmallIndexSubfactors
open scoped goldenRatio

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u

variable {𝔄 𝔅 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The lattice is the standard invariant of a free composition of inclusions of index `2` and
`(3 + √5) / 2`, the index `2` over the smaller factor. -/
def IsFreeRealised (L : LambdaLattice 𝔄) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (N M : VonNeumannAlgebra K), FreeComposition.IsFreeComposition φ (√2) N M ∧
      IsStandardInvariant N M L.toCommutingSquareLattice

/-- Lattices realised by free compositions are isomorphic. -/
theorem IsFreeRealised.isomorphic {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : IsFreeRealised.{u} L) (h' : IsFreeRealised.{u} L') : L.Isomorphic L' := by
  obtain ⟨K, _, _, _, N, M, hFC, hL⟩ := h
  obtain ⟨K', _, _, _, N', M', hFC', hL'⟩ := h'
  exact (haveIsomorphic_iff hL hL').1 (hFC.haveIsomorphicStandardInvariants hFC')

end FarTopology.Subfactor
