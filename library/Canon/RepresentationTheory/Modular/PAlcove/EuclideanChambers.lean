import Canon.RepresentationTheory.Modular.PAlcove
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The P-chambers of `Λ_ℝ`: the connected components of `W_P` minus its intersections with the
linear coroot hyperplanes `H_{α̌,0}` that do not contain `W_P`, taken in a topology that makes
`M` a Hausdorff topological real vector space of finite dimension, i.e. the Euclidean topology.
For `L = ∅` (`P = B`) these are the Weyl chambers.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, proof of Lemma 4.3.1, unnumbered, p. 45.
Catalogue: rt-def-p-chamber. -/
def euclideanPChambers [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
    [T2Space M] [FiniteDimensional ℝ M] (L : Set ι) : Set (Set M) :=
  P.pChambers L

/-- A Weyl chamber `C` of `Λ_ℝ` (a P-chamber for `L = ∅`, i.e. a component of the complement of
the coroot hyperplanes) is near the P-wall if its closure contains a P-chamber; chambers and
closure are taken in a topology that makes `M` a Hausdorff topological real vector space of
finite dimension, i.e. the Euclidean topology.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, proof of Lemma 4.3.1, unnumbered, p. 45.
Catalogue: rt-def-weyl-chamber-near-p-wall. -/
def IsNearPWallEuclidean [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
    [T2Space M] [FiniteDimensional ℝ M] (L : Set ι) (C : Set M) : Prop :=
  C ∈ P.euclideanPChambers ∅ ∧ ∃ D ∈ P.euclideanPChambers L, D ⊆ closure C

end RootPairing
