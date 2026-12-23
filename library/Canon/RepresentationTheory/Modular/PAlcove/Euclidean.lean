import Canon.RepresentationTheory.Modular.PAlcove
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The P-alcoves of `Λ_ℝ`: the connected components of `W_P` minus the affine coroot hyperplanes
`H_{α̌,n}` that do not contain `W_P`, taken in a topology that makes `M` a Hausdorff topological
real vector space of finite dimension, i.e. the Euclidean topology. For `L = ∅` (`P = B`) these
are the alcoves.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §3, unnumbered, p. 39.
Catalogue: rt-def-p-alcove. -/
def euclideanPAlcoves [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
    [T2Space M] [FiniteDimensional ℝ M] (L : Set ι) : Set (Set M) :=
  P.pAlcoves L

end RootPairing
