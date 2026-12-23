import Canon.Topology.Instances.RealInfty
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# CW spaces, closed cells and direct limit topologies

* `Topology.CWSpace`: a Hausdorff space with a CW structure.
* `Topology.IsClosedCell`: being homeomorphic to a closed Euclidean disk.
* `Topology.directLimitTopology`: the topology of the union of a sequence of subspaces.
* `RealInfinity`: the topological vector space `ℝ^∞` of finitely supported real sequences, with the
  direct limit topology of the `ℝ^k`.
-/


open Set

noncomputable section

namespace Topology

def IsClosedCell (p : ℕ) (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty (Y ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1)

/-- A *CW space*: a Hausdorff space with a CW structure on the whole of it, that is, Mathlib's
cells and characteristic maps `Topology.CWComplex (univ : Set X)`.  These are the spaces with a
partition into cells in the sense of Whitehead (`Topology.nonempty_cwSpace_iff_exists_cells`), and
the spaces that are built by attaching `n`-disks for `n = 0, 1, 2, …`
(`Topology.nonempty_cwSpace_iff_nonempty_cwComplex`), with the same cells
(`Topology.isCWDecomposition_iff_exists_cwSpace`, `Topology.exists_cwSpace_iff_exists_cwComplex`).

See more: standard textbooks
Convention: the characteristic maps are part of the structure, with the sup-norm cube `[-1, 1]ⁿ` of `Fin n → ℝ` as the closed `n`-disk, as in Mathlib. -/
class CWSpace (X : Type*) [TopologicalSpace X] extends T2Space X, CWComplex (univ : Set X)

@[instance_reducible]
def directLimitTopology {X : Type*} (S : ℕ → Set X) (t : ∀ k, TopologicalSpace (S k)) :
    TopologicalSpace X :=
  ⨆ k, TopologicalSpace.coinduced ((↑) : S k → X) (t k)

end Topology

/-- The space `ℝ^∞` of the finitely supported real sequences as a topological real vector space,
`RealInfty`: coordinatewise operations and the direct limit topology of the coordinate subspaces.
Through the stages `RealInfinity.stage k` the topology is their direct limit topology.

See more: standard textbooks
Convention: sequences are indexed from `0`, so the `k`-th subspace `RealInfinity.stage k` consists of those vanishing from index `k` on, and `k = 0` gives the origin. -/
noncomputable abbrev RealInfinity : TopModuleCat.{0} ℝ := RealInfty

namespace RealInfinity

def stage (k : ℕ) : Set RealInfinity :=
  {x | ∀ i, k ≤ i → x i = 0}

@[instance_reducible]
def stageTopology (k : ℕ) : TopologicalSpace (stage k) :=
  TopologicalSpace.induced (fun x : stage k ↦ ⇑(x : RealInfinity)) inferInstance

end RealInfinity
