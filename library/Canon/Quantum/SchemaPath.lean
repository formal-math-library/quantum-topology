import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Quantum.TopologicalOrder
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# Paths of Hamiltonian schemas and families whose energy gaps stay open

## Main definitions

* `Quantum.HamiltonianSchema.IsPath`: the paths of Hamiltonian schemas.
* `ComplementaryLemmas.GapStaysOpen`: the families whose energy gaps do not close.
-/

namespace Quantum

variable {d : ℕ} {c : Set ℕ}

/-- The family `γ` of Hamiltonian schemas, indexed by the closed interval `[0, 1]`, is a
*path*: for every complex `K` and every set `s` of its vertices, the term of `s` in the schema
`γ t`, a matrix on the configurations of the qudits in the closed star of `s`, depends
continuously on `t`. -/
def HamiltonianSchema.IsPath (γ : unitInterval → HamiltonianSchema d c) : Prop :=
  ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
    Continuous fun t => (γ t).localTerm K s

end Quantum

namespace ComplementaryLemmas

open Quantum

/-- The energy gaps of the schemas `γ t`, `0 ≤ t ≤ 1`, *stay open*, for the size function `size`:
for every closed surface `Y` there are constants `Λ > 0` and `ξ > 0`, the same for all `t`, such
that every energy of the Hamiltonian that `γ t` gives to a triangulation `T` of `Y` lies above the
ground energy by at most `exp (-ξ * c)` or by at least `Λ`, where `c` is the size of `T`. -/
def GapStaysOpen {d : ℕ} {c : Set ℕ} (size : ∀ n : ℕ, AbstractSimplicialComplex (Fin n) → ℝ)
    (γ : unitInterval → HamiltonianSchema d c) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y],
    ∃ Λ > (0 : ℝ), ∃ ξ > (0 : ℝ), ∀ (t : unitInterval) (T : TriangulationB Y) (E : ℝ),
      Module.End.HasEigenvalue ((γ t).hamiltonian T.complex).toLinearMap (E : ℂ) →
        E ≤ groundEnergy ((γ t).hamiltonian T.complex) +
            Real.exp (-(ξ * size T.numVertices T.complex)) ∨
          groundEnergy ((γ t).hamiltonian T.complex) + Λ ≤ E

end ComplementaryLemmas
