/-
The representations of the group of a punctured surface in `SL(2)` with given traces at the
punctures.
-/
import Canon.Published2.PuncturedSurfaceGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Relative representation varieties

The homomorphisms from the group of a punctured surface to `SL(2)` whose traces at the loops round
the punctures are prescribed form a relative representation variety.  The holonomies of the complete
hyperbolic structures of finite area lift to representations with the trace `-2` at every puncture.

## Main definitions

* `Published2.PuncturedSurfaceGroup.relativeRepresentations t`: the relative representation variety
  for the traces `t`.
-/

open scoped MatrixGroups

namespace Published2.PuncturedSurfaceGroup

/-- The **relative representation variety** of the surface of genus `g` with `n` punctures for the
traces `t`: the homomorphisms from its group to `SL(2, K)` that send the loop `p j` round the
puncture `j` to a matrix of trace `t j`, for every `j < n`.

Original citation: Goldman, Topological components of spaces of representations.
See more: standard notion (Whang, Nonlinear descent on moduli of local systems, arXiv:1710.01848, Section 1
(Hom_k); Section 2.2 (after Goldman, 1988); Mondello, Topology of representation spaces of surface
groups in PSL_2(R) with assigned boundary monodromy and nonzero Euler number, arXiv:1607.04634)
Convention: only the traces are prescribed, not the conjugacy classes; `K` is any commutative ring. -/
def relativeRepresentations {g n : ℕ} {K : Type*} [CommRing K] (t : Fin n → K) :
    Set (PuncturedSurfaceGroup g n →* SL(2, K)) :=
  {ρ | ∀ j, (ρ (.of (.p j))).1.trace = t j}

end Published2.PuncturedSurfaceGroup
