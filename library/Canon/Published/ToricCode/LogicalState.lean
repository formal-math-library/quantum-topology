import Canon.CombinatorialMap.SquareTorus
import Canon.Published.ToricCode.Chain
import Canon.Published.ToricCode.SquareLattice
import Canon.Quantum.QubitSpace
import Mathlib.Analysis.Real.Sqrt

/-!
# The basis states of the code space of the toric code

The basis vectors of the Hilbert space of the toric code are the labellings of the edges of the
square lattice on the torus by `0` and `1`. The face operators fix the labellings that are
cocycles, and the vertex operators change a labelling by the coboundary of a vertex. So the sum of
all cocycles with given sums along a horizontal and a vertical loop lies in the code space.

## Main definitions

* `Published.ToricCode.logicalState`: the four unit vectors that are proportional to these sums.
-/

namespace Published.ToricCode

open CombinatorialMapB Quantum

open scoped Classical in
/-- The *basis state* `|ξ_{v₁,v₂}⟩` of the code space of the toric code on the `L × L` square lattice
on the torus: `2 ^ (-(L² - 1) / 2)` times the sum of the basis vectors `|z⟩` over the labellings `z`
of the edges by `0` and `1` whose sum around every face vanishes and whose sums along the horizontal
loop `y = 0` and along the vertical loop `x = 0` are the topological numbers `v₁` and `v₂`.

See more: kitaev-fault-tolerant-quantum p.4
Convention: the two loops are straight and run through the vertex (0, 0), the horizontal one first. -/
noncomputable def logicalState (L : ℕ) [NeZero L] (v₁ v₂ : ZMod 2) :
    QubitSpace (ZMod L × ZMod L × Fin 2) :=
  ((√2 ^ (L ^ 2 - 1))⁻¹ : ℝ) •
    ∑ z : ZMod L × ZMod L × Fin 2 → ZMod 2 with
      z ∈ cocycles (squareTorus L) ∧ straightLoop 0 0 ⬝ᵥ z = v₁ ∧ straightLoop 1 0 ⬝ᵥ z = v₂,
      EuclideanSpace.single z 1

end Published.ToricCode
