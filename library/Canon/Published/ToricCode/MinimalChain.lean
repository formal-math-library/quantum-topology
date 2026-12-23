import Canon.Combinatorics.SourceTargetQuiver
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Chains of minimal weight with a given boundary

The syndrome of a surface code shows the boundary of the chain of links on which errors have
occurred. To recover from the errors one looks for the most probable chain with that boundary. When
the links suffer errors independently of each other, it is the chain of least weight, for suitable
weights of the links.

The lattice is given as a quiver; the directions of its links play no role.

## Main definitions

* `Published.ToricCode.linkBoundary`: the boundary modulo 2 of a chain of links.
* `Published.ToricCode.IsMinimalChain`: the chains of minimal weight with a given boundary.
-/

namespace Published.ToricCode

variable (Q : SourceTargetQuiver) [Fintype Q.I₁] [DecidableEq Q.I₀]

/-- The **boundary map** modulo 2 of a lattice `Q` with finitely many links: a link has its two ends
as boundary, and a chain, that is a set of links, has as boundary the set of the sites at which an
odd number of ends of its links lie. A link with equal ends has no boundary.

See more: dklp-topological-quantum-memory p.7 -/
def linkBoundary : (Q.I₁ → ZMod 2) →ₗ[ZMod 2] Q.I₀ → ZMod 2 :=
  Fintype.linearCombination (ZMod 2) fun e => Pi.single (Q.s e) 1 + Pi.single (Q.t e) 1

/-- The chain `c` of links of `Q` is a **chain of minimal weight** with the boundary `b`, for the
weights `w` of the links: its boundary is `b`, and no chain with the boundary `b` has a smaller
weight, the weight of a chain being the sum of the weights of its links. For `w = 1` it is a chain
with the least number of links. There may be several such chains, and there is none if `b` is not a
boundary.

See more: dklp-topological-quantum-memory p.28
Convention: the weights are arbitrary real numbers; the source gives the weight `log ((1 - p) / p)` to a link that suffers an error with probability `p`, so that the chains of minimal weight are the most probable ones. -/
structure IsMinimalChain (w : Q.I₁ → ℝ) (b : Q.I₀ → ZMod 2) (c : Q.I₁ → ZMod 2) : Prop where
  /-- The boundary of `c` is `b`. -/
  boundary_eq : linkBoundary Q c = b
  /-- No chain with the same boundary has a smaller weight. -/
  weight_le : ∀ c', linkBoundary Q c' = b →
    ∑ e with c e = 1, w e ≤ ∑ e with c' e = 1, w e

end Published.ToricCode
