/-
The ideal of an invariant of labelled planar networks, after V. F. R. Jones, Planar algebras I,
section 1.
-/
import Canon.PlanarAlgebra.Annular
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The ideal of an invariant of labelled planar networks

A labelled planar network is a closed labelled tangle: it has no end points.  An annular tangle
without outer end points closes a tangle up into a network, and it closes up a formal
combination of tangles into a formal combination of networks, by surrounding every tangle of the
combination.  A scalar invariant of networks, extended linearly to the formal combinations of
networks, singles out at each level the combinations of tangles on which it vanishes however
they are closed up.  They form a two-sided ideal of the algebra of combinations of tangles of
that level.  The source divides by these ideals to construct a planar algebra from an invariant
that is multiplicative on connected components and not zero on the closed loops.

## Main definitions

* `PlanarAlgebraB.invariantIdeal`: the ideal of an invariant of networks, level by level.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u} (K : Type w) [CommRing K]

/-- The ideal `J_k` of an invariant `Z` of labelled planar networks, at level `k`: the formal
combinations `x` of labelled `k`-tangles such that `Z`, extended linearly to the formal
combinations of networks, vanishes on `A(x)` for every annular tangle `A` whose hole has the
size `k` of `x` and whose outer boundary has no end point.  An annular tangle acts on a
combination of tangles by surrounding each of its tangles.

See more: jones-planar-algebras-i p.22
See more: jones-planar-algebras-i p.22
Convention: a network is a class of planar isotopy of closed tangles with unshaded outer region, and the invariant is any function on these classes; the source assumes it multiplicative on connected components and not zero on the closed loops, which the definition does not use; the ground ring may be any commutative ring. -/
noncomputable def invariantIdeal (Z : TangleB L false 0 0 → K) (k : ℕ) :
    Submodule K (MonoidAlgebra K (TangleB L false k k)) where
  carrier := {x | ∀ A : AnnularTangle L k 0,
    (MonoidAlgebra.basis (TangleB L false 0 0) K).constr K Z
      (MonoidAlgebra.mapDomain A.act x) = 0}
  add_mem' hx hy A := by rw [MonoidAlgebra.mapDomain_add, map_add, hx A, hy A, add_zero]
  zero_mem' A := by rw [MonoidAlgebra.mapDomain_zero, map_zero]
  smul_mem' c x hx A := by rw [MonoidAlgebra.mapDomain_smul, map_smul, hx A, smul_zero]

end PlanarAlgebraB
