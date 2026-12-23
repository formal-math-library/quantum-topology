/-
Local systems for a group on a topological space.
-/
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Opposite

/-!
# Local systems

For a group `H`, regarded as a discrete topological group, an `H`-local system on a space `X` is
a principal `H`-bundle over `X` with this discrete structure group: a space over `X` with a
right action of `H` which is, locally over `X`, the product of the base with `H`, the group
acting by right multiplication on the second factor.  The changes of local trivialisation are
then locally constant, which is the topological form of a flat connection.

## Main definitions

* `Topology.LocalSystem H X`: the `H`-local systems on the space `X`.
-/

universe u v

namespace Topology

open MulOpposite

/-- An **`H`-local system** on the space `X`, for a group `H` regarded as a discrete topological
group: a principal `H`-bundle over `X` with this discrete structure group.  It is a space
`TotalSpace` with a right action of `H`, written as an action of the opposite group `Hᵐᵒᵖ`,
and a map `proj` to `X` such that every point of `X` lies in an open set `U` of `X` over which
`proj` is trivial: there is a homeomorphism `e` from `proj ⁻¹' U` onto `U × H` over `U`, a local
trivialisation with fibre `H` in the discrete topology `⊥`, which carries the action of `h` to
the right multiplication by `h` on the second factor, `e (p · h) = ((e p).1, (e p).2 * h)`.

See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.7
Convention: the right action of `h` is the action of `op h`; in the trivialisations `H` has the discrete topology, whatever other topology it may carry; continuity of `proj` is no field, it follows from the trivialisations; the total space lies in the universe of `X × H`. -/
structure LocalSystem (H : Type v) [Group H] (X : Type u) [TopologicalSpace X] where
  /-- The total space of the local system. -/
  TotalSpace : Type (max u v)
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the group on the total space. -/
  [mulAction : MulAction Hᵐᵒᵖ TotalSpace]
  /-- The projection to the base. -/
  proj : TotalSpace → X
  /-- Every point of the base lies in an open set over which the projection is trivial,
  compatibly with the actions of the group. -/
  exists_trivialization :
    letI : TopologicalSpace H := ⊥
    ∀ x : X, ∃ e : Bundle.Trivialization H proj, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ h : H, op h • p ∈ e.source ∧ e (op h • p) = ((e p).1, (e p).2 * h)

namespace LocalSystem

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

instance instTopologicalSpaceTotalSpace (L : LocalSystem H X) : TopologicalSpace L.TotalSpace :=
  L.topologicalSpace

instance instMulActionTotalSpace (L : LocalSystem H X) : MulAction Hᵐᵒᵖ L.TotalSpace :=
  L.mulAction

end LocalSystem

end Topology
