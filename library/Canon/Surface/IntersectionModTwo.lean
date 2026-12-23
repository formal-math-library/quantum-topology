/-
The geometric intersection number of curves on a surface, modulo two.
-/
import Canon.Surface.Intersection
import Mathlib.Data.ZMod.Defs

/-!
# The mod-2 geometric intersection number

The geometric intersection number `i(α, β)` of two curves on a surface is the least number of
points in which they can be made to meet by isotopies with compact support.  Its class modulo
two is the mod-2 geometric intersection number `i₂(α, β)` (Frohman, Kania-Bartoszynska and Lê).
A simple diagram is even when `i₂` of it and every simple loop vanishes.

## Main definitions

* `Surface.geometricIntersectionModTwo α β`: the number `i₂(α, β)`, an integer modulo two.
-/

namespace Surface

/-- The *mod-2 geometric intersection number* `i₂(α, β)` of two subsets `α`, `β` of a
topological space `X`: the class modulo two of their geometric intersection number `i(α, β)`
(`Surface.geometricIntersection`), the least number of common points of a set isotopic to `α`
and a set isotopic to `β` by isotopies of `X` with compact support.  When every such pair of sets
has infinitely many common points, the value is `0`.

See more: fkl-unicity p.12
See more: fkl-unicity p.12
Convention: as for `Surface.geometricIntersection`, `α` and `β` may be any subsets of any space and the minimum is over all sets isotopic to them; the value is 0 when that minimum is infinite, a case which the source's transverse 1-manifolds, one of them compact, do not present. -/
noncomputable def geometricIntersectionModTwo {X : Type*} [TopologicalSpace X] (α β : Set X) :
    ZMod 2 :=
  ((geometricIntersection α β).toNat : ZMod 2)

end Surface
