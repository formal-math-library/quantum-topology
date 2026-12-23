/-
Geometric intersection number of curves on a surface.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Card
import Mathlib.Data.ENat.Lattice

/-!
# Geometric intersection number

The geometric intersection number of two curves on a surface is the least number of points in
which they can be made to meet by moving each of them by an isotopy of the surface with compact
support.  It is defined here for two subsets of any topological space; the intended subsets are
simple closed curves, systems of disjoint curves, and arcs.

## Main definitions

* `Surface.IsotopicWithCompactSupport K K'`: an isotopy of the space with compact support
  carries the subset `K` onto the subset `K'`.
* `Surface.geometricIntersection α β`: the geometric intersection number `i(α, β)`, with values
  in `ℕ∞`.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets `K`, `K'` of a space `X` are *isotopic with compact support* if there are
homeomorphisms `h t` of `X` onto itself, `0 ≤ t ≤ 1`, continuous in `(t, x)` and all equal to
the identity outside one compact subset of `X`, such that `h 0` is the identity and `h 1` maps
`K` onto `K'`. -/
def IsotopicWithCompactSupport (K K' : Set X) : Prop :=
  ∃ h : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => h p.1 p.2) ∧
    h 0 = Homeomorph.refl X ∧ (∃ S : Set X, IsCompact S ∧ ∀ t, ∀ x ∉ S, h t x = x) ∧
    h 1 '' K = K'

/-- The *geometric intersection number* `i(α, β)` of two subsets `α`, `β` of a topological
space `X`: the infimum, over all subsets `α'` isotopic to `α` and `β'` isotopic to `β` by
isotopies of `X` with compact support, of the number of points of `α' ∩ β'`.  The value lies in
`ℕ∞`; it is `⊤` exactly when every such pair meets in infinitely many points.

See more: frohman-kb-structure p.5
Convention: `α` and `β` may be any subsets of any space and are moved independently; the value is taken in `ℕ∞`, so it is `⊤` when no two representatives meet in a finite set. -/
noncomputable def geometricIntersection (α β : Set X) : ℕ∞ :=
  ⨅ (α' : Set X) (β' : Set X) (_ : IsotopicWithCompactSupport α α')
    (_ : IsotopicWithCompactSupport β β'), (α' ∩ β').encard

end Surface
