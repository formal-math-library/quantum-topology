import Canon.Published2.RFRS
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rich sets of characters

The real characters of a group `H` form the vector space `H¹(H; ℝ)`, and restriction embeds it in
`H¹(H'; ℝ)` when `H'` is a subgroup of finite index.  Let `F 0 ⊇ F 1 ⊇ ⋯` be a descending chain of
subgroups, such as the filtration of an RFRS group `F 0`.  An open set of characters of `F 0` is
rich when it contains all irrational characters.  An open set of characters of a later term of the
chain is rich when its closure is a neighbourhood of enough restricted characters.

## Main definitions

* `Published2.RFRS.IsIrrational φ`: the real character `φ` is irrational.
* `Published2.RFRS.IsRich hF n U`: the open set `U` of characters of `F n` is rich.

## See more

* D. Kielak, *Residually finite rationally solvable groups and virtual fibring*, J. Amer. Math. Soc.
  33 (2020).
-/

namespace Published2.RFRS

/-- The topology of pointwise convergence on the real characters of a group. -/
abbrev characterTopology (H : Type*) [Group H] : TopologicalSpace (H →* Multiplicative ℝ) :=
  .induced (fun φ => ⇑φ) inferInstance

attribute [local instance] characterTopology

/-- A real character `φ` of a group `H` is **irrational** if it induces an injective map on
`H₁(H; ℤ) / torsion`, so that only those elements lie in its kernel which lie in the kernels of all
real characters.

See more: D. Kielak, Residually finite rationally solvable groups and virtual fibring (2020) -/
def IsIrrational {H : Type*} [Group H] (φ : H →* Multiplicative ℝ) : Prop :=
  φ.ker ≤ rationalKernel H

/-- **Rich** sets of real characters along a descending chain of subgroups `F 0 ⊇ F 1 ⊇ ⋯`. All
rich sets are open. An open set of characters of `F 0` is rich when it contains all irrational
characters. An open set `U` of characters of `F (n + 1)` is rich when those characters of `F n`
whose restrictions to `F (n + 1)` are interior points of the closure of `U` form a rich set.

See more: D. Kielak, Residually finite rationally solvable groups and virtual fibring (2020) -/
def IsRich {G : Type*} [Group G] {F : ℕ → Subgroup G} (hF : ∀ i, F (i + 1) ≤ F i) :
    ∀ n, Set (F n →* Multiplicative ℝ) → Prop
  | 0, U => IsOpen U ∧ ∀ φ, IsIrrational φ → φ ∈ U
  | n + 1, U => IsOpen U ∧
      IsRich hF n {φ | φ.comp (Subgroup.inclusion (hF n)) ∈ interior (closure U)}

end Published2.RFRS
