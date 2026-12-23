/-
Residually finite rationally solvable groups.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Torsion

/-!
# Residually finite rationally solvable groups

The abelianization `H₁(G; ℤ)` of a group `G`, divided by its torsion subgroup, is the largest
torsion-free abelian quotient of `G`.  A group is *residually finite rationally solvable*, or
RFRS, when it has a filtration by normal subgroups of finite index with trivial intersection
such that every term contains the kernel of the map from the term before it to this quotient.

## Main definitions

* `Published2.RFRS.rationalKernel G`: the kernel of `G → H₁(G; ℤ) / torsion`.
* `Published2.RFRS.IsFiltration F`: the subgroups `F 0 ⊇ F 1 ⊇ ⋯` form such a filtration.
* `Published2.RFRS.IsRFRS G`: the group `G` is residually finite rationally solvable.
-/

namespace Published2.RFRS

/-- The kernel of the map `G → H₁(G; ℤ) / torsion` from a group to its abelianization modulo
torsion.

See more: friedl-vidussi-twisted-alexander-fibered p.24
See more: afw-3-manifold-groups p.66 -/
def rationalKernel (G : Type*) [Group G] : Subgroup G :=
  ((QuotientGroup.mk' (CommGroup.torsion (Abelianization G))).comp Abelianization.of).ker

/-- The subgroups `F 0 ⊇ F 1 ⊇ F 2 ⊇ ⋯` of a group `G` form a filtration as in the definition of
RFRS groups: `F 0` is `G`, the intersection of the `F i` is trivial, every `F i` is a normal
subgroup of finite index of `G`, and the map `F i → F i / F (i + 1)` factors through
`F i → H₁(F i; ℤ) / torsion`, that is, `F (i + 1)` contains the kernel of the latter map.

See more: friedl-vidussi-twisted-alexander-fibered p.24
See more: afw-3-manifold-groups p.66 -/
structure IsFiltration {G : Type*} [Group G] (F : ℕ → Subgroup G) : Prop where
  /-- The filtration begins with the whole group. -/
  zero : F 0 = ⊤
  /-- The subgroups are nested. -/
  succ_le : ∀ i, F (i + 1) ≤ F i
  /-- The intersection of the subgroups is trivial. -/
  iInf_eq_bot : ⨅ i, F i = ⊥
  /-- The subgroups are normal in the whole group. -/
  normal : ∀ i, (F i).Normal
  /-- The subgroups have finite index in the whole group. -/
  finiteIndex : ∀ i, (F i).FiniteIndex
  /-- The quotient map `F i → F i / F (i + 1)` factors through `F i → H₁(F i; ℤ) / torsion`. -/
  rationalKernel_le : ∀ i, rationalKernel (F i) ≤ (F (i + 1)).subgroupOf (F i)

/-- The group `G` is **residually finite rationally solvable** (RFRS): it has a filtration
`G = F 0 ⊇ F 1 ⊇ F 2 ⊇ ⋯` by normal subgroups of finite index with trivial intersection, such
that every map `F i → F i / F (i + 1)` factors through `F i → H₁(F i; ℤ) / torsion`.

See more: friedl-vidussi-twisted-alexander-fibered p.24
See more: afw-3-manifold-groups p.66 -/
def IsRFRS (G : Type*) [Group G] : Prop :=
  ∃ F : ℕ → Subgroup G, IsFiltration F

end Published2.RFRS
