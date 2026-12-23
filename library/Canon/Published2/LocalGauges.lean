/-
Flat structures on trivial principal bundles, given by local gauges.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Path

/-!
# Flat structures given by local gauges

A flat connection is locally of the form `g⁻¹ dg`.  A flat structure on the trivial principal
`G`-bundle over a space `X` can therefore be given by an open cover of `X` with a function to `G`
on each member, a *local gauge*, such that any two of them differ by a locally constant factor.
These factors are the transition functions of a bundle with discrete structure group.

## Main definitions

* `Published2.LocalGauges ι X G`: a flat structure, given by local gauges.
* `Published2.LocalGauges.IsFlatSection`: the flat sections of the bundle over the whole base.
* `Published2.LocalGauges.pullback`: the pullback along a continuous map.
* `Published2.LocalGauges.IsParallel`: the parallel sections along a path.
* `Published2.LocalGauges.mul`, `Published2.LocalGauges.zpow`: products and powers of flat
  structures for a commutative group.
-/

open unitInterval

universe u u' v w w'

namespace Published2

/-- A **flat structure** on the trivial principal `G`-bundle over the space `X`, given by local
gauges: an open cover of `X` and, on each of its members, a function with values in `G`, such
that the quotient `g_i * g_j⁻¹` of any two of these functions is locally constant on the overlap.
The functions are flat local sections, which trivialise the bundle, and the quotients are the
transition functions.  For a flat connection `A` they are the functions with `A = g_i⁻¹ dg_i`.

See more: frenkel-langlands-loop-groups p.29
See more: standard textbooks
Convention: the bundle is the trivial one, and the functions need not be continuous, so that every flat bundle with a point chosen in each fibre is included; the locally constant factors stand on the left. -/
structure LocalGauges (ι : Type w) (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] where
  /-- The members of the cover. -/
  baseSet : ι → Set X
  /-- The members of the cover are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- Every point lies in a member of the cover. -/
  exists_mem_baseSet : ∀ x, ∃ i, x ∈ baseSet i
  /-- The local gauges. -/
  gauge : ∀ i, baseSet i → G
  /-- The transition functions are locally constant. -/
  isLocallyConstant : ∀ i j, IsLocallyConstant fun x : ↥(baseSet i ∩ baseSet j) =>
    gauge i ⟨x, x.2.1⟩ * (gauge j ⟨x, x.2.2⟩)⁻¹

namespace LocalGauges

variable {ι : Type w} {κ : Type w'} {X : Type u} {Y : Type u'} [TopologicalSpace X]
  [TopologicalSpace Y] {G : Type v}

/-- The function `s` from the base to the group is a **flat section**: in every local
trivialisation it is locally constant, that is, it differs from every local gauge by a locally
constant factor on the left.  Such a section is a global gauge of the flat structure.

See more: goldman-invariant-functions p.12
See more: goldman-invariant-functions p.12
Convention: the bundle is a principal one, trivialised by the gauges. -/
def IsFlatSection [Group G] (A : LocalGauges ι X G) (s : X → G) : Prop :=
  ∀ i, IsLocallyConstant fun x : A.baseSet i => s x * (A.gauge i x)⁻¹

/-- The **pullback** of a flat structure along a continuous map: the members of the cover and the
local gauges are composed with the map.

See more: standard notion (induced bundle) -/
def pullback [Group G] (A : LocalGauges ι X G) (f : C(Y, X)) : LocalGauges ι Y G where
  baseSet i := f ⁻¹' A.baseSet i
  isOpen_baseSet i := (A.isOpen_baseSet i).preimage f.continuous
  exists_mem_baseSet y := A.exists_mem_baseSet (f y)
  gauge i y := A.gauge i ⟨f y, y.2⟩
  isLocallyConstant i j := by
    have h := (A.isLocallyConstant i j).comp_continuous
      (f := fun y : ↥(f ⁻¹' A.baseSet i ∩ f ⁻¹' A.baseSet j) => ⟨f y, y.2⟩) (by fun_prop)
    exact h

/-- The function `s` on the unit interval is a **parallel section** along the path `γ`: a flat
section of the pullback of the flat structure along `γ`.

See more: standard textbooks -/
def IsParallel [Group G] (A : LocalGauges ι X G) {x y : X} (γ : Path x y) (s : I → G) : Prop :=
  (A.pullback γ.toContinuousMap).IsFlatSection s

/-- The **product** of two flat structures for a commutative group: on the intersections of the
members of the two covers the gauges are multiplied.  The flat bundle is the contracted product
of the two flat bundles.

See more: standard textbooks -/
def mul [CommGroup G] (A : LocalGauges ι X G) (B : LocalGauges κ X G) :
    LocalGauges (ι × κ) X G where
  baseSet i := A.baseSet i.1 ∩ B.baseSet i.2
  isOpen_baseSet i := (A.isOpen_baseSet i.1).inter (B.isOpen_baseSet i.2)
  exists_mem_baseSet x := by
    obtain ⟨i, hi⟩ := A.exists_mem_baseSet x
    obtain ⟨j, hj⟩ := B.exists_mem_baseSet x
    exact ⟨(i, j), hi, hj⟩
  gauge i x := A.gauge i.1 ⟨x, x.2.1⟩ * B.gauge i.2 ⟨x, x.2.2⟩
  isLocallyConstant i j := by
    have hA := (A.isLocallyConstant i.1 j.1).comp_continuous
      (f := fun x : ↥((A.baseSet i.1 ∩ B.baseSet i.2) ∩ (A.baseSet j.1 ∩ B.baseSet j.2)) =>
        ⟨x, x.2.1.1, x.2.2.1⟩) (by fun_prop)
    have hB := (B.isLocallyConstant i.2 j.2).comp_continuous
      (f := fun x : ↥((A.baseSet i.1 ∩ B.baseSet i.2) ∩ (A.baseSet j.1 ∩ B.baseSet j.2)) =>
        ⟨x, x.2.1.2, x.2.2.2⟩) (by fun_prop)
    refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr (hA.mul hB)
    rw [mul_inv]
    exact mul_mul_mul_comm _ _ _ _

/-- The integral **power** of a flat structure for a commutative group: the gauges are raised to
the power `n`.

See more: standard textbooks -/
def zpow [CommGroup G] (A : LocalGauges ι X G) (n : ℤ) : LocalGauges ι X G where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  exists_mem_baseSet := A.exists_mem_baseSet
  gauge i x := A.gauge i x ^ n
  isLocallyConstant i j := by
    refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr
      ((A.isLocallyConstant i j).comp (· ^ n))
    rw [← inv_zpow, ← mul_zpow]
    rfl

end LocalGauges

end Published2
