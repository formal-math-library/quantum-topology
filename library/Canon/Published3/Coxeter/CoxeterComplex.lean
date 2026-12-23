/-
The Coxeter complex of a Coxeter system.
-/
import Canon.GroupTheory.Coxeter.Parabolic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.Category.PartOrd

/-!
# The Coxeter complex

The cosets `w W_T` of the standard parabolic subgroups of a Coxeter group `W` are the simplices of a
complex, the smaller cosets being the larger simplices.  The elements of `W` are the chambers and
`W` itself is the empty simplex.  The vertices are the cosets of the maximal proper standard
parabolic subgroups.

## Main definitions

* `Published3.CoxeterComplex cs`: the Coxeter complex, as an ordered set.
* `Published3.coxeterComplexGraph cs`: its graph.
-/

open scoped Pointwise

namespace Published3

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **Coxeter complex** of a Coxeter system: the set of the cosets `w W_T` of the standard
parabolic subgroups, for all sets `T` of simple reflections, ordered by reverse inclusion.

See more: paris-braid-groups-artin p.34
Convention: for every Coxeter system; the source has those of spherical type. -/
def CoxeterComplex : PartOrd :=
  .of {C : Set W // ∃ (w : W) (T : Set B), C = w • (cs.parabolicSubgroup T : Set W)}ᵒᵈ

variable {cs} in
/-- The elements of a simplex of the Coxeter complex, which is a coset. -/
def CoxeterComplex.elements (C : CoxeterComplex cs) : Set W := (OrderDual.ofDual C).1

/-- The smallest element is the whole group, the empty simplex. -/
instance : OrderBot (CoxeterComplex cs) where
  bot := .toDual ⟨Set.univ, 1, Set.univ, by
    rw [one_smul, CoxeterSystem.parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple,
      Subgroup.coe_top]⟩
  bot_le C := Set.subset_univ (CoxeterComplex.elements C)

/-- The graph of the **Coxeter complex** of a Coxeter system: the vertices are the cosets of the
maximal standard parabolic subgroups, the smallest simplices that are not empty, and two of them are
adjacent when they lie in a common simplex.

See more: paris-braid-groups-artin p.34
Convention: the source gives the complex as the ordered set of all cosets of standard parabolic subgroups; its vertices are the cosets of the maximal proper ones. -/
def coxeterComplexGraph : SimpleGraph {v : CoxeterComplex cs // IsAtom v} where
  Adj v w := v ≠ w ∧ ∃ σ, v.1 ≤ σ ∧ w.1 ≤ σ
  symm := ⟨fun _ _ ⟨h, σ, hv, hw⟩ => ⟨h.symm, σ, hw, hv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Published3
