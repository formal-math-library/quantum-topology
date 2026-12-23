import Canon.Published3.Surface.FlagSurface

/-!
# Components of surfaces given by flags

A surface given by flags is the disjoint union of its connected components.  This file gives the
flags of a component, and the surface made of some of the components.

## Main definitions

* `Published3.FlagSurface.component`: the connected component of a flag.
* `Published3.FlagSurface.IsConnected`: the connected surfaces.
* `Published3.FlagSurface.restrict`: the surface made of some of the components.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- The **connected component** of the flag `x`: the set of all flags to which the switches lead
from `x`.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (The CGAL Project, CGAL User Manual: Generalized Maps, section 'Cells as Sets of
Darts' (after Lienhardt, 1994); Garza-Vargas, Hubard, Polytopality of Maniplexes,
arXiv:1604.01164) -/
def component (S : FlagSurface Φ) (x : Φ) : Set Φ :=
  MulAction.orbit (Subgroup.closure (Set.range S.switch)) x

/-- A surface given by flags is **connected** if it has a flag from which the switches lead to all
the others.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (The CGAL Project, CGAL User Manual: Generalized Maps, section 'Cells as Sets of
Darts' (after Lienhardt, 1994); Garza-Vargas, Hubard, Polytopality of Maniplexes, arXiv:1604.01164)
Convention: the empty surface, which has no flags, is not connected. -/
def IsConnected (S : FlagSurface Φ) : Prop :=
  ∃ x, S.component x = Set.univ

/-- The **part of a surface** that has the flags in `A`.  The switches have to preserve the set `A`,
which makes it a union of connected components.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Jones, Conjugacy classes of reflections of maps, arXiv:1412.1304, §3 (after
Lienhardt, 1994)) -/
def restrict (S : FlagSurface Φ) (A : Set Φ) (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) :
    FlagSurface A where
  switch k := (S.switch k).subtypePerm (hA k)
  switch_switch k x := Subtype.ext (S.switch_switch k x)
  switch_comm x := Subtype.ext (S.switch_comm x)
  switch_zero_ne x h := S.switch_zero_ne x (congrArg Subtype.val h)
  switch_one_ne x h := S.switch_one_ne x (congrArg Subtype.val h)
  switch_two_ne x h := S.switch_two_ne x (congrArg Subtype.val h)

end Published3.FlagSurface
