import Canon.Published3.Surface.FlagSurface
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Cochains modulo 2 of a surface given by flags

A surface given by flags is a cell complex of dimension two: its faces are glued to its edges and
its edges to its vertices.  A cochain modulo 2 is a function on the cells of one dimension.

## Main definitions

* `Published3.FlagSurface.incidence`: how often a cell occurs on the boundary of another one.
* `Published3.FlagSurface.coboundary`: the coboundary maps, from the functions on the vertices to
  those on the edges and from these to the functions on the faces.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} [Finite Φ]

/-- The **incidence number** of a cell `b` of dimension `k` and a cell `c` of dimension `k + 1`: the
number of times that `b` occurs on the boundary of `c`.  For `k = 0` it is the number of ends of the
edge `c` at the vertex `b`, so it is `2` for a loop; for `k = 1` it is the number of sides of the
polygon `c` on the edge `b`.

An end of an edge consists of the flags that `switch 2` exchanges, two flags or a single one on the
boundary of the surface.  A side of a polygon consists of the two flags that `switch 0` exchanges.

See more: standard notion (Friedl, Algebraic Topology I–VI, §48.3, Proposition 48.7: the cellular boundary
formula; Sossinsky, Topology-2) -/
noncomputable def incidence (S : FlagSurface Φ) (k : Fin 2) (b : S.Cell k.castSucc)
    (c : S.Cell k.succ) : ℕ :=
  ((fun x => ({x, S.switch (![2, 0] k) x} : Set Φ)) ''
    {x | S.cellOf k.castSucc x = b ∧ S.cellOf k.succ x = c}).ncard

/-- The **coboundary** modulo 2 of a surface given by flags, from the cochains of dimension `k` to
those of dimension `k + 1`.  The value of the coboundary of `f` at a cell `c` is the sum of the
values of `f` at the cells on the boundary of `c`, each taken as often as it occurs there.  So its
value at an edge is the sum of the values of `f` at the two ends, and its value at a face the sum of
the values of `f` at the sides.

See more: standard notion (Friedl, Algebraic Topology I–VI, §74.2, Definition: the cellular cochain complex;
Møller, From singular chains to Alexander Duality) -/
noncomputable def coboundary (S : FlagSurface Φ) (k : Fin 2) :
    (S.Cell k.castSucc → ZMod 2) →ₗ[ZMod 2] S.Cell k.succ → ZMod 2 :=
  LinearMap.pi fun c => ∑ᶠ b, (S.incidence k b c : ZMod 2) • LinearMap.proj b

end Published3.FlagSurface
