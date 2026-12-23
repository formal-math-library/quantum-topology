/-
Voltage assignments on surfaces given by flags and the coverings that they determine.
-/
import Canon.Published3.Surface.FlagSurface
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Voltages on surfaces given by flags

A voltage assignment labels the directed edges of a map on a surface by elements of a group `G`.
It determines a second map, whose flags are the pairs of a flag and an element of `G`, the sheet:
running along an edge changes the sheet by the voltage.  The surface of this derived map covers the
first surface, with branch points in those faces around which the product of the voltages is not
the unit.

## Main definitions

* `Published3.FlagSurface.Voltage S G`: the voltage assignments on `S` with values in `G`.
* `Published3.FlagSurface.Voltage.derivedMap`: the derived map.
* `Published3.FlagSurface.Voltage.IsCocycle`, `Published3.FlagSurface.Voltage.IsCoboundary`:
  voltages with trivial product around every face, and differences of a function on the vertices.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} (S : FlagSurface Φ)

/-- A **voltage assignment** on a surface given by flags with values in a group `G`: an element of
`G` for every directed edge, such that the two directions of an edge have inverse elements.  It is
written as a function of flags.  A flag stands for its edge, directed away from the vertex of the
flag, so that the two flags on the two sides of the edge at this vertex have the same voltage.

See more: standard textbooks
Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, §2.2
Convention: the surface may have a boundary. -/
structure Voltage (G : Type*) [Group G] where
  /-- The voltage of the edge of a flag, directed away from the vertex of the flag. -/
  toFun : Φ → G
  map_switch_zero : ∀ x, toFun (S.switch 0 x) = (toFun x)⁻¹
  map_switch_two : ∀ x, toFun (S.switch 2 x) = toFun x

namespace Voltage

variable {S} {G : Type*} [Group G] (v : S.Voltage G)

/-- The **derived map** of a voltage assignment.  Its flags are the pairs `(x, g)` of a flag and a
sheet `g` in `G`.  The neighbour of `(x, g)` at the other end of its edge is the pair of the
neighbour of `x` there and the sheet `g * v x`; its other two neighbours lie in the sheet `g`.

See more: standard textbooks
Original citation: Gross, Tucker, Topological Graph Theory.
See more: Hubard and Mochán, All polytopes are coset geometries, arXiv:2208.00547, §3; Schluchter,
Cosets, voltages, and derived embeddings, arXiv:1411.4358, §§1-2
Convention: the voltage multiplies the sheet on the right, so that `G` acts on the derived map by multiplication from the left. -/
def derivedMap : FlagSurface (Φ × G) where
  switch k := (S.switch k).prodShear fun x =>
    if k = 0 then Equiv.mulRight (v.toFun x) else Equiv.refl G
  switch_switch k x := by
    refine Prod.ext (S.switch_switch k x.1) ?_
    by_cases h : k = 0
    · subst h
      simp [v.map_switch_zero]
    · simp [h]
  switch_comm x := Prod.ext (S.switch_comm x.1) (by simp [v.map_switch_two])
  switch_zero_ne x h := S.switch_zero_ne x.1 (congrArg Prod.fst h)
  switch_one_ne x h := S.switch_one_ne x.1 (congrArg Prod.fst h)
  switch_two_ne x h := S.switch_two_ne x.1 (congrArg Prod.fst h)

/-- A voltage assignment is a **cocycle**, or satisfies Kirchhoff's voltage law, when the product of
the voltages around every face is the unit.  The boundary of the face of a flag `x` runs along the
edges of the flags `x`, `(switch 1 * switch 0) x`, `(switch 1 * switch 0)² x`, and so on, until it
returns to `x`.

See more: standard textbooks
Original citation: Gross, Tucker, Topological Graph Theory.
See more: Hubard and Mochán, All polytopes are coset geometries, arXiv:2208.00547, §3; Schluchter,
Cosets, voltages, and derived embeddings, arXiv:1411.4358, §§1-2
Convention: there is no condition on a face with infinitely many sides. -/
def IsCocycle : Prop :=
  ∀ x n, ((S.switch 1 * S.switch 0) ^ n) x = x →
    ((List.range n).map fun k => v.toFun (((S.switch 1 * S.switch 0) ^ k) x)).prod = 1

/-- A voltage assignment is a **coboundary** when there is a function `f` on the vertices of the map
such that an edge directed from `x` to `y` has the voltage `(f x)⁻¹ * f y`.

See more: standard textbooks -/
def IsCoboundary : Prop :=
  ∃ f : S.Cell 0 → G, ∀ x, v.toFun x = (f (S.cellOf 0 x))⁻¹ * f (S.cellOf 0 (S.switch 0 x))

end Voltage

end Published3.FlagSurface
