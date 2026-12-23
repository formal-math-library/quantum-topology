import Canon.Published3.Surface.FlagSurface

/-!
# The diamond condition for surfaces given by flags

A surface that is glued from polygons may have a polygon with several corners at one vertex, an edge
with both ends at one vertex, or an edge with one face on both sides.  The diamond condition
excludes these.

## Main definitions

* `Published3.FlagSurface.HasDiamonds`: the diamond condition for the cells of one dimension.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- The **diamond condition** for the cells of dimension `k` of a surface given by flags: a flag `x`
shares its two other cells with no flag but `switch k x`.  So for `k = 1` a face has one corner
alone at each of its vertices, with one edge on either side.

Original citation: McMullen, Schulte, Abstract Regular Polytopes.
See more: standard notion (Garza-Vargas, Hubard, Polytopality of Maniplexes, arXiv:1604.01164, §2.1: the
diamond condition)
Convention: it is stated for flags, one `k` at a time, so `x` and `switch k x` may have the same cell of dimension `k`; if it holds for all three `k` then there are exactly two cells between, but one on the boundary, where `switch 2 x = x`. -/
def HasDiamonds (S : FlagSurface Φ) (k : Fin 3) : Prop :=
  ∀ x y, (∀ j ≠ k, S.cellOf j x = S.cellOf j y) → y = x ∨ y = S.switch k x

end Published3.FlagSurface
