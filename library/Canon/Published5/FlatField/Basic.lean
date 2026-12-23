import Canon.Published5.Connection.Basic

/-!
# Flat fields between connections

## Main definitions

* `Published5.FlatField`: flat fields between two connections.
-/

namespace Published5

variable {K L : PointedGraph}

/-- A flat field between two connections with the same upper and the same lower graph: a matrix
between the vertical edges of the first and those of the second, for any two vertices that they
join, such that changing the left edge of a cell has the same effect as changing the right one.

See more: asaeda-haagerup-exotic-subfactors p.23
Convention: a flat field of the source belongs to one connection, here the case of equal connections; a field between two connections is the part of a flat field of their sum that leads from the first summand to the second. -/
structure FlatField (α β : Connection K L) where
  /-- The matrix between the vertical edges from `x` to `z`. -/
  val : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ
  flat : ∀ {x y : K.Vertex} {z w : L.Vertex} (k : K.Edge x y) (m : α.Edge x z) (m' : β.Edge y w)
    (l : L.Edge z w), ∑ n, β.val k n m' l * val x z n m = ∑ n, val y w m' n * α.val k m n l

end Published5
