import Canon.Lemmas.Published5.CellMatrix
import Canon.Published5.Connection.Basic

/-!
# Operations with connections

## Main definitions

* `Published5.Connection.prod`: the product of two connections.
* `Published5.Connection.contragredient`: the renormalised connection upside down.
* `Published5.Connection.one`: the trivial connection.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Published5.Connection

variable {K L M : PointedGraph}

/-- The product of two connections. Its vertical edges are the pairs of consecutive vertical edges.
The number of a cell is the sum over the edges of the middle graph that cut it into a cell of the
first connection and a cell of the second one.

See more: asaeda-haagerup-exotic-subfactors p.17 -/
def prod (α : Connection K L) (β : Connection L M) : Connection K M where
  Edge x := Prolong (α.Edge x) β.Edge
  odd_of_edge e := (β.odd_of_edge e.2.2).trans (α.odd_of_edge e.2.1)
  val k m m' l := ∑ h, α.val k m.2.1 m'.2.1 h * β.val h m.2.2 m'.2.2 l
  conjTranspose_mul_matrix x u := by
    rw [cellMatrix_prod]
    exact conjTranspose_mul_submatrix
      (conjTranspose_amplify_mul_amplify (α.conjTranspose_mul_matrix x) u)
      (conjTranspose_exchange_mul_exchange β.conjTranspose_mul_matrix u) prolongAssoc.symm
  matrix_mul_conjTranspose x u := by
    rw [cellMatrix_prod]
    exact submatrix_mul_conjTranspose
      (amplify_mul_conjTranspose_amplify (α.matrix_mul_conjTranspose x) u)
      (exchange_mul_conjTranspose_exchange β.matrix_mul_conjTranspose u) prolongAssoc.symm
  val_rev {x y z w} k m m' l := by
    rw [← (PointedGraph.revEquiv m.1 m'.1).sum_comp, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    show α.val (K.rev k) m'.2.1 m.2.1 (L.rev h) * β.val (L.rev h) m'.2.2 m.2.2 (M.rev l) = _
    rw [α.val_rev, β.val_rev, map_mul, sqrt_div_mul_sqrt_div (K.weight_pos x) (K.weight_pos y)
      (M.weight_pos z) (M.weight_pos w) (L.weight_pos m.1) (L.weight_pos m'.1)]
    push_cast
    ring

/-- The contragredient connection: the same vertical edges, read upwards, and the renormalised
numbers. -/
def contragredient (α : Connection K L) : Connection L K where
  Edge z x := α.Edge x z
  odd_of_edge e := (α.odd_of_edge e).symm
  val l m m' k := α.val (K.rev k) m' m (L.rev l)
  conjTranspose_mul_matrix w v := conjTranspose_transpose_submatrix_mul
    (α.matrix_mul_conjTranspose v w) (PointedGraph.turnEquiv α.Edge w v)
      (PointedGraph.turnEquiv' α.Edge w v)
  matrix_mul_conjTranspose w v := transpose_submatrix_mul_conjTranspose
    (α.conjTranspose_mul_matrix v w) (PointedGraph.turnEquiv α.Edge w v)
      (PointedGraph.turnEquiv' α.Edge w v)
  val_rev {z w x y} l m m' k := by
    rw [K.rev_rev, L.rev_rev, α.val_rev k m m' l, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, sqrt_div_mul_sqrt_div_inv (L.weight_pos z) (K.weight_pos y)
        (L.weight_pos w) (K.weight_pos x), Complex.ofReal_one, one_mul]

/-- The trivial connection. One vertical edge joins every vertex with itself, and a cell has the
number `1` if its top and bottom edges are the same, otherwise `0`. -/
def one (K : PointedGraph) : Connection K K where
  Edge x z := PLift (x = z)
  odd_of_edge e := e.down ▸ rfl
  val k m m' l := if m'.down ▸ m.down ▸ k = l then 1 else 0
  conjTranspose_mul_matrix x w := by
    rw [cellMatrix_one]
    exact conjTranspose_one_submatrix_mul (prolongRefl (K.Edge x) w) (reflProlong K.Edge x w)
  matrix_mul_conjTranspose x w := by
    rw [cellMatrix_one]
    exact one_submatrix_mul_conjTranspose (prolongRefl (K.Edge x) w) (reflProlong K.Edge x w)
  val_rev := by
    rintro x y z w k ⟨rfl⟩ ⟨rfl⟩ l
    have h : K.weight x * K.weight y / (K.weight y * K.weight x) = 1 := by
      rw [mul_comm]
      exact div_self (mul_pos (K.weight_pos y) (K.weight_pos x)).ne'
    have h2 : K.rev k = K.rev l ↔ k = l := (PointedGraph.revEquiv x y).injective.eq_iff
    rw [h, Real.sqrt_one, Complex.ofReal_one, one_mul]
    simp only [h2, apply_ite conj, map_one, map_zero]

end Published5.Connection
