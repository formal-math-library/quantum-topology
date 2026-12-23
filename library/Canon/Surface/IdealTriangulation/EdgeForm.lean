/-
The antisymmetric integer form on edge weights attached to a labelling of the sides of triangles.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# The edge form of a side labelling

Let finitely many triangles, indexed by `F`, have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, the sides `0, 1, 2` of each triangle being read counterclockwise (the
convention of `Surface.IdealTriangulation`).  Each triangle has three corners: the corner at the
vertex `k + 1` lies between the sides `k` and `k + 1`, and going counterclockwise around that
vertex one meets the side `k + 1` first and the side `k` second.

For two edges `i`, `j` let `a i j` be the number of corners in which `i` comes first and `j`
second, and `σ i j = a i j - a j i`.  The edge form is the biadditive extension of `σ` to integer
weights on the edges.  It is the exponent form of the Chekhov–Fock algebra: the generators
attached to the edges satisfy `X i * X j = q ^ (2 * σ i j) • (X j * X i)`.

## Main definitions

* `Surface.edgeForm side`: the form, as a biadditive map on `E → ℤ`.
-/

namespace Surface

variable {F E : Type*} [Fintype F]

/-- The *edge form* of a labelling `side : F → Fin 3 → E` of the sides of finitely many
triangles: the biadditive integer form on weights `a b : E → ℤ` given by the sum, over the three
corners of every triangle, of `a i * b j - a j * b i`, where `i = side f (k + 1)` is the side of
the corner that comes first counterclockwise around its vertex and `j = side f k` the side that
comes second.

On the basis weights of two edges `i` and `j` its value is `σ i j = a i j - a j i`, with `a i j`
the number of corners in which `i` comes first counterclockwise and `j` second.

Convention: the sides `0, 1, 2` of a triangle are listed counterclockwise, as in `Surface.IdealTriangulation`; a source listing them clockwise as `1, 2, 3` has `σ 1 2 = 1`.

See more: bonahon-wong-quantum-traces p.7 ; bonahon-wong-representations-II p.4 -/
def edgeForm (side : F → Fin 3 → E) : (E → ℤ) →+ (E → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ f, ∑ k : Fin 3,
        (a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1))))
      (fun b c => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
        ring))
    (fun a b => by
      ext c
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
      ring)

end Surface
