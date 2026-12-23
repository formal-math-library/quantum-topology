/-
Elementary homotopies of edge paths in a two-dimensional complex.
-/
import Canon.Surface.CutSystem.TwoComplex
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Elementary homotopies of edge paths

A homotopy of edge paths in a two-dimensional complex is made of elementary steps, each of which
takes place in one cell: either an edge that is run there and back is left out or put in, or a part
of the path that runs along the boundary of a two-cell is replaced by the rest of this boundary.
The complex of cut systems of a surface, with the simple moves as edges, is a case.

## Main definition

* `Published2.IsElementaryHomotopy K p q`: one elementary step leads from `p` to `q`.
-/

namespace Published2

variable {V : Type*} (K : Surface.TwoComplex V) {u v : V}

/-- The edge paths `p` and `q` from `u` to `v` in the two-dimensional complex `K` differ by an
*elementary homotopy*.  This means one of the following.

* One of the two paths arises from the other by leaving out an edge that is run from `a` to `b` and
  immediately back.
* A part `x` of `p` is replaced by a part `y` of `q` across a single two-cell: `x` followed by the
  reverse of `y` runs once round the boundary of the two-cell, from some vertex of the boundary and
  in one of the two senses.

See more: standard textbooks
See more: Lackenby, Topology and Groups; Everitt, Galois theory, graphs and free groups,
arXiv:math/0606326
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237
Convention: the two-cells are polygons, and one of `x` and `y` may be the path without edges, so that a whole boundary is put in or left out. -/
def IsElementaryHomotopy (p q : K.Walk u v) : Prop :=
  (∃ (a b : V) (r : K.Walk u a) (h : K.Adj a b) (s : K.Walk a v),
    s(p, q) = s(r.append (.cons h (.cons h.symm s)), r.append s)) ∨
  ∃ (a b c : V) (r : K.Walk u a) (x y : K.Walk a b) (s : K.Walk b v) (d : K.Walk a c)
    (e : K.Walk c a), p = r.append (x.append s) ∧ q = r.append (y.append s) ∧
    x.append y.reverse = d.append e ∧ (e.append d ∈ K.cells c ∨ (e.append d).reverse ∈ K.cells c)

end Published2
