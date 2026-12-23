/-
Edge paths in the square lattice on a punctured torus and their elementary homotopies.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs

/-!
# Elementary homotopies of edge paths on a punctured torus

The square lattice on the torus with `m` columns and `n` rows has the vertices `ZMod m × ZMod n`.
An edge path is given by its first vertex and the list of its steps, which are numbered by quarter
turns: `0` is a step to the right, `1` up, `2` to the left and `3` down.

## Main definitions

* `Published2.TorusLattice.step`: the four unit steps.
* `Published2.TorusLattice.ElementaryHomotopy`: the elementary homotopies of edge paths.
-/

namespace Published2.TorusLattice

variable {m n : ℕ}

/-- The unit steps of the square lattice on the torus: `(1, 0)`, `(0, 1)`, `(-1, 0)` and `(0, -1)`
for `0`, `1`, `2` and `3`.

See more: standard textbooks -/
def step : Fin 4 → ZMod m × ZMod n :=
  ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- An elementary homotopy between two edge paths that start at the vertex `v`, in the square
lattice on the torus without the squares in `P`. Somewhere along the path either a step followed by
the reverse step is removed or inserted, or two steps around a corner of a square that is not in `P`
are replaced by the two steps around the opposite corner. Squares are named by their lower left
vertex. The two paths have the same end, so that one is closed if the other is.

See more: E. H. Spanier, Algebraic Topology, Chapter 3, Section 6
Convention: the cells are squares, not triangles, so a path is moved across a cell from two of its sides to the other two; `m = 0` or `n = 0` gives the lattice on a cylinder or in the plane. -/
inductive ElementaryHomotopy (P : Set (ZMod m × ZMod n)) :
    ZMod m × ZMod n → List (Fin 4) → List (Fin 4) → Prop
  /-- A step and its reverse are removed at the start of the path. -/
  | backtrack (v k w) : ElementaryHomotopy P v (k :: (k + 2) :: w) w
  /-- The path starts with a left turn around a square, and passes it on the other side instead. -/
  | corner (v k w) (h : v + ![0, (-1, 0), (-1, -1), (0, -1)] k ∉ P) :
      ElementaryHomotopy P v (k :: (k + 1) :: w) ((k + 1) :: k :: w)
  /-- The homotopy is reversed. -/
  | symm {v w w'} (h : ElementaryHomotopy P v w w') : ElementaryHomotopy P v w' w
  /-- The homotopy takes place after the first step. -/
  | cons {v w w'} (k) (h : ElementaryHomotopy P (v + step k) w w') :
      ElementaryHomotopy P v (k :: w) (k :: w')

end Published2.TorusLattice
