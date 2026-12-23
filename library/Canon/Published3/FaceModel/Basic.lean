import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Face models

In a face model of statistical mechanics ("interaction round a face") the states are the walks on
a graph, and the faces of the square lattice carry Boltzmann weights that depend on the four
vertices at their corners.  Adding one face to a row of the lattice changes one vertex of a walk.
This gives operators on the functions on the walks of `n` steps from `a` to `b`, one for each of
the `n - 1` inner vertices; when they are unitary and satisfy the relations of the braid group,
the model gives a unitary representation of the braid group on `n` strands.

## Main definitions

* `Published3.FaceModel.Walk adj n a b`: the walks of `n` steps from `a` to `b`.
* `Published3.FaceModel.generator adj W n a b i`: the matrix of the face at the vertex `i + 1`.
* `Published3.FaceModel.IsUnitaryBraided adj W n a b`: the matrices are unitary and satisfy the
  braid relations.
-/

namespace Published3.FaceModel

variable {V R : Type*}

/-- The walks of `n` steps from `a` to `b` on the graph with the vertices `V` in which the
neighbours of `v` are the `w` with `adj v w`: the sequences `p 0, …, p n` of vertices with
`p 0 = a` and `p n = b` in which every vertex but the first is a neighbour of the one before it. -/
abbrev Walk (adj : V → V → Prop) (n : ℕ) (a b : V) : Type _ :=
  {p : Fin (n + 1) → V // p 0 = a ∧ p (Fin.last n) = b ∧ ∀ j : Fin n, adj (p j.castSucc) (p j.succ)}

/-- The matrix of the generator number `i` of a face model, for `i = 0, …, n - 2`, on the walks of
`n` steps from `a` to `b`: the operator that adds one face of the lattice to the walk at its vertex
number `i + 1`.  Its entry at two walks `p` and `q` vanishes unless they agree at all the other
vertices; then it is the Boltzmann weight `W l d r u` of the face whose corners are the common
vertices `l` and `r` of the walks at the positions `i` and `i + 2`, on the left and on the right,
and their vertices at the position `i + 1`, that of `q` below, `d`, and that of `p` above, `u`.

See more: standard textbooks
Convention: generators are numbered from 0 as in `Braid.BraidGroup.σ`; columns are the walks before, rows the walks after the face is added; weights list the corners of a face in the order left, below, right, above. -/
def generator [DecidableEq V] [Zero R] (adj : V → V → Prop) (W : V → V → V → V → R) (n : ℕ)
    (a b : V) (i : Fin (n - 1)) : Matrix (Walk adj n a b) (Walk adj n a b) R :=
  Matrix.of fun p q =>
    if ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j then
      W (q.1 ⟨i, by omega⟩) (q.1 ⟨i + 1, by omega⟩) (q.1 ⟨i + 2, by omega⟩) (p.1 ⟨i + 1, by omega⟩)
    else 0

/-- The face model with the complex weights `W` is **unitary and braided** on the walks of `n` steps
from `a` to `b`: its generators are unitary, and they satisfy the relations of the Artin generators
of the braid group on `n` strands, so that they give a unitary representation of this group.  In
this way Akutsu, Deguchi and Wadati obtain representations of the braid groups from solvable face
models, and the path model of Aharonov, Jones and Landau is one.  Only the relation of neighbouring
generators is a condition; distant generators change different vertices, and commute.

See more: standard textbooks
See more: Belavin, Gepner, Li, Tessler, The 4-CB algebra and solvable lattice models, arXiv:1909.02472,
§1.1.2, (1.3), (1.8), (1.9) (after Akutsu, Deguchi, Wadati, 1988) -/
structure IsUnitaryBraided [DecidableEq V] [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (W : V → V → V → V → ℂ) (n : ℕ) (a b : V) : Prop where
  /-- The generators are unitary. -/
  unitary (i : Fin (n - 1)) : generator adj W n a b i ∈ Matrix.unitaryGroup (Walk adj n a b) ℂ
  /-- Neighbouring generators satisfy the braid relation. -/
  braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    generator adj W n a b i * generator adj W n a b j * generator adj W n a b i =
      generator adj W n a b j * generator adj W n a b i * generator adj W n a b j

end Published3.FaceModel
