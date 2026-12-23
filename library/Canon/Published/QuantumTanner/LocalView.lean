/-
The squares of the left-right Cayley complex of a group and the local views of a word on them.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Local views on the left-right Cayley complex

Let `G` be a group with two families of elements `α : A → G` and `β : B → G`. The *left-right Cayley
complex* in its quadripartite version has four copies of `G` as vertices: the vertices `(s, g, t)`
for two signs `s` and `t` and an element `g` of `G`. An edge with the label `a` joins `(+, g, t)` to
`(-, α a * g, t)`, and an edge with the label `b` joins `(s, g, +)` to `(s, g * β b, -)`. A square
`(g, a, b)` has two edges with the label `a` and two edges with the label `b`.

Quantum Tanner codes are codes on the squares of this complex. Around each vertex there is one
square for each pair of labels, and the *local view* of a word at the vertex is the word that it
has there.

* `Published.QuantumTanner.corner`: the four vertices of a square.
* `Published.QuantumTanner.localView`: the local view of a word at a vertex.
-/

namespace Published.QuantumTanner

variable {G A B F : Type*} [Group G]

/-- The *vertices of a square* of the left-right Cayley complex of a group `G` with the families of
generators `α : A → G`, on the left, and `β : B → G`, on the right. The square `(g, a, b)` has four
vertices, one for each pair of signs: `g` in the copy `(+, +)` of the group, `α a * g` in the copy
`(-, +)`, `g * β b` in the copy `(+, -)` and `α a * g * β b` in the copy `(-, -)`. The sign `+` is
`false`. The families may repeat an element and need not be symmetric.

See more: abn-nlts-hamiltonians-good p.7
See more: abn-nlts-hamiltonians-good p.8
Convention: the complex is the quadripartite one, whose vertices are four copies of the group; its squares are labelled by the vertex in the copy `(+, +)` and the two edges there. -/
def corner (α : A → G) (β : B → G) : G × A × B → Bool × Bool → G
  | (g, _, _), (false, false) => g
  | (g, a, _), (true, false) => α a * g
  | (g, _, b), (false, true) => g * β b
  | (g, a, b), (true, true) => α a * g * β b

/-- The squares around the vertices of one copy of the group. A square is determined by its vertex
in the copy `s` and by the labels of its edges, and each vertex and each pair of labels occur. -/
def cornerEquiv (α : A → G) (β : B → G) (s : Bool × Bool) : G × A × B ≃ G × A × B where
  toFun q := (corner α β q s, q.2)
  invFun p := (corner (fun a => (α a)⁻¹) (fun b => (β b)⁻¹) p s, p.2)
  left_inv := by
    rintro ⟨g, a, b⟩
    obtain ⟨_ | _, _ | _⟩ := s <;> simp [corner, mul_assoc]
  right_inv := by
    rintro ⟨g, a, b⟩
    obtain ⟨_ | _, _ | _⟩ := s <;> simp [corner, mul_assoc]

/-- The *local view* of a word `x` on the squares of the left-right Cayley complex at the vertex `g`
in the copy `s` of the group: the array on `A × B` whose entry at `(a, b)` is the letter of `x` on
the square with the labels `a` and `b` that has this vertex.

See more: abn-nlts-hamiltonians-good p.9
See more: abn-nlts-hamiltonians-good p.11
See more: standard notion (A. Leverrier and G. Zémor, Quantum Tanner codes)
Convention: a square has the same pair of labels at its four vertices, those of its edges. -/
def localView (α : A → G) (β : B → G) (x : G × A × B → F) (s : Bool × Bool) (g : G) (e : A × B) :
    F :=
  x ((cornerEquiv α β s).symm (g, e))

end Published.QuantumTanner
