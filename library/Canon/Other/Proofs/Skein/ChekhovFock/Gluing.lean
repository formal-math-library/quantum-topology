import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Triangle gluings

The combinatorial data of an ideal triangulation of an oriented surface: which edge is each side of
each face, the sides being listed in the order of the boundary orientation of the face. From this
data come the signed count of corners that defines the Chekhov–Fock algebra and the diagonal
exchange of an edge that separates two different faces.
-/

namespace Canon

/--
The gluing data of an ideal triangulation of an oriented punctured surface with edge set `E` and
face set `F`: `side f n` is the edge on the `n`-th side of the face `f`, the three sides being
listed anticlockwise, that is with the interior of the face to the left. Every edge is exactly one
side (an edge on the boundary) or exactly two sides (an interior edge), possibly of the same face.




-/
structure TriangleGluing (E F : Type*) where
  /-- The edge on a given side of a given face, sides numbered anticlockwise. -/
  side : F → Fin 3 → E
  /-- Each edge is one or two of the sides of the faces. -/
  ncard_incidences : ∀ e, {p : F × Fin 3 | side p.1 p.2 = e}.ncard = 1 ∨
    {p : F × Fin 3 | side p.1 p.2 = e}.ncard = 2

namespace TriangleGluing

variable {E F F' : Type*} (G : TriangleGluing E F)

/-- The sides of faces that lie on the edge `e`. -/
def incidences (e : E) : Set (F × Fin 3) := {p | G.side p.1 p.2 = e}

/--
A boundary edge of the triangulation: an edge that is a side of one face only, once.


-/
def IsBoundaryEdge (e : E) : Prop := (G.incidences e).ncard = 1

/--
An interior edge of the triangulation: an edge to which two sides of faces are glued.


-/
def IsInteriorEdge (e : E) : Prop := (G.incidences e).ncard = 2

/--
An edge admits a diagonal exchange when it separates two different faces.


-/
def IsFlippable (e : E) : Prop :=
  ∃ T₁ T₂ : F, T₁ ≠ T₂ ∧ (∃ n, G.side T₁ n = e) ∧ ∃ n, G.side T₂ n = e

/--
The number `a i j` of corners of faces that are bounded by the edges `i` and `j` with `i` first
when one turns anticlockwise about the vertex inside the corner. With anticlockwise numbering
these are the corners between side `n` on the edge `j` and side `n + 1` on the edge `i`.




-/
noncomputable def cornerCount (i j : E) : ℕ :=
  {p : F × Fin 3 | G.side p.1 (p.2 + 1) = i ∧ G.side p.1 p.2 = j}.ncard

/--
The skew-symmetric adjacency matrix `σ i j = a i j - a j i` of a triangulation, `a i j` counting
the corners in which `i` comes first anticlockwise about the vertex.




-/
noncomputable def skewAdjacency : Matrix E E ℤ :=
  Matrix.of fun i j => (G.cornerCount i j : ℤ) - G.cornerCount j i

end TriangleGluing

/-- Two triples of sides of a face are the same cyclically ordered triple. -/
def IsRotation {α : Type*} (s t : Fin 3 → α) : Prop := ∃ d : Fin 3, ∀ n, s n = t (n + d)

namespace TriangleGluing

variable {E F F' : Type*}

/--
`IsSquare G i j k l m`: the edge `i` separates two different faces, which form a square whose
sides are named as in Liu's list of cases. Its corners are met in the clockwise order `jk`, `kl`,
`lm`, `mj`, and the diagonal `i` joins `jk` to `lm`; so the sides `j, k, l, m` go clockwise and,
anticlockwise, the faces are `(l, k, i)` and `(j, m, i)`. Some of `j, k, l, m` may coincide.




-/
def IsSquare (G : TriangleGluing E F) (i j k l m : E) : Prop :=
  ∃ T₁ T₂ : F, T₁ ≠ T₂ ∧
    IsRotation (G.side T₁) ![l, k, i] ∧ IsRotation (G.side T₂) ![j, m, i]

/--
`IsFlip G G' i`: the triangulation `G'` comes from `G` by exchanging the edge `i` for the other
diagonal of the square formed by its two faces. If these faces are `(l, k, i)` and `(j, m, i)`
anticlockwise, they are replaced by `(m, l, i)` and `(k, j, i)`, and every other face is kept.




-/
def IsFlip (G : TriangleGluing E F) (G' : TriangleGluing E F') (i : E) : Prop :=
  ∃ (j k l m : E) (T₁ T₂ : F) (π : F ≃ F'), T₁ ≠ T₂ ∧
    IsRotation (G.side T₁) ![l, k, i] ∧ IsRotation (G.side T₂) ![j, m, i] ∧
    IsRotation (G'.side (π T₁)) ![m, l, i] ∧ IsRotation (G'.side (π T₂)) ![k, j, i] ∧
    ∀ f, f ≠ T₁ → f ≠ T₂ → IsRotation (G'.side (π f)) (G.side f)

end TriangleGluing

end Canon
