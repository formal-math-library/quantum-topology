/-
Paths of diagonal flips and their homotopies in the associahedron.
-/
import Canon.Combinatorics.WalkHomotopy
import Canon.Lemmas.Links2.PolygonFlip

/-!
# Homotopy of sequences of flips

The triangulations of a polygon and their flips are the vertices and edges of the associahedron. Its
faces of dimension two are squares, given by two flips that do not interfere, and pentagons, given
by the five triangulations of a pentagon. A sequence of flips is a path along the edges, and it may
be moved across these faces.

## Main definitions

* `Published2.PolygonFlip.flipGraph`: the graph of triangulations and flips.
* `Published2.PolygonFlip.IsSquare`, `Published2.PolygonFlip.IsPentagon`: the squares and pentagons
  of the associahedron.
* `Published2.PolygonFlip.IsMove`: the elementary moves of paths of flips.
* `Published2.PolygonFlip.Homotopic`: homotopy of paths of flips.
-/

namespace Published2.PolygonFlip

/-- The graph whose vertices are the triangulations of a polygon with `n + 3` vertices and whose
edges are the flips: the vertices and edges of the **associahedron**.

See more: ghrs-1-efficient-triangulations p.39 -/
def flipGraph (n : ℕ) : SimpleGraph (PolygonTriangulation n) where
  Adj := IsFlip
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨not_isFlip_self⟩

variable {n : ℕ}

/-- The four triangulations are the corners of a **square** of the associahedron, `A` opposite to
`D`: they come from `A` by flipping two of its diagonals, `d` to get `B`, `e` to get `C` and both to
get `D`, where no triangle of `A` has both `d` and `e` as sides, so that the two quadrilaterals in
which the flips take place have no interior point in common.

See more: ghrs-1-efficient-triangulations p.39 -/
def IsSquare (A B C D : PolygonTriangulation n) : Prop :=
  ∃ d ∈ A.diagonals, ∃ e ∈ A.diagonals,
    (∀ t ∈ triangles A, ¬{d.1.1, d.1.2, e.1.1, e.1.2} ⊆ t) ∧
      B = flip A d ∧ C = flip A e ∧ D = flip B e

/-- The triangulations `P 0, …, P 4` are the corners, in their order, of a **pentagon** of the
associahedron: they agree outside of a pentagon with vertices `v 0, …, v 4` and are its five
triangulations inside of it. The one of `P i` has its two diagonals at the vertex `v (2 * i)`.

See more: ghrs-1-efficient-triangulations p.39 -/
def IsPentagon (P : Fin 5 → PolygonTriangulation n) : Prop :=
  ∃ (v : Fin 5 → Fin (n + 3)) (R : Finset (Finset (Fin (n + 3)))), ∀ i, triangles (P i) =
    R ∪ {{v (2 * i), v (2 * i + 1), v (2 * i + 2)}, {v (2 * i), v (2 * i + 2), v (2 * i + 3)},
      {v (2 * i), v (2 * i + 3), v (2 * i + 4)}}

/-- The closed paths of flips that go once around a square or a pentagon. -/
def boundaries (T : PolygonTriangulation n) : Set ((flipGraph n).Walk T T) :=
  {c | (∃ A B C D, IsSquare A B C D ∧ c.support = [A, B, D, C, A]) ∨
    ∃ P, IsPentagon P ∧ c.support = [P 0, P 1, P 2, P 3, P 4, P 0]}

/-- The path `q` of flips arises from `p` by an **elementary move**: either a flip that is undone at
once is removed, or a part `a` of `p` that runs along some sides of a square or a pentagon is
replaced by the path `b` along its other sides.

See more: ghrs-1-efficient-triangulations p.40 -/
def IsMove {T T' : PolygonTriangulation n} (p q : (flipGraph n).Walk T T') : Prop :=
  ∃ (A B : PolygonTriangulation n) (u : (flipGraph n).Walk T A) (a b : (flipGraph n).Walk A B)
    (v : (flipGraph n).Walk B T'), p = u.append (a.append v) ∧ q = u.append (b.append v) ∧
      (a.length = 2 ∧ b.length = 0 ∨ a.append b.reverse ∈ boundaries A)

/-- **Homotopy** with fixed ends of paths of flips, in the complex of the vertices, edges, squares
and pentagons of the associahedron.

See more: ghrs-1-efficient-triangulations p.40 -/
def Homotopic {T T' : PolygonTriangulation n} (p q : (flipGraph n).Walk T T') : Prop :=
  SimpleGraph.WalkHomotopic boundaries p q

end Published2.PolygonFlip
