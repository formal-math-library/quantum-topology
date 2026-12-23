/-
The exterior of a fundamental shadow link, glued from truncated octahedra.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic

/-!
# The exterior of a fundamental shadow link

The complement of a fundamental shadow link is a union of blocks, each of two regular ideal
octahedra: in a truncated tetrahedron with its edges removed the edges count as ideal vertices.
With the ideal vertices cut off the octahedra become truncated octahedra, and the same gluings make
of them a compact manifold, the exterior of the link.  Its boundary is made of the cuts.

## Main definitions

* `Published3.truncatedOctahedron`: the truncated octahedron, in barycentric coordinates.
* `Published3.ShadowLink.Exterior D`: the exterior of the link.
* `Published3.ShadowLink.IsOctahedralDecomposition D h`: the homeomorphism `h` decomposes the
  complement of the link into octahedra.
-/

noncomputable section

namespace Published3

/-- The **truncated octahedron**, in the barycentric coordinates of a tetrahedron.  The middles of
the six edges of the tetrahedron span a regular octahedron, the part `p i ≤ 1/2` of the tetrahedron.
Its vertex on the edge between the corners `i` and `j` is cut off along `p i + p j = 5/6`, at a
third of the edges of the octahedron.  There are eight hexagons, `p i = 0` on the face opposite to
the corner `i` and `p i = 1/2` at the corner `i`, and six squares, the cuts.

See more: standard notion (truncated octahedron) -/
def truncatedOctahedron : Set (Fin 4 → ℝ) :=
  {p | ((∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) ∧ ∀ i j, i ≠ j → p i + p j ≤ 5 / 6) ∧ ∑ i, p i = 1}

namespace ShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The identifications of the truncated octahedra, two layers over each vertex of the graph.  The
two layers agree on the hexagons `p i = 0`, and the hexagon at the corner `i` over the vertex `v`
goes to the one at the other end of the edge of the graph, into the other layer exactly when the map
of corners is an even permutation. -/
def IsGlued (x y : Fin g × truncatedOctahedron × Bool) : Prop :=
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ ∃ i, x.2.1.1 i = 0) ∨
    ∃ i, x.2.1.1 i = 1 / 2 ∧ y.1 = (D.partner (x.1, i)).1 ∧
      (∀ j, y.2.1.1 (D.gluing (x.1, i) j) = x.2.1.1 j) ∧
      y.2.2 = if Equiv.Perm.sign (D.gluing (x.1, i)) = 1 then !x.2.2 else x.2.2

/-- The **exterior of a fundamental shadow link**, the compact form of its complement: over each
vertex of the graph lies a block of two truncated octahedra glued along four hexagons, and the
blocks are glued in pairs along the other hexagons, as the edges of the graph say.

See more: costantino-6j-hyperbolic-volume p.6
See more: costantino-6j-hyperbolic-volume p.4
Convention: the blocks are those with all angles `0`, made of two regular ideal octahedra; the ideal vertices are cut off, and so the cusps of the source become boundary tori. -/
def Exterior : Type := Quot (IsGlued D)

instance : TopologicalSpace (Exterior D) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The boundary of the exterior: the image of the squares at which the ideal vertices of the
octahedra are cut off. -/
def boundary : Set (Exterior D) :=
  Quot.mk (IsGlued D) '' {x | ∃ i j, i ≠ j ∧ x.2.1.1 i + x.2.1.1 j = 5 / 6}

/-- A homeomorphism from the interior of the exterior to the complement of the link is an
**octahedral decomposition** of the complement if it takes the truncated octahedron over the vertex
`v` in the layer `b`, without its squares, into the truncated tetrahedron of the same block and
layer, so that just the points of the hexagon `p i = 0` go to the face opposite to the corner `i`,
and just those of the hexagon `p i = 1/2` to the truncation triangle at the corner `i`.

See more: costantino-6j-hyperbolic-volume p.6 -/
def IsOctahedralDecomposition (h : ↥(boundary D)ᶜ ≃ₜ ↥D.linkᶜ) : Prop :=
  ∀ (v : Fin g) (p : truncatedOctahedron) (b : Bool)
    (hp : Quot.mk (IsGlued D) (v, p, b) ∈ (boundary D)ᶜ), ∃ q : FundamentalShadowLink.Block,
      (h ⟨_, hp⟩ : D.Space) = Quot.mk D.Glued (v, q, b) ∧
        ∀ i, (q.1 i = 0 ↔ p.1 i = 0) ∧ (q.1 i = 2 / 3 ↔ p.1 i = 1 / 2)

end ShadowLink

end Published3

end
