import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Published2.BarycentricSubdivision.Coordinate
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Triangulation.Basic

/-!
# Chain-mail links

The dual handle decomposition of a triangulated 3-manifold has a 0-handle for each tetrahedron, a
1-handle for each triangle and a 2-handle for each edge, apart from the triangles and edges of the
boundary.  The handles of index zero and one form a handlebody `H`.  Embed `H` in space.  The
meridians of the 1-handles and the attaching curves of the 2-handles, the latter pushed a little
into `H`, become the components of a framed link, the chain-mail link of Roberts, with bands that
are parallel to the surface of `H`.

## Main definitions

* `Published2.ChainMail.height K`: the height of the points of a triangulation over the dual graph.
* `Published2.ChainMail.meridian K f`, `Published2.ChainMail.attachingCurve K e`: the curves.
* `Published2.ChainMail.IsChainMail K L`: the framed link `L` is a chain-mail link of `K`.
-/

open Published2.BarycentricSubdivision Published2.Pseudomanifold Set
open scoped Manifold

noncomputable section

namespace Published2.ChainMail

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The **height** of a point of the triangulation `K` over the dual graph, whose vertices are the
barycentres of the tetrahedra and whose edges join these through the triangles. It is the sum of the
barycentric coordinates at the vertices and the edges of `K`, with respect to the barycentric
subdivision, so it is `0` on the dual graph and `1` on the edges of `K`. For `0 < c < 1` the points
of height at most `c` form a regular neighbourhood of the dual graph, the dual handlebody, and
those of height `c` its surface.

See more: Rourke and Sanderson, Introduction to Piecewise-Linear Topology, Chapter 3 -/
def height (x : K.stdRealization) : ℝ :=
  ∑ s with s.card ≤ 2,
    coordinate K.toPreAbstractSimplicialComplex (Finsupp.equivFunOnFinite.symm x.1) s

/-- The **meridian** of the 1-handle of a triangle `f`: the closed curve in `f` in which the
triangle meets a surface parallel to that of the dual handlebody. It bounds the disc of the points
of `f` of smaller height, a cocore of the 1-handle.

See more: detcherry-kalfagianni-yang-tv-volume p.12
Convention: the surface is that of height `3 / 5`. -/
def meridian (f : Finset V) : Set K.stdRealization :=
  {x | x.1 ∈ AbstractSimplicialComplex.closedFace f ∧ height K x = 3 / 5}

/-- The **attaching curve** of the 2-handle of an edge `e`, pushed into the dual handlebody: the
closed curve around `e` in which the dual cell of `e` meets a surface parallel to that of the dual
handlebody, inside the surface of the meridians. The dual cell of `e` consists of the points that
only have coordinates at simplices containing `e`, with respect to the barycentric subdivision.

See more: detcherry-kalfagianni-yang-tv-volume p.12
Convention: the surface is that of height `1 / 2`. -/
def attachingCurve (e : Finset V) : Set K.stdRealization :=
  {x | (∀ s, ¬ e ⊆ s → coordinate K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) s = 0) ∧ height K x = 1 / 2}

/-- The framed link `L` of `ℝ³` is a **chain-mail link** of the triangulation `K` of a compact
3-manifold: for an embedding `h` in `ℝ³` of the dual handlebody of `K`, the part below some height
`c`, the components of `L` are the images of the meridians of the 1-handles, one for each interior
triangle, and of the attaching curves of the 2-handles, one for each interior edge, pushed into the
handlebody. The framing of a component is given by a band in the image of the surface of its curve,
which is parallel to that of the handlebody: it is the linking number of the two edges of the band.

See more: detcherry-kalfagianni-yang-tv-volume p.12
See more: standard textbooks
Convention: the handle decomposition is the dual one of a triangulation; the manifold may be singular at the vertices, where the 3-handles are, as these do not matter; the embedding is arbitrary, as in the source, and may reverse orientation. -/
def IsChainMail {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  let S := interiorSimplices K.toPreAbstractSimplicialComplex 3
  let γ := Sum.elim (fun e : {e ∈ S | e.card = 2} => attachingCurve K e)
    fun f : {f ∈ S | f.card = 3} => meridian K f
  ∃ (c : ℝ) (h : {x // height K x ≤ c} → EuclideanSpace ℝ (Fin 3)) (σ : _ ≃ Fin n)
    (T : Knot.Tube L.toLink), Topology.IsEmbedding h ∧ ∀ i,
      (∀ x ∈ γ i, height K x < c) ∧ range (L.toLink (σ i)) = h '' {x | x.1 ∈ γ i} ∧
      (∀ t, ∀ r ∈ Icc (0 : ℝ) 1, T (σ i) (t, r) ∈ h '' {x | ∃ y ∈ γ i, height K x = height K y}) ∧
      (T.corePair (σ i)).linkingNumber 0 1 = L.framing (σ i)

end Published2.ChainMail

end
