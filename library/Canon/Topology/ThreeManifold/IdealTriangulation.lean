import Canon.Topology.Triangulation.Ideal

open Set Topology
open scoped Manifold

noncomputable section

namespace TetrahedralGluing

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The ideal vertices of the complex `K = X / Φ` of a face pairing: the images in `K` of the
corners `Pi.single a 1` of the tetrahedra. These are the vertices of Thurston's `K` (printed
p. 48); the 3-manifold of an ideal triangulation is their complement. Corners of different
tetrahedra become one ideal vertex when the face pairing identifies them; no other point of `K`
is a vertex.

See more: thurston-gt3m-notes, §4.2, unnumbered.
Catalogue: qt-con-ideal-triangulation-of-a-3-manifold. -/
def idealVertices : Set g.space :=
  range fun p : τ × Fin 4 => g.vertex p.1 p.2

end TetrahedralGluing

/-- An ideal triangulation of the 3-manifold `M` (Thurston): `M` is obtained by gluing finitely
many tetrahedra `T₁, …, Tₙ` in pairs along their faces by affine maps (the face pairing
`gluing`, whose space `gluing.space` is the complex `K`) and then deleting the vertices: `homeo`
identifies the complement of the ideal vertices of `K`, with the subspace topology, with `M`.
The source (p. 48) states the definition only briefly; the conditions that faces are glued in
pairs, affinely, none to itself and none left free are our reading of it.

The number `n` of tetrahedra is finite, as in the source; `n = 0` is allowed and triangulates the
empty manifold. `M` is charted over `EuclideanHalfSpace 3`; that it has no boundary points, since
no face is left unglued, is asserted here but not carried by any field of the structure.

See more: thurston-gt3m-notes, §4.2, unnumbered.
Catalogue: qt-con-ideal-triangulation-of-a-3-manifold. -/
structure IdealTetrahedralDecomposition (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] where
  /-- The number of tetrahedra. -/
  n : ℕ
  /-- The face pairing of the tetrahedra `T₁, …, Tₙ`; its space is the complex `K`. -/
  gluing : TetrahedralGluing (Fin n)
  /-- The identification of `K` minus its ideal vertices with `M`. -/
  homeo : (gluing.idealVerticesᶜ : Set gluing.space) ≃ₜ M

namespace IdealTetrahedralDecomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : IdealTetrahedralDecomposition M)

/-- The 1-skeleton of an ideal triangulation of `M`: the points of `M` lying on an edge of one of
the tetrahedra, that is, whose point of `K` is the image of a point `x` of a tetrahedron with
`xᵢ = 0` for all corners `i` outside some pair `{k, l}`. The ideal vertices are not in `M`, so
these are the open edges. The complement `M ∖ oneSkeleton` is where a realisation of the
tetrahedra as ideal hyperbolic tetrahedra induces a hyperbolic structure (p. 48). The source
gives no definition of the 1-skeleton; this set is our reading.

See more: thurston-gt3m-notes, §4.2, unnumbered.
Catalogue: qt-con-ideal-triangulation-of-a-3-manifold. -/
def oneSkeleton : Set M :=
  {m | ∃ x : Σ _ : Fin T.n, stdSimplex ℝ (Fin 4),
    Quot.mk T.gluing.Glued x = (T.homeo.symm m : T.gluing.space) ∧
      ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → (x.2 : Fin 4 → ℝ) i = 0}

end IdealTetrahedralDecomposition
