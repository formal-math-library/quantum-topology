import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology
open scoped Manifold

noncomputable section

/-- The truncated tetrahedron: the points `x` of the standard simplex `Δ³ ⊆ ℝ⁴` with
`xₖ ≤ 2/3` at every corner `k` to be truncated (`T k`). The truncation triangles `xₖ = 2/3` are
disjoint, and corners with `¬ T k` are kept.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
See more: detcherry-kalfagianni-yang-tv-volume, p. 9, prose after Definition 2.6.
See more: chen-yang-volume-conjectures-rt-tv, §2.1, unnumbered.
Catalogue: qt-con-ideal-triangulation. -/
def truncatedTetrahedron (T : Fin 4 → Prop) : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ k, T k → x k ≤ 2 / 3}

/-- A gluing of finitely many (partially truncated) tetrahedra in pairs along faces: a face
pairing `TetrahedralGluing ι` of Pachner's module together with the corners to be truncated. A
face is a pair `(a, j)`: the face `xⱼ = 0` of the tetrahedron `a`, opposite the corner `j`. Every
face is glued to a different face `partner (a, j)` by the affine map permuting vertices by
`vertexMap (a, j)`, which sends the corner `j` to the opposite corner of the partner face and is
inverted by the partner's map; here it also matches truncated corners with truncated corners.
Singular gluings are admitted (two faces of one tetrahedron may be paired); this singular
reading is a decision of ours.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
See more: detcherry-kalfagianni-yang-tv-volume, p. 9, prose after Definition 2.6.
See more: chen-yang-volume-conjectures-rt-tv, §2.1, unnumbered.
Catalogue: qt-con-ideal-triangulation. -/
structure TruncatedTetrahedralGluing where
  /-- The index type of the tetrahedra. -/
  ι : Type
  /-- There are finitely many tetrahedra. -/
  finite : Finite ι
  /-- The underlying face pairing of the (untruncated) tetrahedra. -/
  toTetrahedralGluing : TetrahedralGluing ι
  /-- The corners to be truncated. -/
  truncated : ι → Fin 4 → Prop
  /-- Truncated corners of a face go to truncated corners of its partner. -/
  truncated_glue : ∀ f k, k ≠ f.2 → (truncated f.1 k ↔
    truncated (toTetrahedralGluing.partner f).1 (toTetrahedralGluing.vertexMap f k))

namespace TruncatedTetrahedralGluing

variable (G : TruncatedTetrahedralGluing)

/-- The disjoint union of the truncated tetrahedra of a gluing.

See more: detcherry-kalfagianni-yang-tv-volume, p. 9, prose after Definition 2.6.
Catalogue: qt-con-ideal-triangulation. -/
abbrev Pieces : Type := Σ a : G.ι, truncatedTetrahedron (G.truncated a)

/-- The face identifications: the point `x` on the face `xⱼ = 0` of the tetrahedron `a` is glued
to the point `y` of the tetrahedron of `partner (a, j)` with `y (vertexMap (a, j) k) = x k` for
every corner `k`, as in `TetrahedralGluing.Glued`: the face is glued to its partner face by the
affine map that takes the corners to the corners by the bijection `vertexMap (a, j)`.
Generating relation only; Quot closes it.

See more: detcherry-kalfagianni-yang-tv-volume, p. 9, prose after Definition 2.6.
Catalogue: qt-con-ideal-triangulation. -/
def rel (p q : G.Pieces) : Prop :=
  ∃ j : Fin 4, (p.2 : Fin 4 → ℝ) j = 0 ∧ (G.toTetrahedralGluing.partner (p.1, j)).1 = q.1 ∧
    ∀ k, (q.2 : Fin 4 → ℝ) (G.toTetrahedralGluing.vertexMap (p.1, j) k) = (p.2 : Fin 4 → ℝ) k

/-- The space of a gluing: the quotient of the disjoint union of the pieces by the face
identifications, with the quotient topology. -/
abbrev Glued : Type := Quot G.rel

/-- The truncation triangles: the points `xₖ = 2/3` at a truncated corner `k`.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
Catalogue: qt-con-ideal-triangulation. -/
def truncationTriangles : Set G.Pieces :=
  {p | ∃ k, G.truncated p.1 k ∧ (p.2 : Fin 4 → ℝ) k = 2 / 3}

end TruncatedTetrahedralGluing

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A partially ideal triangulation of the 3-manifold `M`: a gluing of finitely many partially
truncated tetrahedra together with a homeomorphism of its space onto `M` that carries the
truncation triangles exactly onto the boundary `∂M`. With no corner truncated it is a singular
triangulation of a closed manifold. The singular reading is a decision of ours, and
orientability of `M` is dropped: users who need it must assume it on `M`.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
Catalogue: qt-con-ideal-triangulation. -/
structure PartiallyIdealTriangulation where
  /-- The gluing of tetrahedra. -/
  gluing : TruncatedTetrahedralGluing
  /-- The identification of the glued space with `M`. -/
  homeo : gluing.Glued ≃ₜ M
  /-- The truncation triangles triangulate the boundary of `M`. -/
  image_truncationTriangles :
    (homeo ∘ Quot.mk gluing.rel) '' gluing.truncationTriangles = (𝓡∂ 3).boundary M

namespace PartiallyIdealTriangulation

variable {M} (τ : PartiallyIdealTriangulation M)

/-- The map of the disjoint union of the tetrahedra onto `M`. -/
def pieceMap (p : τ.gluing.Pieces) : M :=
  τ.homeo (Quot.mk _ p)

/-- The set `V` of interior vertices: the vertices of the triangulation of `M` that do not lie
on `∂M`.
Proved as `interiorVertices_eq_corners_diff_boundary`: these are exactly the images of the
corners of the pieces (tetrahedron corners and truncation-triangle corners) that do not lie
in `∂M`.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
Catalogue: qt-con-ideal-triangulation. -/
def interiorVertices : Set M :=
  τ.pieceMap '' {p | ∃ k, ¬τ.gluing.truncated p.1 k ∧ (p.2 : Fin 4 → ℝ) = Pi.single k 1}

/-- The set `E` of interior edges: the edges of the triangulation of `M` that are edges of the
tetrahedra (the points with `xᵢ = 0` for `i ∉ {k, l}`), truncated where their ends are; the
edges of the truncation triangles are not among them.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
See more: detcherry-kalfagianni-yang-tv-volume, p. 9, prose after Definition 2.6.
Catalogue: qt-con-ideal-triangulation. -/
def interiorEdges : Set (Set M) :=
  {S | ∃ (a : τ.gluing.ι) (k l : Fin 4), k ≠ l ∧
    S = τ.pieceMap '' {p | p.1 = a ∧ ∀ i, i ≠ k → i ≠ l → (p.2 : Fin 4 → ℝ) i = 0}}

end PartiallyIdealTriangulation
