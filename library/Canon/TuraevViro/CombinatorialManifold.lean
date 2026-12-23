import Canon.CombinatorialMap.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Combinatorial 3-manifolds, given by their cells

A polytope decomposition of a compact oriented 3-manifold, possibly with boundary, is recorded by
the boundary spheres of its 3-cells and the way in which their 2-cells are glued. The boundary of
every 3-cell is a combinatorial map of genus zero, with the orientation induced from the cell, and two
2-cells of these spheres that are the two sides of one interior 2-cell of the manifold are
matched dart by dart, reversing orientation. The cells of the manifold of dimension 0 and 1 are
the classes of vertices and edges of the spheres under this gluing.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold`: the cells, their boundary spheres and the gluing.
* `TuraevViro.CombinatorialThreeManifold.MEdge`, `MVertex`: the edges and vertices of the
  manifold, with `IsBoundaryEdge` and `IsBoundaryVertex` for those on the boundary.
* `TuraevViro.CombinatorialThreeManifold.EdgeOrientation`, `FirstSides`: the choices with which
  labellings and state spaces are written.
-/

namespace TuraevViro

/-- A gluing of polyhedral 3-cells by a pairing of their faces: finitely many 3-cells, each with a
cell decomposition `sphere p` of its boundary sphere, and an involution `glue` of the darts of all
these spheres that pairs distinct faces side by side, reversing the orientations induced from the
cells. A dart that `glue` fixes is a side of a free face; otherwise `glue d` is the side on which
the other face runs along the edge of `d` in the other direction. The glued space need not be a
manifold.

See more: standard textbooks
Convention: every face has a side; two faces of one cell may be paired, and a face is free as a whole or paired as a whole. -/
structure CellGluing where
  /-- The 3-cells. -/
  Cell : Type
  /-- The darts on the boundary of a 3-cell. -/
  Dart : Cell → Type
  /-- The vertices on the boundary of a 3-cell. -/
  Vertex : Cell → Type
  /-- The edges on the boundary of a 3-cell. -/
  Edge : Cell → Type
  /-- The 2-cells on the boundary of a 3-cell. -/
  Face : Cell → Type
  [finiteCell : Finite Cell]
  [finiteDart : ∀ p, Finite (Dart p)]
  /-- The boundary of a 3-cell, with the orientation induced from the cell. -/
  sphere : ∀ p, CombinatorialMapB (Dart p) (Vertex p) (Edge p) (Face p)
  hasGenus_sphere : ∀ p, (sphere p).HasGenus 0
  /-- The gluing of the darts. -/
  glue : Equiv.Perm (Σ p, Dart p)
  glue_glue : ∀ d, glue (glue d) = d
  glue_next_eq_iff : ∀ d : Σ p, Dart p,
    glue ⟨d.1, ((sphere d.1).rot⁻¹ * (sphere d.1).flip) d.2⟩ =
        ⟨d.1, ((sphere d.1).rot⁻¹ * (sphere d.1).flip) d.2⟩ ↔ glue d = d
  next_glue_next : ∀ d : Σ p, Dart p, glue d ≠ d →
    let e := glue ⟨d.1, ((sphere d.1).rot⁻¹ * (sphere d.1).flip) d.2⟩
    (⟨e.1, ((sphere e.1).rot⁻¹ * (sphere e.1).flip) e.2⟩ : Σ p, Dart p) = glue d
  face_glue_ne : ∀ d : Σ p, Dart p, glue d ≠ d →
    (⟨(glue d).1, (sphere (glue d).1).face (glue d).2⟩ : Σ p, Face p) ≠
      ⟨d.1, (sphere d.1).face d.2⟩

namespace CellGluing

variable (G : CellGluing)

/-- A gluing has finitely many 3-cells. -/
instance : Finite G.Cell :=
  G.finiteCell

/-- The boundary of a 3-cell has finitely many darts. -/
instance (p : G.Cell) : Finite (G.Dart p) :=
  G.finiteDart p

/-- The other end of the edge of a dart, in the same sphere. -/
def flip : Equiv.Perm (Σ p, G.Dart p) :=
  Equiv.sigmaCongrRight fun p => (G.sphere p).flip

/-- The next side of the 2-cell of a dart, in the same sphere. -/
def step : Equiv.Perm (Σ p, G.Dart p) :=
  Equiv.sigmaCongrRight fun p => (G.sphere p).rot⁻¹ * (G.sphere p).flip

/-- The 2-cell of which a dart is a side. -/
def faceOf (d : Σ p, G.Dart p) : Σ p, G.Face p :=
  ⟨d.1, (G.sphere d.1).face d.2⟩

/-- A dart is interior when its 2-cell is glued to another one. -/
def IsInterior (d : Σ p, G.Dart p) : Prop :=
  G.glue d ≠ d

/-- One step of the identification of oriented edges: the dart `d` and the other end of the side
glued to it run along one edge of the glued space in the same direction. -/
def SameDirection (d d' : Σ p, G.Dart p) : Prop :=
  G.IsInterior d ∧ d' = G.flip (G.glue d)

/-- The oriented edges of the glued space. -/
def OrientedEdge : Type :=
  Quot G.SameDirection

/-- One step of the identification of edges: glued edges of the spheres. -/
def SameEdge (e e' : Σ p, G.Edge p) : Prop :=
  ∃ d : Σ p, G.Dart p, G.IsInterior d ∧ e = ⟨d.1, (G.sphere d.1).edge d.2⟩ ∧
    e' = ⟨(G.glue d).1, (G.sphere (G.glue d).1).edge (G.glue d).2⟩

/-- The edges of the glued space. -/
def MEdge : Type :=
  Quot G.SameEdge

/-- The edge of the glued space along which a dart runs. -/
def edgeOf (d : Σ p, G.Dart p) : G.MEdge :=
  Quot.mk _ ⟨d.1, (G.sphere d.1).edge d.2⟩

/-- One step of the identification of vertices: a glued side starts where the side glued to it
ends. -/
def SameVertex (v w : Σ p, G.Vertex p) : Prop :=
  ∃ d : Σ p, G.Dart p, G.IsInterior d ∧ v = ⟨d.1, (G.sphere d.1).vert d.2⟩ ∧
    w = ⟨(G.flip (G.glue d)).1, (G.sphere (G.flip (G.glue d)).1).vert (G.flip (G.glue d)).2⟩

/-- The vertices of the glued space. -/
def MVertex : Type :=
  Quot G.SameVertex

/-- The vertex of the glued space at which a dart starts. -/
def vertexOf (d : Σ p, G.Dart p) : G.MVertex :=
  Quot.mk _ ⟨d.1, (G.sphere d.1).vert d.2⟩

/-- An edge of the glued space lies on the boundary when a free 2-cell has a side along it. -/
def IsBoundaryEdge (e : G.MEdge) : Prop :=
  ∃ d, ¬ G.IsInterior d ∧ G.edgeOf d = e

/-- A vertex of the glued space lies on the boundary when a side of a free 2-cell starts at
it. -/
def IsBoundaryVertex (v : G.MVertex) : Prop :=
  ∃ d, ¬ G.IsInterior d ∧ G.vertexOf d = v

open Classical in
/-- Twice the Euler characteristic of the link of a vertex. The link is made of one polygon for
every sphere vertex in the class `v`, its corners are the oriented edges that start at `v`, and
its sides are the corners of 2-cells at `v`, glued in pairs at interior darts. -/
noncomputable def twiceLinkEulerChar (v : G.MVertex) : ℤ :=
  2 * ((Quot.mk G.SameDirection '' {d | G.vertexOf d = v}).ncard : ℤ) -
    {d | G.vertexOf d = v ∧ G.IsInterior d}.ncard -
    2 * {d | G.vertexOf d = v ∧ ¬ G.IsInterior d}.ncard +
    2 * {w : Σ p, G.Vertex p | Quot.mk G.SameVertex w = v}.ncard

end CellGluing

/-- A combinatorial 3-manifold, possibly with boundary: a compact oriented 3-manifold cut into
polytopes, presented as a gluing of polyhedral cells along their faces in which the link of every
vertex is a sphere, or a disc for a vertex on the boundary (`twiceLinkEulerChar_eq`). Since the
faces are glued reversing orientations, no edge is glued to itself reversed, so the glued space
is a manifold, and its free 2-cells make its boundary. The cells of the spheres may be identified
in the glued space.

See more: kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: given up to isomorphism by cells, as combinatorial maps give surfaces; a vertex's link, a connected surface glued from polygons, is sphere or disc by Euler characteristic. Every 2-cell has a side. Wider than decompositions from triangulations by moves M1–M3: reachability by moves is not asked. -/
structure CombinatorialThreeManifold extends CellGluing where
  twiceLinkEulerChar_eq : ∀ v,
    (toCellGluing.IsBoundaryVertex v → toCellGluing.twiceLinkEulerChar v = 2) ∧
    (¬ toCellGluing.IsBoundaryVertex v → toCellGluing.twiceLinkEulerChar v = 4)

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- Sides that follow each other on a 2-cell are both interior or both free. -/
theorem isInterior_step (d : Σ p, M.Dart p) :
    M.toCellGluing.IsInterior (M.toCellGluing.step d) ↔ M.toCellGluing.IsInterior d :=
  not_congr (M.glue_next_eq_iff d)

/-- Gluing reverses the order of the sides. -/
theorem step_glue_step (d : Σ p, M.Dart p) (hd : M.toCellGluing.IsInterior d) :
    M.toCellGluing.step (M.glue (M.toCellGluing.step d)) = M.glue d :=
  M.next_glue_next d hd

/-- No 2-cell is glued to itself. -/
theorem faceOf_glue_ne (d : Σ p, M.Dart p) (hd : M.toCellGluing.IsInterior d) :
    M.toCellGluing.faceOf (M.glue d) ≠ M.toCellGluing.faceOf d :=
  M.face_glue_ne d hd

/-- A 3-cell has finitely many 2-cells on its boundary. -/
instance finiteFace (p : M.Cell) : Finite (M.Face p) :=
  Finite.of_surjective _ (M.sphere p).face_surjective

/-- A 3-cell has finitely many edges on its boundary. -/
instance finiteEdge (p : M.Cell) : Finite (M.Edge p) :=
  Finite.of_surjective _ (M.sphere p).edge_surjective

/-- The manifold has finitely many edges. -/
instance finiteMEdge : Finite M.toCellGluing.MEdge :=
  Finite.of_surjective _ Quot.exists_rep

/-- An orientation of the edges of the manifold, read on the darts: `o d` says that the dart `d`
runs along the positive direction of its edge. -/
def EdgeOrientation : Type :=
  {o : (Σ p, M.Dart p) → Bool // (∀ d, o (M.toCellGluing.flip d) = !o d) ∧
    ∀ d, M.toCellGluing.IsInterior d → o (M.glue d) = !o d}

/-- The orientation of the edges on the boundary of the 3-cell `p`. -/
def EdgeOrientation.onCell {M : CombinatorialThreeManifold} (o : M.EdgeOrientation) (p : M.Cell) :
    {s : M.Dart p → Bool // ∀ d, s ((M.sphere p).flip d) = !s d} :=
  ⟨fun d => o.1 ⟨p, d⟩, fun d => o.2.1 ⟨p, d⟩⟩

/-- A first side of every 2-cell on the boundary of every 3-cell, the same corner for two glued
2-cells: the first side of one is glued to the last side of the other. -/
def FirstSides : Type :=
  {b : ∀ p, {b : M.Face p → M.Dart p // ∀ f, (M.sphere p).face (b f) = f} //
    ∀ (p : M.Cell) (f : M.Face p) (q : M.Cell) (d : M.Dart q),
      M.toCellGluing.IsInterior ⟨p, (b p).1 f⟩ →
      M.glue (M.toCellGluing.step.symm ⟨p, (b p).1 f⟩) = ⟨q, d⟩ →
      (b q).1 ((M.sphere q).face d) = d}

/-- The free 2-cells, which make the boundary of the manifold. -/
def BoundaryFace : Type :=
  {f : Σ p, M.Face p // ∀ d, M.toCellGluing.faceOf d = f → ¬ M.toCellGluing.IsInterior d}

/-- The edges on the boundary of the manifold. -/
def BoundaryEdge : Type :=
  {e : M.toCellGluing.MEdge // M.toCellGluing.IsBoundaryEdge e}

/-- The vertex number of the manifold, doubled: two for every interior vertex and one for every
vertex on the boundary. -/
noncomputable def twiceVertexNumber : ℕ :=
  2 * {v : M.toCellGluing.MVertex | ¬ M.toCellGluing.IsBoundaryVertex v}.ncard +
    {v : M.toCellGluing.MVertex | M.toCellGluing.IsBoundaryVertex v}.ncard

end CombinatorialThreeManifold

end TuraevViro
