/-
Triangulations of surfaces with marked boundary circles and of cobordisms with corners.
-/
import Canon.Bordism.Empty
import Canon.Bordism.TwoBordism
import Canon.Triangulation.PositiveOrdering
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# Triangulations of the cells of the bordism bicategory in dimensions one, two and three

A surface `S` between closed 1-manifolds, with marked points on its outgoing end, is triangulated
with vertices at the marked points and closed by discs.  A cobordism with corners between two
such surfaces is triangulated after its sides over the outgoing end are collapsed along the
segments `[0, 1] × {y}`; the collapsed space has the two surfaces, glued along that end, as
boundary.

## Main definitions

* `BordismB.TwoBordism.Collapsed W`: the cobordism with its outgoing side collapsed.
* `TuraevViro.SurfaceTriangulation`: a triangulation of a surface with marked points.
* `TuraevViro.CobordismTriangulation`: a triangulation of a collapsed cobordism that restricts
  to given triangulations of the two surfaces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N}

/-- Two points of a cobordism with corners are on one collapsed segment: they are the points
over `(u, y)` and `(u', y)` of the side over the outgoing end. -/
def TwoBordism.SameSegment (W : TwoBordism S S') (p q : W.carrier) : Prop :=
  ∃ (u u' : Set.Icc (0 : ℝ) 1) (y : N.carrier),
    p = W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (u, y)) ∧
      q = W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (u', y))

/-- A cobordism with corners with every segment `[0, 1] × {y}` of the side over the outgoing
end collapsed to a point, with the quotient topology. -/
abbrev TwoBordism.Collapsed (W : TwoBordism S S') : Type :=
  Quot W.SameSegment

end BordismB

namespace TuraevViro

open BordismB TriangulationB

variable {N : ClosedOrientedManifold 1}

/-- The orientation `o`, or the opposite one when `reversed` is true. -/
def orientBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (reversed : Bool) (o : Manifold.Orientation I X) :
    Manifold.Orientation I X :=
  if reversed then -o else o

/-- A combinatorial extended surface, given by a triangulation outside the discs: a triangulation
of the oriented surface `S`, whose incoming end is empty, compatible with its smooth structure on
open triangles and with a vertex at the marked point `p j` of every circle of the outgoing end,
together with the cell decomposition of the surface closed by one disc along each circle, the
marked point being the first vertex of its disc.  The orientation is that of `S`, or the
opposite one when `reversed` is true.

See more: kirillov-balsam-turaev-viro-extended-tqft p.25
See more: kirillov-balsam-turaev-viro-extended-tqft p.22
Convention: the 2-cells outside the discs are the triangles of a triangulation; all circles are outgoing, as the extended surface has discs on all of them; the decomposition of the closed surface is carried as data. -/
structure SurfaceTriangulation (reversed : Bool)
    (S : BordismB (ClosedOrientedManifold.empty 1) N) {ι : Type}
    (p : ι → N.carrier) where
  /-- The triangulation. -/
  triangulation : TriangulationB S.carrier
  smooth : triangulation.IsSmoothlyOrientable (orientBy reversed S.orientation) id 2
  /-- The vertex at a marked point. -/
  marked : ι → Fin triangulation.numVertices
  simplex_marked : ∀ j,
    triangulation.simplex {marked j} = {S.outCollar (⟨0, le_rfl⟩, p j)}
  /-- The cell decomposition of the closed surface. -/
  closure : DiscClosure triangulation.complex.toPreAbstractSimplicialComplex
    {s | triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} marked

variable {reversed : Bool} {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type}
  {p : ι → N.carrier}

/-- A triangulation of the cobordism `W` from `S` to `S'`, with its outgoing side collapsed,
compatible with the smooth structure on open tetrahedra, which restricts to the triangulations
`T` and `T'` of the two surfaces: the increasing maps of vertices give the collars of the source
and of the target at `0` in barycentric coordinates.  The positive orderings orient the complex,
so every tetrahedron has one and is smooth on its interior.
 -/
structure CobordismTriangulation (W : TwoBordism S S') (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation reversed S' p) where
  /-- The triangulation. -/
  triangulation : TriangulationB W.Collapsed
  /-- The two surfaces as subcomplexes. -/
  relative : RelativeComplex T.closure T'.closure
    triangulation.complex.toPreAbstractSimplicialComplex
    {s | triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s}
  source_point : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map relative.source x : Fin triangulation.numVertices → ℝ) ∈
      triangulation.complex.stdRealization),
    triangulation.toHomeomorph ⟨_, hy⟩ =
      Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩))
  target_point : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map relative.target x : Fin triangulation.numVertices → ℝ) ∈
      triangulation.complex.stdRealization),
    triangulation.toHomeomorph ⟨_, hy⟩ =
      Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩))

namespace CobordismTriangulation

universe w v u

open CategoryTheory MonoidalCategory TensorCat

variable {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T') [Fintype ι]

/-- The state sum of a cobordism with corners as an extended 3-manifold with tubes, read as a map
between the state spaces of its two surfaces with the colours `Y` of the discs.  The decomposition
is the triangulation of the collapsed cobordism with a collar over the target: a prism over every
triangle and, over every disc, a cylinder, which is the tube of that circle and one 3-cell, with
its bottom disc closing the circle of the triangulation and its top disc in the target.  The
source needs no collar of its own, as a second one would cut every tube in two cells.  The
contraction splits at the middle surface, so the state sum is the map of the triangulation
followed by the operator of the cylinder over the target; a middle vertex or edge is inner.  On
the image of the operator of the source it is the map of the theory.

See more: kirillov-balsam-turaev-viro-extended-tqft p.30
Convention: the decomposition is the triangulation outside the tubes, sides collapsed onto the circles, plus a collar over the target whose cylinders over the discs are the tubes, one cell each; its state sum is this composite, the collar giving the cylinder operator; `dim C ≠ 0` in characteristic zero. -/
noncomputable def value (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    T.closure.space k Y →ₗ[k] T'.closure.space k Y :=
  T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D

end CobordismTriangulation

end TuraevViro
