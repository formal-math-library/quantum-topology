/-
Ideal triangulations subordinate to the Epstein–Penner decomposition.
-/
import Canon.Geometry.RegularTriangulation
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Hyperbolic.IdealVertex
import Canon.KnotResurgence.CuspLoop
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Triangulations subordinate to the canonical decomposition

An ideal triangulation of a hyperbolic manifold lifts to hyperbolic space, and every lifted
tetrahedron has four ideal vertices.  It is subordinate to the canonical decomposition when the
tetrahedra with these vertices give each cell a regular triangulation and fill the rest with
layered flat tetrahedra, which bridge the two triangulations of each 2-cell.

## Main definitions

* `TuraevViro.GluedTetrahedra.Lift`: lifts of the tetrahedra.
* `TuraevViro.GluedTetrahedra.IsLayered`: layered triangulations of polygonal pillows.
* `TuraevViro.GluedTetrahedra.IsSubordinate`: the class `X^EP` of triangulations.
-/

noncomputable section

open scoped Manifold Topology
open Hyperbolic

namespace TuraevViro.GluedTetrahedra

/-- The tetrahedron less its corners, those with a barycentric coordinate at least `2 / 3`, at all
four vertices. -/
def puncturedTetrahedron : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : GluedTetrahedra M) (S : CompleteStructure ↥((𝓡∂ 3).interior M))

/-- A **lift to hyperbolic space** of a tetrahedron of `T` with its corners cut off at all four
vertices; if the four vertices are ideal this is the truncated tetrahedron less its truncation
triangles.

See more: ghrs-1-efficient-triangulations p.34
Convention: a lift through the covering map of the hyperbolic structure; the map need not be straight. -/
structure Lift where
  /-- The tetrahedron. -/
  tet : T.Tet
  /-- The lift. -/
  map : C(puncturedTetrahedron, UpperHalfSpace)
  /-- The lift lies over the tetrahedron. -/
  proj_map : ∀ x, (S.proj (map x) : M) =
    T.homeo (Quot.mk _ ⟨tet, ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩⟩)

variable {T S}

namespace Lift

/-- The lifts `L` and `L'` are glued along the side of `L` opposite to `b`: `L'` lies over the
neighbour across that side and agrees there with `L`. -/
def IsGlued (L : T.Lift S) (b : Fin 4) (L' : T.Lift S) : Prop :=
  L'.tet = (T.neighbourSide L.tet b).1 ∧
    ∀ x y : puncturedTetrahedron, x.1 b = 0 → y.1 = x.1 ∘ (T.gluingPerm L.tet b).symm →
      L'.map y = L.map x

/-- `v` gives the ideal vertices of the lift: near the truncation triangle at `a` the lift tends
to the point `v a` at infinity. -/
def HasIdealVertices (L : T.Lift S) (v : Fin 4 → OnePoint ℂ) : Prop :=
  ∀ a, ∀ y ∈ stdSimplex ℝ (Fin 4), y a = 2 / 3 →
    Filter.Tendsto L.map (Filter.comap Subtype.val (𝓝 y)) (idealNhds (v a))

end Lift

variable (v : T.Lift S → Fin 4 → OnePoint ℂ)

/-- The lift is a positively oriented tetrahedron with vertices in `P`. -/
def IsSolidIn (P : Set (OnePoint ℂ)) (L : T.Lift S) : Prop :=
  Set.range (v L) ⊆ P ∧ IsPositiveTetrahedron (v L)

/-- The sides of the solid tetrahedra in `P` with all three vertices in `P'`. -/
def sidesAlong (P P' : Set (OnePoint ℂ)) : Set (T.Lift S × Fin 4) :=
  {s | IsSolidIn v P s.1 ∧ ∀ a, a ≠ s.2 → v s.1 a ∈ P'}

/-- The three vertices of a side, given by a lift and the index opposite to it. -/
def sideVertices (s : T.Lift S × Fin 4) : Set (OnePoint ℂ) :=
  v s.1 '' {a | a ≠ s.2}

/-- The sides `X` triangulate the polygon with vertices `F`: each has three of these as its
vertices, no two the same three, and in the Klein model their triangles cover the polygon and any
two meet only in the common face. -/
def IsPolygonTriangulation (F : Set (OnePoint ℂ)) (X : Set (T.Lift S × Fin 4)) : Prop :=
  3 ≤ F.ncard ∧ Set.InjOn (sideVertices v) X ∧
    (∀ s ∈ X, sideVertices v s ⊆ F ∧ (sideVertices v s).ncard = 3) ∧
    ⋃ s ∈ X, convexHull ℝ (kleinPoint '' sideVertices v s) = convexHull ℝ (kleinPoint '' F) ∧
    ∀ s ∈ X, ∀ s' ∈ X,
      convexHull ℝ (kleinPoint '' sideVertices v s) ∩
          convexHull ℝ (kleinPoint '' sideVertices v s') ⊆
        convexHull ℝ (kleinPoint '' (sideVertices v s ∩ sideVertices v s'))

/-- The side `s` is glued to the side `s'`: the lift of `s'` is the neighbour across `s`, meets it
in `s'`, and the two sides have the same vertices. -/
def IsGluedSide (s s' : T.Lift S × Fin 4) : Prop :=
  s.1.IsGlued s.2 s'.1 ∧ (T.neighbourSide s.1.tet s.2).2 = s'.2 ∧
    sideVertices v s = sideVertices v s'

/-- **Layered triangulations of a polygonal pillow**, bridging between the triangulations `X` and
`Y` of its two faces, copies of the polygon with vertices `F`: starting from `X`, the tetrahedra of
the list are glued on one after another, each by two of its sides onto two triangles of the
triangulation reached so far, and its other two sides with the rest of the triangles give the
next triangulation of the polygon; the last one is glued to `Y`, triangle by triangle.  The
condition of use, not part of the definition, is that no tetrahedron of the list carries a triangle
of `X`; it holds when those carrying them have a vertex off the polygon, as in a bridge, and then no
tetrahedron comes twice.

See more: ghrs-1-efficient-triangulations p.32
Convention: the pillow is taken in the universal cover with ideal vertices `v`, so both faces lie on one polygon; a triangle is a side of a lift, those of `X` and `Y` to be taken on the tetrahedra outside the pillow. The triangle has just the empty layering, its two faces being glued directly. -/
inductive IsLayered (F : Set (OnePoint ℂ)) :
    Set (T.Lift S × Fin 4) → List (T.Lift S) → Set (T.Lift S × Fin 4) → Prop
  /-- The triangulation reached is that of the other face, and is glued to it. -/
  | nil {X Y : Set (T.Lift S × Fin 4)} :
      IsPolygonTriangulation v F X → IsPolygonTriangulation v F Y →
      (∀ s ∈ X, ∃ s' ∈ Y, IsGluedSide v s s') → IsLayered F X [] Y
  /-- The tetrahedron `L` performs a diagonal flip: its sides opposite to `a` and `a'` are glued
  to the triangles `s` and `s'`, its two others replace them. -/
  | cons {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S} {l : List (T.Lift S)}
      {s s' : T.Lift S × Fin 4} {a a' : Fin 4} :
      IsPolygonTriangulation v F X → s ∈ X → s' ∈ X → a ≠ a' →
      IsGluedSide v s (L, a) → IsGluedSide v s' (L, a') →
      IsLayered F ((X \ {s, s'}) ∪ {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'}) l Y →
      IsLayered F X (L :: l) Y

/-- The list of lifts bridges the 2-cell between the cells `P` and `P'`: it is a layered
triangulation between the sides of the solid tetrahedra of `P` and those of `P'`. -/
def IsBridge (P P' : Set (OnePoint ℂ)) (l : List (T.Lift S)) : Prop :=
  IsLayered v (P ∩ P') (sidesAlong v P P') l (sidesAlong v P' P)

/-- The solid lifts in `P` form a regular triangulation of the cell with vertices `P`, each
simplex given by one lift. -/
def IsTriangulatedCell (P : Set (OnePoint ℂ)) : Prop :=
  Geometry.IsRegularTriangulation (kleinPoint '' P)
      {R | ∃ L, IsSolidIn v P L ∧ R = kleinPoint '' Set.range (v L)} ∧
    Set.InjOn (fun L => Set.range (v L)) {L | IsSolidIn v P L}

/-- The lifts fill the cells `C`: they triangulate each cell, bridge every 2-cell, with at least
three vertices, between the two cells at it, and each lift is solid in a cell or belongs to such a
bridge. -/
def IsFilled (C : Set (Set (OnePoint ℂ))) : Prop :=
  (∀ P ∈ C, IsTriangulatedCell v P) ∧
    (∀ P ∈ C, ∀ P' ∈ C, P ≠ P' → 3 ≤ (P ∩ P').ncard → ∃ l, IsBridge v P P' l) ∧
      ∀ L, (∃ P ∈ C, IsSolidIn v P L) ∨
        ∃ P ∈ C, ∃ P' ∈ C, P ≠ P' ∧ 3 ≤ (P ∩ P').ncard ∧ ∃ l, IsBridge v P P' l ∧ L ∈ l

variable (T S)

/-- The triangulation `T` is **subordinate to the Epstein–Penner decomposition** for cusp
neighbourhoods of equal volume, that is, it lies in `X^EP`.  For the ideal vertices `v` of the
lifts of its tetrahedra, the solid tetrahedra in each cell form a regular triangulation of the
cell, each given by one lift; every 2-cell, with at least three vertices, is bridged between the
two cells at it; and every lifted tetrahedron is solid in a cell or belongs to such a bridge.
That every cusped hyperbolic manifold has such a triangulation is part of the theorem of
topological invariance of the 3D index, not of the definition.

See more: ghrs-1-efficient-triangulations p.35
Convention: `T` is oriented as the hyperbolic structure is; it is compared with the decomposition through the ideal vertices of its lifts, so up to straightening; a bridge may be empty and may be non-empty where the two triangulations agree, as in the source. -/
def IsSubordinate : Prop :=
  T.IsOrientedIdeal ∧ ∃ (k : ℕ) (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : T.Lift S → Fin 4 → OnePoint ℂ),
    S.IsEqualVolumeSystem g ∧ (∀ L : T.Lift S, L.HasIdealVertices (v L)) ∧
      IsFilled v {P | S.IsCanonicalCell g P}

end TuraevViro.GluedTetrahedra

end
