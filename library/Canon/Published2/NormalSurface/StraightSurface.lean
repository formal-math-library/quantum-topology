/-
Normal surfaces made of flat triangles.
-/
import Canon.Published2.NormalSurface.Curve
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic

/-!
# Normal surfaces made of flat triangles

In a triangulation with straight tetrahedra a normal surface can be realised as a union of flat
triangles: its triangles are taken flat, and each square is cut along a diagonal into two flat
triangles. The surface is given by its pattern of arcs on the triangles of the triangulation and by
the places of the points on the edges.

## Main definitions

* `IsPlacement P ν p`: `p` places the points of the pattern `P` on straight edges.
* `IsStraightDisc p C D`: `D` is the disc made of flat triangles whose boundary is the curve `C`.
* `IsStraightSurface P ν S`: `S` is the union of such discs, one for each curve of `P`.
-/

namespace Published2.NormalSurface

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- With the vertices at the points `ν a` of a real vector space, `p` places the points of the
pattern `P` on the straight edges, between their ends and in the order that they have in `P`. -/
def IsPlacement (P : Export.ArcPattern K) (ν : V → E) (p : Finset V × ℤ → E) : Prop :=
  ∃ τ : Finset V × ℤ → ℝ,
    (∀ a b i, a < b → ({a, b}, i) ∈ P.points → 0 < τ ({a, b}, i) ∧ τ ({a, b}, i) < 1 ∧
      p ({a, b}, i) = (1 - τ ({a, b}, i)) • ν a + τ ({a, b}, i) • ν b) ∧
    ∀ e i j, (e, i) ∈ P.points → (e, j) ∈ P.points → i < j → τ (e, i) < τ (e, j)

/-- The set `D` is the **elementary normal disc made of flat triangles** whose boundary is the curve
with the set of points `C` on the edges of a tetrahedron, placed by `p`. For three points it is a
flat triangle. For four points it is a square, cut along a diagonal: two corners `b` and `d` on
opposite edges each span a flat triangle with the diagonal between the other two corners.

See more: lackenby-polynomial-reidemeister p.33
See more: lackenby-algorithms-3-manifold-theory p.21
Convention: a square has two such discs, one for each diagonal. -/
def IsStraightDisc (p : Finset V × ℤ → E) (C : Finset (Finset V × ℤ)) (D : Set E) : Prop :=
  C.card = 3 ∧ D = convexHull ℝ (p '' C) ∨
    C.card = 4 ∧ ∃ b ∈ C, ∃ d ∈ C, Disjoint b.1 d.1 ∧
      D = convexHull ℝ (p '' C.erase b) ∪ convexHull ℝ (p '' C.erase d)

/-- The set `S` is a **normal surface made of flat triangles** in the triangulation `K` with
straight tetrahedra, whose vertices are the points `ν a`. It meets the triangles of `K` in the
normal pattern `P`, and in each tetrahedron it is a union of disjoint discs, one for each curve.

See more: lackenby-polynomial-reidemeister p.33
See more: lackenby-algorithms-3-manifold-theory p.21
Convention: the surface is closed or has its boundary on that of `K`; the points `ν a` are meant to span straight tetrahedra that meet in common faces, as the standard basis vectors do. -/
def IsStraightSurface (P : Export.ArcPattern K) (ν : V → E) (S : Set E) : Prop :=
  P.IsNormal ∧ ∃ p, IsPlacement P ν p ∧ ∃ D : Finset V → Finset (Finset V × ℤ) → Set E,
    (∀ t ∈ K, t.card = 4 → (∀ x ∈ P.points, x.1 ⊆ t →
      IsStraightDisc p (curve P t x) (D t (curve P t x))) ∧
        (Set.range (curve P t)).PairwiseDisjoint (D t)) ∧
    S = {q | ∃ t ∈ K, t.card = 4 ∧ ∃ x ∈ P.points, x.1 ⊆ t ∧ q ∈ D t (curve P t x)}

end Published2.NormalSurface
