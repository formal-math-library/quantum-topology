/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron

/-!
# Spines of 3-manifolds and the 2–3 move

A spine of a compact 3-manifold with boundary is a polyhedron in its interior onto which the
manifold collapses; from a closed manifold an open ball is removed first.  Every triangulation has a
dual spine, made of one butterfly in each tetrahedron, and the 2–3 move on spines exchanges the dual
spines of the two triangulations of a bipyramid.

## Main definitions

* `Geometry.SimplicialComplex.IsSpine`: spines of a combinatorial 3-manifold.
* `Geometry.SimplicialComplex.IsSpecialSpine`: special polyhedra PL homeomorphic to a spine.
* `Geometry.SimplicialComplex.IsSpineMoveTwoThree`,
  `Geometry.SimplicialComplex.IsSpineMoveThreeTwo`: the 2–3 and 3–2 moves on special spines.
-/

noncomputable section

open Set

universe u v

namespace Geometry.SimplicialComplex

section Spine

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `P` is a compact polyhedron in `E`: the polyhedron of a finite complex. -/
def IsCompactPolyhedron (P : Set E) : Prop :=
  ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = P

/-- `P` is a compact polyhedron in `X` off `D` whose complement in `X` is an open collar of `D`,
like that of a spine of a 3-manifold `X` with boundary `D`. -/
def IsSpineRelBoundary (X D P : Set E) : Prop :=
  IsCompactPolyhedron P ∧ P ⊆ X \ D ∧ Nonempty (↥(X \ P) ≃ₜ ↥D × ↥(Ico (0 : ℝ) 1))

/-- `P` is a spine of the 3-manifold with nonempty boundary `N`: `P` is in the interior of `N`, and
`N` collapses onto `P`. -/
def IsSpineWithBoundary (N : SimplicialComplex ℝ E) (P : Set E) : Prop :=
  (N.boundary 3).space.Nonempty ∧ P ⊆ N.space \ (N.boundary 3).space ∧
    PolyhedronCollapses N.space P

open scoped Classical in
/-- `P` is a spine of the compact connected 3-manifold `M`.  If `M` has boundary, `P` is a
polyhedron in the interior of `M` onto which `M` collapses.  If `M` is closed, `P` is a spine, in
this sense, of a manifold `N` whose polyhedron is `M` without the interior of a 3-ball `B` in `M`.
The dimension of `P` is not bounded.

Convention: the PL ball `B` and `P` are polyhedra in the normed space of `M`, not abstract PL embeddings; manifolds are finite combinatorial ones; from a closed `M` one open ball is removed (one material vertex), else none; pseudo-manifolds and more material vertices enter as `M^c`.

See more: cmmn-complexity-non-orientable p.3 ; rst-traversing-three-manifold p.17 -/
def IsSpine (M : SimplicialComplex ℝ E) (P : Set E) : Prop :=
  M.IsCombinatorialManifoldWithBoundary 3 ∧ IsConnected M.space ∧
    (IsSpineWithBoundary M P ∨ ((M.boundary 3).space = ∅ ∧ ∃ N B : SimplicialComplex ℝ E,
      B.IsCombinatorialBall 3 ∧ B.space ⊆ M.space ∧ N.IsCombinatorialManifoldWithBoundary 3 ∧
        N.space = M.space \ (B.space \ (B.boundary 3).space) ∧ IsSpineWithBoundary N P))

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `P` is a special spine of `M`: a special polyhedron that is PL homeomorphic to a spine of `M`.
The spine is given by a complex `Q` in the space of `M`; `P` may lie in any space.

Convention: spine is meant as in `IsSpine`: exactly one open ball is removed from a closed `M` and none from one with boundary; several material vertices or a pseudo-manifold are covered by taking `M^c` for `M`; the spine is taken up to PL homeomorphism, apart from its embedding.

See more: rst-traversing-three-manifold p.17 -/
def IsSpecialSpine (M : SimplicialComplex ℝ E) (P : SimplicialComplex ℝ F) : Prop :=
  IsSpecialPolyhedron P.space ∧
    ∃ Q : SimplicialComplex ℝ E, IsSpine M Q.space ∧ Nonempty (PLEquiv P Q)

end Spine

section Move

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is a PL embedding of the compact polyhedron `X` in `F`: it is injective on `X` and
piecewise linear on a finite complex with polyhedron `X`.  Its values off `X` do not matter. -/
def IsPLEmbeddingOn (X : Set E) (f : E → F) : Prop :=
  InjOn f X ∧ ∃ T : SimplicialComplex ℝ E, T.space = X ∧ T.IsPLMap fun x => f x

/-- The butterfly dual to the tetrahedron with corners `v`: the union of the triangles on the
barycentre of the tetrahedron, the barycentre of a face and the midpoint of an edge of that
face. -/
def butterfly (v : Fin 4 → Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  ⋃ (i : Fin 4) (j : Fin 4) (k : Fin 4) (_ : i ≠ j ∧ i ≠ k ∧ j ≠ k),
    convexHull ℝ {(1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3), (1 / 3 : ℝ) • (v i + v j + v k),
      (1 / 2 : ℝ) • (v i + v j)}

/-- Five points spanning a bipyramid: `p` and `q` lie on opposite sides of the triangle `a c d`,
and the segment between them crosses the interior of that triangle. -/
structure Bipyramid where
  /-- A corner of the middle triangle. -/
  a : Fin 3 → ℝ
  /-- A corner of the middle triangle. -/
  c : Fin 3 → ℝ
  /-- A corner of the middle triangle. -/
  d : Fin 3 → ℝ
  /-- The first apex. -/
  p : Fin 3 → ℝ
  /-- The second apex. -/
  q : Fin 3 → ℝ
  /-- The first apex and the middle triangle span a tetrahedron. -/
  affineIndependent : AffineIndependent ℝ ![p, a, c, d]
  /-- The segment of the apices crosses the interior of the middle triangle. -/
  crosses : ∃ t α β γ : ℝ, 0 < t ∧ t < 1 ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    (1 - t) • p + t • q = α • a + β • c + γ • d

namespace Bipyramid

variable (b : Bipyramid)

/-- The solid bipyramid, the convex hull of the five points. -/
def solid : Set (Fin 3 → ℝ) :=
  convexHull ℝ {b.a, b.c, b.d, b.p, b.q}

/-- The dual spine of the triangulation by the two tetrahedra on the middle triangle. -/
def dualTwo : Set (Fin 3 → ℝ) :=
  butterfly ![b.p, b.a, b.c, b.d] ∪ butterfly ![b.q, b.a, b.c, b.d]

/-- The dual spine of the triangulation by the three tetrahedra around the segment of the
apices. -/
def dualThree : Set (Fin 3 → ℝ) :=
  butterfly ![b.p, b.q, b.a, b.c] ∪ butterfly ![b.p, b.q, b.c, b.d] ∪
    butterfly ![b.p, b.q, b.d, b.a]

end Bipyramid

/-- `P'` is `P` with an embedded copy `f '' Q` cut out and a copy of `Q'` glued in along the part
of `Q'` on `∂B`: `f` is a PL embedding of `Q` in `P` whose image without the part on `∂B` is open
in `P`, and `P'` is covered by PL embedded copies of `Q'` and of what is left of `P`, meeting only
along the part of `Q'` on `∂B`, where they are identified by `f`. -/
def IsSpineExchange (B Q Q' : Set (Fin 3 → ℝ)) (P : SimplicialComplex ℝ E)
    (P' : SimplicialComplex ℝ F) : Prop :=
  ∃ (f : (Fin 3 → ℝ) → E) (g : (Fin 3 → ℝ) → F) (h : E → F),
    IsPLEmbeddingOn Q f ∧ f '' Q ⊆ P.space ∧
    IsOpen ((↑) ⁻¹' (f '' (Q \ frontier B)) : Set P.space) ∧
    IsPLEmbeddingOn Q' g ∧ IsPLEmbeddingOn (P.space \ f '' (Q \ frontier B)) h ∧
    g '' Q' ∪ h '' (P.space \ f '' (Q \ frontier B)) = P'.space ∧
    g '' Q' ∩ h '' (P.space \ f '' (Q \ frontier B)) = g '' (Q' ∩ frontier B) ∧
    ∀ x ∈ Q' ∩ frontier B, g x = h (f x)

/-- `P'` is obtained from `P` by a 2–3 move: for some bipyramid `B`, a piece of `P` that is a copy
of the dual spine of the triangulation of `B` by two tetrahedra is cut out, and the dual spine of
the triangulation by three tetrahedra is glued in along their common part on `∂B`.

Convention: `P'` is any polyhedron PL homeomorphic to the glued space, given by the PL embedded pieces that cover it and meet along the glued part.

See more: rst-traversing-three-manifold p.18 -/
def IsSpineMoveTwoThree (P : SimplicialComplex ℝ E) (P' : SimplicialComplex ℝ F) : Prop :=
  ∃ b : Bipyramid, IsSpineExchange b.solid b.dualTwo b.dualThree P P'

/-- `P'` is obtained from `P` by a 3–2 move: the move of `IsSpineMoveTwoThree` with the two
triangulations of the bipyramid interchanged.

See more: rst-traversing-three-manifold p.18 -/
def IsSpineMoveThreeTwo (P : SimplicialComplex ℝ E) (P' : SimplicialComplex ℝ F) : Prop :=
  ∃ b : Bipyramid, IsSpineExchange b.solid b.dualThree b.dualTwo P P'

end Move

end Geometry.SimplicialComplex
