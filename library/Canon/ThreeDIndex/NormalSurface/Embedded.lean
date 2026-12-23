/-
Normal surfaces embedded in a triangulated 3-manifold.
-/
import Canon.Lemmas.NormalEfficiency.TetrahedronPart
import Canon.NormalSurface.Gluing
import Canon.ThreeDIndex.NormalSurface
import Canon.TopManifold.Closed

/-!
# Embedded normal surfaces

Let `M` be a 3-manifold with an ideal triangulation `T`, glued from tetrahedra that are truncated at
their vertices.  A normal surface is a subset of `M`: a closed surface that meets every tetrahedron
in triangles, which cut off a vertex, and quadrilaterals, which separate two opposite edges.  Up to
isotopies that preserve every simplex it is determined by the numbers of these discs.

## Main definitions

* `ComparisonTheorems.NormalEfficiency.IsNormalSurface T S`: `S` is a normal surface embedded in `M`.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates T S N`: the numbers of the triangles and
  quadrilaterals of the normal surface `S` form the vector `N`.
* `ComparisonTheorems.NormalEfficiency.IsVertexLinking T S`: the normal surface `S` links an ideal vertex.
* `ComparisonTheorems.NormalEfficiency.IsNormallyIsotopic T S S'`: an isotopy that preserves every simplex
  carries `S` to `S'`.
-/

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The subset `S` of `M` is a **normal surface** embedded in `M`: a closed surface that meets each
tetrahedron in finitely many pairwise disjoint normal triangles and quadrilaterals, none of which
reaches a truncation triangle.  It need not be connected, and it may be empty.

See more: ghrs-1-efficient-triangulations p.8
See more: lackenby-algorithms-3-manifold-theory p.11
Convention: `M` is the compact manifold glued from the truncated tetrahedra, and the surface lies in its interior; the discs are tame, as in `NormalSurface.IsNormalDisc`. -/
def IsNormalSurface (S : Set M) : Prop :=
  TopManifold.IsClosedManifold 2 S ∧ ∀ t, NormalSurface.IsNormalPieces (tetrahedronPart T t S) ∧
    ∀ x ∈ tetrahedronPart T t S, ∀ a, T.ideal t a → (x : Fin 4 → ℝ) a < 2 / 3

/-- The normal surface `S` in `M` has the **normal coordinates** `N`: in each tetrahedron `t` it
consists of `N.tri t a` triangles that cut off the vertex `a`, for each `a`, and of `N.quad t j`
quadrilaterals that separate the vertices `0` and `j + 1` from the other two, for each `j`.

See more: ghrs-1-efficient-triangulations p.8 -/
def HasCoordinates (S : Set M) (N : T.NormalSurface) : Prop :=
  IsNormalSurface T S ∧ ∀ t,
    ∃ D : (Σ a, Fin (N.tri t a)) ⊕ (Σ j, Fin (N.quad t j)) → Set (stdSimplex ℝ (Fin 4)),
      (∀ a i, NormalSurface.IsDiscSeparating {a} (D (.inl ⟨a, i⟩))) ∧
        (∀ j i, NormalSurface.IsDiscSeparating {0, j.succ} (D (.inr ⟨j, i⟩))) ∧
          Pairwise (fun p q => Disjoint (D p) (D q)) ∧ tetrahedronPart T t S = ⋃ p, D p

/-- The normal surface `S` in `M` is **vertex-linking**: it consists of one normal triangle at each
corner of a tetrahedron that lies at a certain ideal vertex, and of nothing else.

See more: schleimer-sphere-recognition-lies p.8
See more: ghrs-1-efficient-triangulations p.8
Convention: this is the boundary of a small neighbourhood of an ideal vertex, up to normal isotopy; all vertices of the triangulations in question are ideal. -/
def IsVertexLinking (S : Set M) : Prop :=
  IsNormalSurface T S ∧ ∃ h : T.Cusp, ∀ t, ∃ D : Fin 4 → Set (stdSimplex ℝ (Fin 4)),
    (∀ a, T.cuspAt t a = h → NormalSurface.IsDiscSeparating {a} (D a)) ∧
      (∀ a, T.cuspAt t a ≠ h → D a = ∅) ∧ Pairwise (fun a b => Disjoint (D a) (D b)) ∧
        tetrahedronPart T t S = ⋃ a, D a

/-- The image in `M` of the face of the truncated tetrahedron `t` spanned by the vertices in `F`. -/
def simplexSet (t : T.Tet) (F : Finset (Fin 4)) : Set M :=
  {p | ∃ x ∈ tetrahedronPart T t {p}, ∀ i ∉ F, (x : Fin 4 → ℝ) i = 0}

/-- The subsets `S` and `S'` of `M`, such as two normal surfaces, are **normally isotopic**: an
isotopy of `M` that preserves each simplex of the triangulation throughout starts at the identity
and carries `S` to `S'`.

See more: lackenby-algorithms-3-manifold-theory p.11
Convention: an isotopy is a continuous family of self-homeomorphisms; the simplices are truncated at the ideal vertices, and each of them is mapped onto itself. -/
def IsNormallyIsotopic (S S' : Set M) : Prop :=
  ∃ H : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => H p.1 p.2) ∧
    (∀ p, H 0 p = p) ∧ H 1 '' S = S' ∧ ∀ s t F, H s '' simplexSet T t F = simplexSet T t F

end ComparisonTheorems.NormalEfficiency
