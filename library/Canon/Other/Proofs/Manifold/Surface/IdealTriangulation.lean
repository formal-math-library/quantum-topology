import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Ideal triangulations of marked surfaces

An ideal triangulation is a finite indexed family of ideal arcs together with characteristic maps
of the standard triangle, one for each face. Triangulations are compared up to one isotopy of the
surface relative to the marked points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

/-- The vertices `(0, 0)`, `(1, 0)`, `(0, 1)` of the standard triangle, anticlockwise. -/
def stdTriangleVertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- The open side of the standard triangle from vertex `k` to vertex `k + 1`. -/
def stdTriangleSide (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openSegment ℝ (stdTriangleVertex k) (stdTriangleVertex (k + 1))

/-- The closed standard triangle. -/
def stdTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

/-- The open standard triangle. -/
def stdTriangleInterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}

/-- An ideal triangulation of a marked surface: indexed ideal arcs, the edges, and indexed faces,
each given by a continuous map of the standard triangle which is an orientation preserving smooth
embedding of the open triangle and carries each open side bijectively onto an edge. Marked points,
open edges and open faces are pairwise disjoint and cover the surface; a boundary edge is one side
of a face and an interior edge is two, possibly of the same face.



-/
structure IdealTriangulation (S : MarkedSurface) where
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The number of faces. -/
  numFaces : ℕ
  /-- The edges. -/
  edge : Fin numEdges → IdealArc S
  /-- The edge on each side of each face. -/
  side : Fin numFaces → Fin 3 → Fin numEdges
  /-- The characteristic map of each face; only its values on the standard triangle matter. -/
  face : Fin numFaces → EuclideanSpace ℝ (Fin 2) → S.carrier
  face_continuousOn : ∀ f, ContinuousOn (face f) stdTriangle
  face_injOn : ∀ f, InjOn (face f) stdTriangleInterior
  face_contMDiffOn : ∀ f,
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (face f) stdTriangleInterior
  face_positive : ∀ f, ∀ z ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (face f z)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (face f) z (EuclideanSpace.single 0 (1 : ℝ)))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (face f) z (EuclideanSpace.single 1 (1 : ℝ)))
  face_side : ∀ f k, BijOn (face f) (stdTriangleSide k) (edge (side f k)).inner
  notMem_marked : ∀ f, ∀ z ∈ stdTriangleInterior, face f z ∉ S.marked
  edge_disjoint : Pairwise fun i j => Disjoint (edge i).inner (edge j).inner
  face_disjoint : Pairwise fun f g =>
    Disjoint (face f '' stdTriangleInterior) (face g '' stdTriangleInterior)
  edge_face_disjoint : ∀ i f, Disjoint (edge i).inner (face f '' stdTriangleInterior)
  cover : ∀ x, x ∈ S.marked ∨ (∃ i, x ∈ (edge i).inner) ∨
    ∃ f, x ∈ face f '' stdTriangleInterior
  ncard_boundary : ∀ i, (edge i).IsBoundary →
    {p : Fin numFaces × Fin 3 | side p.1 p.2 = i}.ncard = 1
  ncard_interior : ∀ i, (edge i).IsInterior →
    {p : Fin numFaces × Fin 3 | side p.1 p.2 = i}.ncard = 2

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- The gluing data of an ideal triangulation: which edge lies on which side of which face.



-/
def gluing (T : IdealTriangulation S) : TriangleGluing (Fin T.numEdges) (Fin T.numFaces) where
  side := T.side
  ncard_incidences i :=
    (T.edge i).isInterior_or_isBoundary.symm.imp (T.ncard_boundary i) (T.ncard_interior i)

lemma gluing_isBoundaryEdge_iff (T : IdealTriangulation S) (i : Fin T.numEdges) :
    T.gluing.IsBoundaryEdge i ↔ (T.edge i).IsBoundary := by
  refine ⟨fun h => ?_, T.ncard_boundary i⟩
  refine (T.edge i).isInterior_or_isBoundary.resolve_left fun hi => ?_
  have h₂ := T.ncard_interior i hi
  rw [TriangleGluing.IsBoundaryEdge, TriangleGluing.incidences] at h
  exact absurd (h.symm.trans h₂) (by norm_num)

/-- `IsReindexing T T' σ`: up to one isotopy relative to the marked points, `T'` is `T` with its
edges re-indexed by `σ`, the `i`-th edge of `T'` being the `σ i`-th edge of `T`.

-/
def IsReindexing (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges) : Prop :=
  ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
    ∀ i, φ '' (T'.edge i).inner = (T.edge (σ i)).inner

/-- Two indexed ideal triangulations are isotopic: one isotopy relative to the marked points
carries every edge of the first to the edge of the second with the same index.



-/
def IsIsotopic (T T' : IdealTriangulation S) : Prop :=
  ∃ h : T'.numEdges = T.numEdges, IsReindexing T T' (finCongr h)

/-- `IsFlip T T' i`: `T'` is obtained from `T` by the diagonal exchange of its `i`-th edge. Up to
one isotopy all edges other than the `i`-th are the same, and the new `i`-th edge is not isotopic
to the old one.



-/
def IsFlip (T T' : IdealTriangulation S) (i : Fin T.numEdges) : Prop :=
  ∃ h : T.numEdges = T'.numEdges, ¬(T.edge i).IsIsotopic (T'.edge (Fin.cast h i)) ∧
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      ∀ j, j ≠ i → φ '' (T.edge j).inner = (T'.edge (Fin.cast h j)).inner

lemma IsReindexing.refl (T : IdealTriangulation S) : IsReindexing T T (Equiv.refl _) :=
  ⟨Homeomorph.refl _, .refl, fun _ => Set.image_id _⟩

lemma IsReindexing.symm {T T' : IdealTriangulation S} {σ : Fin T'.numEdges ≃ Fin T.numEdges}
    (h : IsReindexing T T' σ) : IsReindexing T' T σ.symm := by
  obtain ⟨φ, hφ, he⟩ := h
  refine ⟨φ.symm, hφ.symm, fun i => ?_⟩
  have := he (σ.symm i)
  rw [σ.apply_symm_apply] at this
  rw [← this]
  exact φ.symm_image_image _

lemma IsReindexing.trans {T T' T'' : IdealTriangulation S}
    {σ : Fin T'.numEdges ≃ Fin T.numEdges} {τ : Fin T''.numEdges ≃ Fin T'.numEdges}
    (h : IsReindexing T T' σ) (h' : IsReindexing T' T'' τ) :
    IsReindexing T T'' (τ.trans σ) := by
  obtain ⟨φ, hφ, he⟩ := h
  obtain ⟨ψ, hψ, he'⟩ := h'
  refine ⟨ψ.trans φ, hψ.trans hφ, fun i => ?_⟩
  rw [Equiv.trans_apply, ← he, ← he']
  exact Set.image_comp φ ψ _

end IdealTriangulation

namespace MarkedSurface

variable (S : MarkedSurface)

/-- A marked surface is triangulable when it has a marked point and an ideal triangulation. The
first condition only excludes the empty surface.

-/
def IsTriangulable : Prop := S.marked.Nonempty ∧ Nonempty (IdealTriangulation S)

/-- An ideal triangle: a disc with three marked points on its boundary and none in the interior.

-/
def IsIdealTriangle : Prop :=
  Nonempty (S.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ S.BoundaryMarked ∧ S.marked.card = 3

end MarkedSurface

end Canon
