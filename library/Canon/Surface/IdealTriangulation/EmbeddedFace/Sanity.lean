/-
Tests for embedded faces of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.EmbeddedFace
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Surface.IdealTriangulation.IsEmbeddedFace`

* The natural map: the face is the closure of the open face, the image of the interior of its
  triangle (`closure_image_interior`), and on the interior the characteristic map is an
  embedding for every face (`isEmbedding_faceMap_interior`); so the condition is about the
  sides.
* A face is embedded exactly when its three sides lie on three different edges
  (`isEmbeddedFace_iff_injective_side`), that is, when its characteristic map is injective
  (`isEmbeddedFace_iff_injective_faceMap`); a face that is not embedded has two sides glued to
  each other, and two different points of its triangle with the same image
  (`not_isEmbeddedFace_iff`, `exists_ne_of_not_isEmbeddedFace`).
* An embedded face is closed in the surface and homeomorphic to the ideal triangle through its
  characteristic map (`IsEmbeddedFace.isClosedEmbedding`, `IsEmbeddedFace.nonempty_homeomorph`).
* Values: the ideal triangle and the two faces of the once-punctured torus are embedded; the
  two faces of the thrice-punctured sphere glued from two folded triangles are not; in the
  punctured bigon glued from a folded triangle and an ordinary one, the second face is embedded
  and the first is not.
-/

namespace Surface

namespace EmbeddedFaceSanity

open Topology IdealTriangulation

/-! ### The natural map and the criterion -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The image of the natural map is the closure of the open face: the face `T.faceSet f` is the
closure of the image of the interior of the triangle. -/
theorem closure_image_interior (f : F) :
    closure (T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) = T.faceSet f :=
  T.closure_image_setOf_forall_pos f

/-- On the interior of the triangle the characteristic map of every face is an embedding: the
open face is always an embedded open triangle. -/
theorem isEmbedding_faceMap_interior (f : F) :
    IsEmbedding fun x : {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i} => T.faceMap f x :=
  T.isEmbedding_faceMap_interior f

/-- A face is embedded exactly when its three sides lie on three different edges. -/
theorem isEmbeddedFace_iff_injective_side (f : F) :
    T.IsEmbeddedFace f ↔ Function.Injective (T.side f) :=
  T.isEmbedding_faceMap_iff f

/-- A face is embedded exactly when its characteristic map is injective. -/
theorem isEmbeddedFace_iff_injective_faceMap (f : F) :
    T.IsEmbeddedFace f ↔ Function.Injective (T.faceMap f) := by
  rw [isEmbeddedFace_iff_injective_side, T.faceMap_injective_iff]

/-- A face is not embedded exactly when two of its sides lie on the same edge. -/
theorem not_isEmbeddedFace_iff (f : F) :
    ¬T.IsEmbeddedFace f ↔ ∃ k l : Fin 3, k ≠ l ∧ T.side f k = T.side f l := by
  rw [isEmbeddedFace_iff_injective_side, Function.Injective]
  push Not
  exact ⟨fun ⟨k, l, h, hne⟩ => ⟨k, l, hne, h⟩, fun ⟨k, l, hne, h⟩ => ⟨k, l, h, hne⟩⟩

/-- In a face that is not embedded two different points of the triangle have the same image in
the surface. -/
theorem exists_ne_of_not_isEmbeddedFace {f : F} (h : ¬T.IsEmbeddedFace f) :
    ∃ x y : idealTriangle, x ≠ y ∧ T.faceMap f x = T.faceMap f y := by
  rw [isEmbeddedFace_iff_injective_faceMap, Function.Injective] at h
  push Not at h
  obtain ⟨x, y, hxy, hne⟩ := h
  exact ⟨x, y, hne, hxy⟩

/-- The characteristic map of an embedded face is a closed embedding. -/
theorem IsEmbeddedFace.isClosedEmbedding {f : F} (h : T.IsEmbeddedFace f) :
    IsClosedEmbedding (T.faceMap f) :=
  (T.isClosedEmbedding_faceMap_iff f).2 ((isEmbeddedFace_iff_injective_side T f).1 h)

/-- An embedded face, as a subspace of the surface, is homeomorphic to the ideal triangle, by a
homeomorphism that is the characteristic map. -/
theorem IsEmbeddedFace.nonempty_homeomorph {f : F} (h : T.IsEmbeddedFace f) :
    ∃ φ : idealTriangle ≃ₜ T.faceSet f, ∀ x, (φ x : S) = T.faceMap f x :=
  ⟨IsEmbedding.toHomeomorph h, fun _ => rfl⟩

end

/-! ### Values -/

/-- The labelling of the ideal triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The labelling of the thrice-punctured sphere glued from two folded triangles: the sides `0`
and `1` of the face `0` lie on the edge `0`, the sides `0` and `1` of the face `1` on the edge
`1`, and the sides `2` of the two faces on the edge `2`. -/
def foldSide : Fin 2 → Fin 3 → Fin 3 := ![![0, 0, 2], ![1, 1, 2]]

/-- The thrice-punctured sphere, glued from two ideal triangles each folded onto itself along
two of its sides. -/
def foldedSphere : IdealTriangulation (IdealRealization foldSide) (Fin 2) (Fin 3) :=
  ofSide foldSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of a punctured bigon: the face `0` is folded onto itself along its sides `0`
and `1`, on the edge `0`, and its side `2` is glued to the side `0` of the face `1`, on the edge
`1`; the two other sides of the face `1` are the boundary edges `2` and `3`. -/
def bigonSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 0, 1], ![1, 2, 3]]

/-- The punctured bigon, glued from a folded triangle and an ordinary one. -/
def bigon : IdealTriangulation (IdealRealization bigonSide) (Fin 2) (Fin 4) :=
  ofSide bigonSide (by decide) (by unfold SideLeTwo; decide)

/-- The ideal triangle is an embedded face of itself. -/
theorem tri_isEmbeddedFace : tri.IsEmbeddedFace () :=
  (isEmbeddedFace_iff_injective_side tri ()).2 (by
    show Function.Injective (triSide ())
    exact fun _ _ h => h)

/-- The two faces of the once-punctured torus are embedded ideal triangles, although every side
of each is glued to a side of the other. -/
theorem torus_isEmbeddedFace (f : Fin 2) : torus.IsEmbeddedFace f :=
  (isEmbeddedFace_iff_injective_side torus f).2 (by
    show Function.Injective (torusSide f)
    exact fun _ _ h => h)

/-- The two faces of the sphere glued from two folded triangles are not embedded. -/
theorem foldedSphere_not_isEmbeddedFace (f : Fin 2) : ¬foldedSphere.IsEmbeddedFace f := by
  rw [not_isEmbeddedFace_iff]
  refine ⟨0, 1, by decide, ?_⟩
  show foldSide f 0 = foldSide f 1
  revert f
  decide

/-- In the punctured bigon the folded face is not embedded and the other face is. -/
theorem bigon_isEmbeddedFace_iff (f : Fin 2) : bigon.IsEmbeddedFace f ↔ f = 1 := by
  rw [isEmbeddedFace_iff_injective_side]
  show Function.Injective (bigonSide f) ↔ f = 1
  revert f
  decide

end EmbeddedFaceSanity

end Surface
