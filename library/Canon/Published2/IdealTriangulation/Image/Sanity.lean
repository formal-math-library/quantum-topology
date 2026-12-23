/-
Tests for the image of an ideal triangulation under a homeomorphism.
-/
import Canon.Lemmas.Hyperbolic.PleatedSurface
import Canon.Published2.IdealTriangulation.Image

/-!
# Tests for the image of an ideal triangulation

* The faces and the edges of the image are the images of the faces and of the edges, and the sides
  of every face have the same labels.
* Homeomorphisms act: the identity fixes every triangulation, and the image of the image is the
  image under the composite.
* The reflection of the ideal triangle in a median exchanges two of its sides and fixes the third.
-/

namespace Published2.IdealTriangulation.ImageSanity

open Surface

variable {S S' S'' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace S'']
  {F E : Type*} (T : Surface.IdealTriangulation S F E)

/-- The characteristic maps of the image. -/
theorem faceMap_image (φ : S ≃ₜ S') (f : F) (x : idealTriangle) :
    (image φ T).faceMap f x = φ (T.faceMap f x) :=
  rfl

/-- The sides of the faces keep their labels. -/
theorem side_image (φ : S ≃ₜ S') (f : F) (k : Fin 3) : (image φ T).side f k = T.side f k :=
  rfl

/-- The edges of `φ(T)` are the images of the edges of `T`. -/
theorem edgeSet_image (φ : S ≃ₜ S') (e : E) : (image φ T).edgeSet e = φ '' T.edgeSet e :=
  T.congr_edgeSet φ e

/-- The faces of `φ(T)` are the images of the faces of `T`. -/
theorem faceSet_image (φ : S ≃ₜ S') (f : F) : (image φ T).faceSet f = φ '' T.faceSet f := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

/-- The identity fixes every triangulation. -/
theorem image_refl : image (Homeomorph.refl S) T = T :=
  rfl

/-- The image of the image is the image under the composite. -/
theorem image_image (φ : S ≃ₜ S') (ψ : S' ≃ₜ S'') :
    image ψ (image φ T) = image (φ.trans ψ) T :=
  rfl

/-- **The reflection of the ideal triangle** that exchanges the corners `0` and `1`, for the ideal
triangle triangulated by itself.  It carries the side from `1` to `2`, which is the edge `1`, to the
side from `2` to `0`, the edge `2`.  The image of the edge `1` keeps the label `1`, so that the
image is another triangulation, with the same edges. -/
theorem image_mirror (T : Surface.IdealTriangulation idealTriangle Unit (Fin 3))
    (hT : ∀ x, T.faceMap () x = x) (hs : ∀ k, T.side () k = k) :
    (image Surface.IdealTriangulation.mirror T).edgeSet 1 = T.edgeSet 2 ∧
      (image Surface.IdealTriangulation.mirror T).side () 1 = 1 := by
  have h : ∀ e x, x ∈ T.edgeSet e ↔ x.1 (e + 2) = 0 := fun e x =>
    Set.ext_iff.1 (Hyperbolic.Pleated.edgeSet_eq_of_faceMap_eq T hT hs e) x
  refine ⟨?_, hs 1⟩
  rw [edgeSet_image, Homeomorph.image_eq_preimage_symm]
  ext x
  exact (h 1 _).trans (h 2 x).symm

/-- The ideal triangle is triangulated by itself, and its reflection does not fix this
triangulation. -/
theorem exists_image_ne : ∃ T : Surface.IdealTriangulation idealTriangle Unit (Fin 3),
    image Surface.IdealTriangulation.mirror T ≠ T := by
  obtain ⟨T, hT, hs⟩ := Hyperbolic.Pleated.exists_triangulation_idealTriangle
  refine ⟨T, fun h => ?_⟩
  have h1 := (image_mirror T hT hs).1
  rw [h] at h1
  obtain ⟨s, hs⟩ := T.edgeSet_nonempty 2
  exact (T.edgeSet_disjoint (by decide : (2 : Fin 3) ≠ 1)).ne_of_mem hs (h1.ge hs) rfl

end Published2.IdealTriangulation.ImageSanity
