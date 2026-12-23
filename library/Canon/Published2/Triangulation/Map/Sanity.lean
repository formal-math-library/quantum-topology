/-
Tests for the image of a triangulation under a homeomorphism.
-/
import Canon.Lemmas.EulerStructure.UnitCircleChain
import Canon.Lemmas.Triangulation.SmoothImage
import Canon.Published2.Triangulation.Map

/-!
# Tests for images of triangulations

* The simplices of the image are the images of the simplices, and the complex is the same.
* The image under the identity is the triangulation itself, under a composition it is the image of
  the image, and it is the triangulation itself for no homeomorphism but the identity.
* The image of a `C¹` triangulation under a diffeomorphism is a `C¹` triangulation.
* The rotation of the circle by `r` sends the triangulation with vertices `0`, `1 / 3` and `2 / 3`
  to one whose vertex with number `0` is `r`.
-/

namespace Published2.Triangulation.MapSanity

open scoped Manifold ContDiff
open TriangulationB

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The image of a triangulation has the same complex. -/
theorem complex_map (T : TriangulationB X) (h : X ≃ₜ Y) : (map T h).complex = T.complex :=
  rfl

/-- The simplices of the image of a triangulation are the images of its simplices. -/
theorem simplex_map (T : TriangulationB X) (h : X ≃ₜ Y) (s : Finset (Fin T.numVertices)) :
    (map T h).simplex s = h '' T.simplex s :=
  Set.image_comp h T.toHomeomorph _

/-- The image under a composition is the image of the image. -/
theorem map_map (T : TriangulationB X) (h : X ≃ₜ Y) (k : Y ≃ₜ Z) :
    map (map T h) k = map T (h.trans k) :=
  rfl

/-- The image of a triangulation under a homeomorphism of the space is the triangulation itself
exactly when the homeomorphism is the identity. -/
theorem map_eq_self_iff (T : TriangulationB X) (h : X ≃ₜ X) :
    map T h = T ↔ h = Homeomorph.refl X := by
  constructor
  · intro e
    obtain ⟨n, F, h1, h2, h3, f⟩ := T
    injection e with _ _ e'
    ext x
    have := congrArg (fun g : _ ≃ₜ X => g (f.symm x)) e'
    simpa using this
  · rintro rfl
    rfl

/-- The image of a `C¹` triangulation under a diffeomorphism is a `C¹` triangulation. -/
theorem isOfClass_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I 1 M] [IsManifold J 1 N] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) (f : M ≃ₘ^∞⟮I, J⟯ N) : (map T f.toHomeomorph).IsOfClass J 1 :=
  hT.map_diffeomorph f

/-- The rotation by `r` of the circle, triangulated with vertices `0`, `1 / 3` and `2 / 3`, gives a
triangulation with vertices `r`, `1 / 3 + r` and `2 / 3 + r`. -/
theorem simplex_map_rotation (r : UnitAddCircle) (v : Fin 3) :
    (map UnitAddCircle.triangulation (Homeomorph.addRight r)).simplex ({v} : Finset (Fin 3)) =
      {((v / 3 : ℝ) : UnitAddCircle) + r} := by
  have h0 : UnitAddCircle.triangulation.barycentre {v}
      (UnitAddCircle.triangulation.singleton_mem v) = ((v / 3 : ℝ) : UnitAddCircle) := by
    rw [UnitAddCircle.triangulation_barycentre_singleton]
    fin_cases v
    · simp [UnitAddCircle.vertexAngle]
    · simp [UnitAddCircle.vertexAngle]
    · simp [UnitAddCircle.vertexAngle]
  have h : UnitAddCircle.triangulation.simplex ({v} : Finset (Fin 3)) =
      {((v / 3 : ℝ) : UnitAddCircle)} := by
    rw [← h0, Set.eq_singleton_iff_unique_mem]
    have hc : ∀ z : Fin 3 → ℝ, ∑ i, z i = 1 → (∀ i, i ∉ ({v} : Finset (Fin 3)) → z i = 0) →
        z = Pi.single v 1 := by
      intro z hz hz0
      have hv : ∑ i, z i = z v := Finset.sum_eq_single v
        (fun i _ hi => hz0 i (by simpa using hi)) (fun h => absurd (Finset.mem_univ v) h)
      funext i
      by_cases hi : i = v
      · rw [hi, Pi.single_eq_same, ← hv, hz]
      · rw [Pi.single_eq_of_ne hi]
        exact hz0 i (by simpa using hi)
    refine ⟨⟨_, barycentre_mem_closedFace (Finset.singleton_nonempty v), rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine congrArg UnitAddCircle.triangulation.toHomeomorph (Subtype.ext ?_)
    have h1 : (y : Fin 3 → ℝ) = Pi.single v 1 := hc _ hy.1.2 hy.2
    have hb := barycentre_mem_closedFace (Finset.singleton_nonempty v)
    have h2 := hc _ hb.1.2 hb.2
    exact h1.trans h2.symm
  refine (simplex_map UnitAddCircle.triangulation _ _).trans ?_
  rw [h, Set.image_singleton]
  rfl

end Published2.Triangulation.MapSanity
