/-
Tests for smooth triangulations of a closed surface whose vertices are the punctures.
-/
import Canon.Lemmas.Links2.PuncturedTriangulation.Smooth
import Canon.Lemmas.Surface.IdealTriangulation.SmoothOrientation
import Canon.Published2.ManifoldOrientation.Induced.Sanity
import Canon.Published2.PuncturedTriangulation

/-!
# Tests for smooth triangulations of a punctured surface, on the closed surface

* Criterion: the triangles, off their corners, are smoothly immersed in the closed surface and
  positively oriented.
* Example: the torus `ℝ² / ℤ²` with its standard orientation, triangulated by the two halves of the
  unit square.
* Non-example: the same triangulation with the reversed orientation.
* Properties: a triangulation is smooth for one orientation at most; the dimension is two.
-/

namespace Published2.PuncturedTriangulationSanity

open Module Surface PuncturedTriangulation
open scoped Manifold ContDiff

universe u

section General

variable {F E : Type*} {E' H : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace H Sbar] [IsManifold I ∞ Sbar]
  {P : Set Sbar} {o : Manifold.Orientation I Sbar} {K : PuncturedIdealTriangulation Sbar P F E}

omit [FiniteDimensional ℝ E'] [IsManifold I ∞ Sbar] in
/-- The differential of a map into an open subset is that of the map into the manifold. -/
theorem mfderivWithin_val {U : TopologicalSpace.Opens Sbar} {g : EuclideanSpace ℝ (Fin 2) → U}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planeToTriangle ⁻¹' idealTriangle)
    (hg : ContMDiffWithinAt (𝓡 2) I ∞ g (planeToTriangle ⁻¹' idealTriangle) p) :
    mfderivWithin (𝓡 2) I (fun q => (g q : Sbar)) (planeToTriangle ⁻¹' idealTriangle) p =
      mfderivWithin (𝓡 2) I g (planeToTriangle ⁻¹' idealTriangle) p := by
  have h := mfderiv_comp_mfderivWithin p
    ((contMDiff_subtype_val (n := 1) (I := I) (U := U)).mdifferentiableAt one_ne_zero)
    (hg.mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact h

/-- Criterion. A triangulation of the closed surface is smooth exactly when every triangle, off its
corners, is the image of a plane triangle under a smooth immersion into the closed surface that
preserves orientation. -/
theorem isSmooth_iff : IsSmooth I o K ↔ ∃ h : finrank ℝ E' = 2, ∀ f : F,
    ∃ g : EuclideanSpace ℝ (Fin 2) → Sbar,
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = K.faceMap f (toSimplex ⟨planeToTriangle p, hp⟩)) ∧
      ContMDiffOn (𝓡 2) I ∞ g (planeToTriangle ⁻¹' idealTriangle) ∧
      ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
        (∀ i : Fin 2, b i = mfderivWithin (𝓡 2) I g (planeToTriangle ⁻¹' idealTriangle) p
          (EuclideanSpace.single i (1 : ℝ))) ∧
        (b.reindex (finCongr h.symm)).orientation = o.toFun (g p) := by
  constructor
  · rintro ⟨hd, hf⟩
    refine ⟨hd, fun f => ?_⟩
    obtain ⟨g, hg, hs, hb⟩ := hf f
    refine ⟨fun q => g q, fun p hp => congrArg Subtype.val (hg p hp),
      fun p hp => Manifold.contMDiffWithinAt_opens_iff.1 (hs p hp), fun p hp => ?_⟩
    obtain ⟨b, h1, h2⟩ := hb p hp
    refine ⟨b, fun i => ?_, h2.trans (ManifoldOrientation.InducedSanity.restrict_toFun o _ _)⟩
    rw [mfderivWithin_val hp (hs p hp)]
    exact h1 i
  · rintro ⟨hd, hf⟩
    refine ⟨hd, fun f => ?_⟩
    obtain ⟨g, hg, hs, hb⟩ := hf f
    classical
    let U : TopologicalSpace.Opens Sbar := ⟨Pᶜ, K.isClosed_punctures.isOpen_compl⟩
    have hmem : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, g p ∈ U := fun p hp => by
      rw [hg p hp]
      exact (K.toIdealTriangulation.faceMap f ⟨planeToTriangle p, hp⟩).2
    have hp₀ : planeToTriangle !₂[1 / 3, 1 / 3] ∈ idealTriangle :=
      planeToTriangle_mem_of_pos fun i => by fin_cases i <;> simp [planeToTriangle]; norm_num
    let g' : EuclideanSpace ℝ (Fin 2) → U := fun p =>
      if h : g p ∈ U then ⟨_, h⟩ else ⟨_, hmem _ hp₀⟩
    have hg' : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, (g' p : Sbar) = g p := fun p hp =>
      congrArg Subtype.val (dif_pos (hmem p hp))
    have hs' : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
        ContMDiffWithinAt (𝓡 2) I ∞ g' (planeToTriangle ⁻¹' idealTriangle) p := fun p hp =>
      Manifold.contMDiffWithinAt_opens_iff.2 ((hs p hp).congr hg' (hg' p hp))
    refine ⟨g', fun p hp => Subtype.ext ((hg' p hp).trans (hg p hp)), hs', fun p hp => ?_⟩
    have h3 : mfderivWithin (𝓡 2) I g' (planeToTriangle ⁻¹' idealTriangle) p =
        mfderivWithin (𝓡 2) I g (planeToTriangle ⁻¹' idealTriangle) p :=
      (mfderivWithin_val hp (hs' p hp)).symm.trans (mfderivWithin_congr hg' (hg' p hp))
    have key : ∀ x y : Sbar, x = y →
        (o.toFun x : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) = o.toFun y := by
      rintro x _ rfl
      rfl
    obtain ⟨b, h1, h2⟩ := hb p hp
    refine ⟨b, fun i => ?_, ?_⟩
    · rw [h3]
      exact h1 i
    · exact (h2.trans (key (g p) (g' p) (hg' p hp).symm)).trans
        (ManifoldOrientation.InducedSanity.restrict_toFun o U (g' p)).symm

/-- Property. The closed surface has dimension two. -/
theorem finrank_eq_two (h : IsSmooth I o K) : finrank ℝ E' = 2 :=
  h.1

/-- Property. A triangulation is smooth for one orientation of the punctured surface at most. -/
theorem restrict_eq_of_isSmooth {o' : Manifold.Orientation I Sbar} (h : IsSmooth I o K)
    (h' : IsSmooth I o' K) : ∀ x ∉ P, o.toFun x = o'.toFun x := fun x hx => by
  have e := IdealTriangulation.IsSmooth.orientation_eq h h'
  have e' := congrArg (fun o => o.toFun ⟨x, hx⟩) e
  exact (ManifoldOrientation.InducedSanity.restrict_toFun o _ _).symm.trans
    (e'.trans (ManifoldOrientation.InducedSanity.restrict_toFun o' _ _))

/-- Non-example. A triangulation with at least one triangle that is smooth for an orientation is not
smooth for the reversed orientation. -/
theorem not_isSmooth_neg [Nonempty F] (h : IsSmooth I o K) : ¬ IsSmooth I (-o) K := fun h' =>
  IdealTriangulation.IsSmooth.not_neg h (by
    rw [IsSmooth, ManifoldOrientation.InducedSanity.restrict_neg] at h'
    exact h')

end General

/-- Example. The torus `ℝ² / ℤ²` with its standard orientation is triangulated by the two halves of
the unit square: two triangles and three edges, with the origin as the only vertex. -/
theorem isSmooth_flatTorus : IsSmooth (𝓡 2) (Manifold.FlatTorus.orientation 2)
    Links2.PuncturedTriangulation.flatTorus :=
  Links2.PuncturedTriangulation.isSmooth_flatTorus

end Published2.PuncturedTriangulationSanity
