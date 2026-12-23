/-
Tests for locally planar surfaces.
-/
import Canon.Surface.LocallyPlanar
import Canon.Lemmas.Checks.Surface.LocallyPlanarSurfaces
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.FurtherNotions.LocallyPlanar.Surfaces

/-!
# Tests for locally planar surfaces

* The condition in the closed surface, as Moon and Wong state it (p. 12): a triangulation with its
  vertices at the punctures and without cycles of one or two edges.  In the wider sense (p. 3) only
  cycles of one edge are excluded, which excludes self-folded triangles too.
* The tetrahedron without its corners, a sphere with four punctures, is locally planar, and so is
  the torus with seven punctures.
* The torus with three punctures is locally planar in the wider sense only.
* The plane without two points, a sphere with three punctures, is not, by the exception, nor is any
  surface with at most two punctures.
* Spheres are locally planar from four punctures on, tori from seven and in the wider sense from
  three on.  In general every surface becomes locally planar when enough points are removed.
-/

namespace Surface.LocallyPlanarSanity

open Set Topology Checks.LocallyPlanar FurtherNotions.LocallyPlanar

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The ends of an edge are the images of the two ends of any of its sides, when the triangulation
is given by closed triangles in the closed surface. -/
theorem ends_side (h : IsPuncturedSurface ι g n) {F E : Type}
    (T : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E) :
    ∃ T' : IdealTriangulation S F E, T'.side = T.side ∧
      ∀ f k, T'.ends ι (T.side f k) =
        {T.faceMap f (triangleCorner k), T.faceMap f (triangleCorner (k + 1))} := by
  have := h.1.t2Space
  let e : S ≃ₜ ↥((range ι)ᶜᶜ) :=
    h.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  refine ⟨T.toIdealTriangulation.congr e.symm, rfl, closure_edgeSet_inter _ T.continuous_faceMap
    (fun f x => ?_) fun f k => ?_⟩
  · exact (congrArg Subtype.val (e.apply_symm_apply (T.toIdealTriangulation.faceMap f x))).symm
  · exact (T.faceMap_mem_iff f _).2 ⟨k, Pi.single_eq_same k 1⟩

/-- **The definition in the closed surface** (p. 12): it has a triangulation whose vertices are the
punctures, in which no edge joins a vertex to itself and no two edges join the same two vertices. -/
theorem isLocallyPlanar_iff_exists_triangulation (h : IsPuncturedSurface ι g n) :
    IsLocallyPlanar ι ↔ ¬ (g = 0 ∧ n = 3) ∧
      ∃ (F E : Type) (T : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E),
        (∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1))) ∧
        ∀ f k f' k',
          ({T.faceMap f (triangleCorner k), T.faceMap f (triangleCorner (k + 1))} : Set Sbar) =
            {T.faceMap f' (triangleCorner k'), T.faceMap f' (triangleCorner (k' + 1))} →
          T.side f k = T.side f' k' := by
  constructor
  · rintro ⟨⟨g', n', h', hne⟩, F, E, T, h1, h2⟩
    obtain ⟨T', hs, hc⟩ := exists_closedTriangles h T
    refine ⟨fun hgn => hne ⟨(h'.1.genus_unique h.1).trans hgn.1,
      (h'.2.2.2.symm.trans h.2.2.2).trans hgn.2⟩, F, E, T', corner_ne_corner_add_one hc h1,
      fun f k f' k' he => ?_⟩
    rw [hs]
    exact h2 ((hc f k).trans (he.trans (hc f' k').symm))
  · rintro ⟨hne, F, E, T, h1, h2⟩
    obtain ⟨T', hs, hT'⟩ := ends_side h T
    exact isLocallyPlanar_of_corners h hne T' (fun f k => hs ▸ hT' f k) h1 fun f k f' k' he =>
      hs ▸ h2 f k f' k' he

/-- **The wider sense in the closed surface** (p. 3): it has a triangulation whose vertices are the
punctures, in which no edge joins a vertex to itself. -/
theorem isWeaklyLocallyPlanar_iff_exists_triangulation (h : IsPuncturedSurface ι g n) :
    IsWeaklyLocallyPlanar ι ↔ ¬ (g = 0 ∧ n = 3) ∧
      ∃ (F E : Type) (T : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E),
        ∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1)) := by
  constructor
  · rintro ⟨⟨g', n', h', hne⟩, F, E, T, -, h1⟩
    obtain ⟨T', -, hc⟩ := exists_closedTriangles h T
    exact ⟨fun hgn => hne ⟨(h'.1.genus_unique h.1).trans hgn.1,
      (h'.2.2.2.symm.trans h.2.2.2).trans hgn.2⟩, F, E, T', corner_ne_corner_add_one hc h1⟩
  · rintro ⟨hne, F, E, T, h1⟩
    obtain ⟨T', hs, hT'⟩ := ends_side h T
    exact isWeaklyLocallyPlanar_of_corners h hne T' (fun f k => hs ▸ hT' f k) h1

/-- **Locally planar surfaces have no self-folded triangles** (p. 13), so they are locally planar in
the wider sense. -/
theorem isLocallyPlanar_isWeaklyLocallyPlanar (hι : IsLocallyPlanar ι) : IsWeaklyLocallyPlanar ι :=
  isWeaklyLocallyPlanar hι

/-- **The triangles at a puncture** (p. 13): a locally planar surface has a triangulation without
self-folded triangles in which at least three triangles meet at every puncture. -/
theorem exists_three_le_ncard_star (hι : IsLocallyPlanar ι) :
    ∃ (F E : Type) (T : IdealTriangulation S F E), (∀ f, Function.Injective (T.side f)) ∧
      ∀ v ∉ range ι, 3 ≤ {f | ∃ k, v ∈ T.ends ι (T.side f k)}.ncard := by
  obtain ⟨⟨g, n, h, hgn⟩, F, E, T, h1, h2⟩ := hι
  obtain ⟨T', hs, hc⟩ := exists_closedTriangles h T
  exact ⟨F, E, T, hs ▸ side_injective (corner_ne_corner_add_one hc h1), fun v hv =>
    three_le_ncard_star h hgn T h1 h2 hv⟩

/-! ### Examples -/

/-- **Example**: the sphere with four punctures, as the tetrahedron without its corners. -/
theorem isLocallyPlanar_tetrahedron : IsLocallyPlanar tetrahedron :=
  TetrahedralSphere.isLocallyPlanar_val

/-- **Example of genus one**: the torus with seven punctures, in which any two punctures are joined
by one edge of a triangulation. -/
theorem isLocallyPlanar_sevenPuncturedTorus : IsLocallyPlanar (multiPuncturedTorus 7) :=
  isLocallyPlanar_torus (isPuncturedSurface_multiPuncturedTorus 7) le_rfl

/-- **Example in the wider sense**: the torus with three punctures has a triangulation in which each
of the nine edges has two ends. -/
theorem isWeaklyLocallyPlanar_thricePuncturedTorus :
    IsWeaklyLocallyPlanar (multiPuncturedTorus 3) :=
  isWeaklyLocallyPlanar_torus (isPuncturedSurface_multiPuncturedTorus 3) le_rfl

/-! ### Failures -/

/-- **Cycles of two edges are excluded**: the torus with three punctures is not locally planar, as
there are only three pairs of punctures for the nine edges. -/
theorem not_isLocallyPlanar_thricePuncturedTorus : ¬ IsLocallyPlanar (multiPuncturedTorus 3) := by
  rw [isLocallyPlanar_torus_iff (isPuncturedSurface_multiPuncturedTorus 3)]
  norm_num

/-- **The exception**: the sphere with three punctures, although its three edges join the three
punctures in pairs. -/
theorem not_isLocallyPlanar_twicePuncturedPlane :
    ¬ IsLocallyPlanar Surface.TwicePuncturedPlane.toSphere :=
  not_isLocallyPlanar_of_three Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere

/-- **The exception in the wider sense**. -/
theorem not_isWeaklyLocallyPlanar_twicePuncturedPlane :
    ¬ IsWeaklyLocallyPlanar Surface.TwicePuncturedPlane.toSphere := fun h =>
  absurd ((isWeaklyLocallyPlanar_sphere_iff
    Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere).1 h) (by norm_num)

/-- **Self-folded edges are excluded**: the torus with one puncture is not locally planar in either
sense, although the sides of its two triangles are distinct edges. -/
theorem not_isWeaklyLocallyPlanar_oncePuncturedTorus :
    ¬ IsWeaklyLocallyPlanar (multiPuncturedTorus 1) := fun h =>
  absurd (three_le (isPuncturedSurface_multiPuncturedTorus 1) h) (by norm_num)

/-- **Surfaces with one or two punctures are not locally planar** (p. 13), nor are closed surfaces,
and neither are they in the wider sense. -/
theorem not_isWeaklyLocallyPlanar_of_le_two (h : IsPuncturedSurface ι g n) (hn : n ≤ 2) :
    ¬ IsWeaklyLocallyPlanar ι := fun hι =>
  absurd (three_le h hι) (by omega)

/-! ### The number of punctures -/

/-- Spheres are locally planar from four punctures on. -/
theorem isLocallyPlanar_sphere (h : IsPuncturedSurface ι 0 n) : IsLocallyPlanar ι ↔ 4 ≤ n :=
  isLocallyPlanar_sphere_iff h

/-- Tori are locally planar from seven punctures on. -/
theorem isLocallyPlanar_torus (h : IsPuncturedSurface ι 1 n) : IsLocallyPlanar ι ↔ 7 ≤ n :=
  isLocallyPlanar_torus_iff h

/-- In the wider sense spheres are locally planar from four punctures on. -/
theorem isWeaklyLocallyPlanar_sphere (h : IsPuncturedSurface ι 0 n) :
    IsWeaklyLocallyPlanar ι ↔ 4 ≤ n :=
  isWeaklyLocallyPlanar_sphere_iff h

/-- In the wider sense tori are locally planar from three punctures on. -/
theorem isWeaklyLocallyPlanar_torus (h : IsPuncturedSurface ι 1 n) :
    IsWeaklyLocallyPlanar ι ↔ 3 ≤ n :=
  isWeaklyLocallyPlanar_torus_iff h

/-- A locally planar surface of genus `g` has at least `(7 + √(48 g)) / 2` punctures, the number of
vertices that a triangulation without cycles of one or two edges needs. -/
theorem ceil_le_of_isLocallyPlanar (h : IsPuncturedSurface ι g n) (hι : IsLocallyPlanar ι) :
    ⌈(7 + √(48 * g)) / 2⌉₊ ≤ n := by
  have h3 := three_le h (isWeaklyLocallyPlanar hι)
  have h6' := six_mul_add_le h hι
  have h4' : 4 ≤ n := by
    refine lt_of_le_of_ne h3 ?_
    rintro rfl
    obtain rfl : g = 0 := by
      simp [Nat.choose] at h6'
      omega
    exact absurd ((isLocallyPlanar_sphere_iff h).1 hι) (by norm_num)
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h4'
  have h6 : (6 * g + 3 * n : ℝ) ≤ n.choose 2 + 6 := by exact_mod_cast h6'
  rw [Nat.cast_choose_two] at h6
  have h7 : √(48 * g) ≤ 2 * n - 7 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact Nat.ceil_le.2 (by linarith)

/-- **Drilling** (pp. 3 and 13): every punctured surface becomes locally planar when finitely many
more points, among them any given ones, are removed. -/
theorem exists_isLocallyPlanar_compl (h : IsPuncturedSurface ι g n) {M : Set S} (hM : M.Finite) :
    ∃ W : Set S, W.Finite ∧ M ⊆ W ∧ IsLocallyPlanar fun x : ↥Wᶜ => ι x :=
  exists_superset_isLocallyPlanar h hM

end Surface.LocallyPlanarSanity
