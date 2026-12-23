/-
Tests for the characteristic maps of the star subdivision.
-/
import Canon.Published.IdealTriangulation.StarFaceMap
import Canon.Lemmas.Links.IdealTriangulation.StarFaceMap
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Skein.Teichmuller.Bonahon.Triangulation
import Canon.Surface.IdealTriangulation.Witnesses.Triangle

/-!
# Tests for the faces of the star subdivision

* The faces cover the surface without the new vertex, the new ones cover the subdivided face, and
  the interiors of two faces do not meet.
* The new face `k` has the side `k` of the subdivided face as its outer side, and its vertex `2` is
  the new vertex.
* Two faces meet exactly along the sides with equal labels.
* The triangle subdivided at its barycentre.
* The subdivision of triangulations of closed surfaces in the library has the same sides, and the
  characteristic maps make a subdivision in its sense.
-/

namespace Published.IdealTriangulation

namespace StarFaceMapSanity

open Filter Topology Surface

variable {S F E : Type*} [TopologicalSpace S]

/-- Property. Old faces keep their characteristic maps. -/
theorem starFaceMap_inl (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f}) : starFaceMap T f x (.inl g) = T.faceMap g :=
  rfl

/-- Property. The faces cover the surface without the new vertex. -/
theorem iUnion_range_starFaceMap (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) : ⋃ g, Set.range (starFaceMap T f x g) = {T.faceMap f x.1}ᶜ := by
  ext s
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, y, rfl⟩
    exact starFaceMap_ne T f x g y
  · intro hs
    obtain ⟨⟨g, y⟩, h⟩ := (isQuotientMap_starFaceMap T f x).surjective ⟨s, hs⟩
    exact ⟨g, y, congrArg Subtype.val h⟩

/-- Property. The three new faces cover the subdivided face without the new vertex. -/
theorem iUnion_range_starFaceMap_inr (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) :
    ⋃ k, Set.range (starFaceMap T f x (.inr k)) = T.faceSet f \ {T.faceMap f x.1} := by
  ext s
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, y, rfl⟩
    exact ⟨⟨coneMap x k y, rfl⟩, starFaceMap_ne T f x (.inr k) y⟩
  · rintro ⟨⟨y, rfl⟩, hs⟩
    obtain ⟨k, z, rfl⟩ := exists_coneMap_eq_of_ne x (w := y) fun h => hs (h ▸ rfl)
    exact ⟨k, z, rfl⟩

/-- Property. The interior of a face meets no other face. -/
theorem eq_of_starFaceMap_eq (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    {g h : {g // g ≠ f} ⊕ Fin 3} {y z : idealTriangle} (hy : ∀ i, 0 < y.1 i)
    (e : starFaceMap T f x g y = starFaceMap T f x h z) : g = h ∧ y = z := by
  rcases (starFaceMap_eq_starFaceMap_iff T f x ⟨g, y⟩ ⟨h, z⟩).1 e with h | ⟨k, l, -, -, h0, -⟩
  · rw [Sigma.mk.injEq] at h
    exact ⟨h.1, eq_of_heq h.2⟩
  · exact absurd h0 (hy (k + 2)).ne'

/-- Property. The side `0` of the new face `k` is the side `k` of the subdivided face, run in the
same direction. -/
theorem starFaceMap_sideAt (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    starFaceMap T f x (.inr k) ⟨sideAt 0 t, sideAt_mem 0 h0 h1⟩ =
      T.faceMap f ⟨sideAt k t, sideAt_mem k h0 h1⟩ := by
  refine congrArg (T.faceMap f) (idealTriangle_ext_cyclic k ?_ ?_ ?_)
  · rw [coneMap_apply_self]
    simp [sideAt]
  · rw [coneMap_apply_add_one]
    simp [sideAt]
  · rw [coneMap_apply_add_two]
    simp [sideAt]

/-- Property. The vertex `2` of each new face is the new vertex: the points of the face tend to it
as their last coordinate tends to one. -/
theorem tendsto_starFaceMap (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (k : Fin 3) :
    Tendsto (starFaceMap T f x (.inr k)) (comap (fun y => y.1 2) (𝓝 1)) (𝓝 (T.faceMap f x.1)) := by
  refine (T.continuous_faceMap f).continuousAt.tendsto.comp
    (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_))
  have h2 : Tendsto (fun y : idealTriangle => y.1 2) (comap (fun y => y.1 2) (𝓝 1)) (𝓝 1) :=
    tendsto_comap
  have hx : Tendsto (fun y : idealTriangle => y.1 2 * x.1.1 i) (comap (fun y => y.1 2) (𝓝 1))
      (𝓝 (x.1.1 i)) := by
    simpa using h2.mul_const (x.1.1 i)
  have hx' : Tendsto (fun y : idealTriangle => 1 - y.1 2 + y.1 2 * x.1.1 i)
      (comap (fun y => y.1 2) (𝓝 1)) (𝓝 (x.1.1 i)) := by
    simpa using (h2.const_sub 1).add hx
  have hi : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have key := hi i k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx hx' (fun y => ?_) fun y => ?_
  all_goals
    obtain ⟨h0, h1, h2, hs, -⟩ := idealTriangle_facts y
    rcases key with rfl | rfl | rfl
    · simp only [coneMap_apply_self]; linarith
    · simp only [coneMap_apply_add_one]; linarith
    · simp only [coneMap_apply_add_two]; linarith

/-- Value. The cone over the side `0` with the barycentre as its apex sends the barycentre to the
point with coordinates `4/9`, `4/9`, `1/9`. -/
theorem coneMap_barycentre (x : InteriorPoint) (hx : x.1.1 = fun _ => 1 / 3) :
    (coneMap x 0 x.1).1 = ![4 / 9, 4 / 9, 1 / 9] := by
  funext i
  fin_cases i
  · exact (coneMap_apply_self x 0 x.1).trans (by simp [hx]; norm_num)
  · exact (coneMap_apply_add_one x 0 x.1).trans (by simp [hx]; norm_num)
  · exact (coneMap_apply_add_two x 0 x.1).trans (by simp [hx]; norm_num)

/-- Example. In the triangle subdivided at its barycentre, the barycentre of the new face `0` is the
point with coordinates `4/9`, `4/9`, `1/9`. -/
theorem starFaceMap_triangle (x : InteriorPoint) (hx : x.1.1 = fun _ => 1 / 3) :
    (starFaceMap IdealTriangulation.triangle () x (.inr 0) x.1).1 = ![4 / 9, 4 / 9, 1 / 9] :=
  coneMap_barycentre x hx

/-- Property. Two points of the faces have the same image exactly when they are equal or lie on two
sides with the same label, the two sides being run in opposite directions. -/
theorem starFaceMap_eq_iff (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g h : {g // g ≠ f} ⊕ Fin 3) (y z : idealTriangle) :
    starFaceMap T f x g y = starFaceMap T f x h z ↔ (g = h ∧ y = z) ∨
      ∃ k l : Fin 3, (g, k) ≠ (h, l) ∧ starSide T.side f g k = starSide T.side f h l ∧
        y.1 (k + 2) = 0 ∧ z.1 (l + 2) = 0 ∧ z.1 l = y.1 (k + 1) ∧ z.1 (l + 1) = y.1 k := by
  refine (starFaceMap_eq_starFaceMap_iff T f x ⟨g, y⟩ ⟨h, z⟩).trans (or_congr_left ?_)
  rw [Sigma.mk.injEq, heq_iff_eq]

/-- Value. The sides of the three new faces of a triangle with the sides `0`, `1`, `2`. -/
theorem starSide_triangle :
    (fun k i => starSide (fun _ => id) () (.inr k) i) =
      ![![.inl (0 : Fin 3), .inr 2, .inr 1], ![.inl 1, .inr 0, .inr 2], ![.inl 2, .inr 1, .inr 0]] := by
  decide

/-- Property. No face contains both the new edge `j` and the side `j` of the subdivided face, when
the sides of this face lie on three different edges. -/
theorem starSide_opposite {side : F → Fin 3 → E} {f : F} (hf : Function.Injective (side f))
    (g : {g // g ≠ f} ⊕ Fin 3) (i i' j : Fin 3) (hi : starSide side f g i = .inr j) :
    starSide side f g i' ≠ .inl (side f j) := by
  intro hi'
  have h1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have h2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  rcases starSide_eq_inr (p := (g, i)) hi with h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> by_cases h0 : i' = 0
  · subst h0
    exact h1 j (hf (Sum.inl_injective hi'))
  · simp [starSide, h0] at hi'
  · subst h0
    exact h2 j (hf (Sum.inl_injective hi'))
  · simp [starSide, h0] at hi'

/-- Agreement. The sides are those of the subdivided combinatorial triangulation of the library. -/
theorem starSide_eq_subdivide (Δ : CombinatorialTriangulation) (f : Δ.Face) :
    starSide Δ.side f = (Δ.subdivide f).side := by
  funext g i
  rcases g with g | k <;> rfl

/-- The ideal triangle is dense in the closed triangle. -/
theorem denseRange_toSimplex : DenseRange toSimplex := by
  intro z
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords z
  let γ (t : ℝ) (i : Fin 3) : ℝ := (1 - t) * z i + t * (1 / 3)
  have hγ {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : γ t ∈ idealTriangle := by
    have h i : 0 ≤ (1 - t) * z i := mul_nonneg (sub_nonneg.2 ht.2.le) (z.2.1 i)
    have hpos i : 0 < γ t i := add_pos_of_nonneg_of_pos (h i) (by linarith [ht.1])
    have hsum : γ t 0 + γ t 1 + γ t 2 = 1 := by
      simp only [γ]
      linear_combination (1 - t) * hs
    refine mem_idealTriangle_iff.2 ⟨fun i => (hpos i).le, hsum, fun i hi => ?_⟩
    have a0 := hpos 0
    have a1 := hpos 1
    have a2 := hpos 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> linarith
  have hcont : Continuous γ := by
    refine continuous_pi fun i => ?_
    simp only [γ]
    fun_prop
  have h0 : Tendsto γ (𝓝[>] 0) (𝓝 z.1) :=
    (hcont.tendsto' 0 z.1 (by simp [γ]; rfl)).mono_left nhdsWithin_le_nhds
  refine closure_subtype.2 (mem_closure_of_tendsto h0 ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact ⟨toSimplex ⟨γ t, hγ ht⟩, ⟨_, rfl⟩, rfl⟩

/-- The cone over the side `k` of the closed triangle, with the apex `x`. -/
noncomputable def closedCone (x : InteriorPoint) (k : Fin 3) (z : stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  ⟨z 0 • Pi.single k 1 + z 1 • Pi.single (k + 1) 1 + z 2 • x.1.1, by
    obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords z
    refine ⟨fun i => ?_, ?_⟩
    · have hk (j : Fin 3) : 0 ≤ (Pi.single j 1 : Fin 3 → ℝ) i := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      exact add_nonneg (add_nonneg (mul_nonneg h0 (hk _)) (mul_nonneg h1 (hk _)))
        (mul_nonneg h2 (x.2 i).le)
    · have hx := idealTriangle_sum_three x.1.2
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp <;> linear_combination hs + z 2 * hx⟩

/-- The cone over a side of the closed triangle is a continuous map. -/
theorem continuous_closedCone (x : InteriorPoint) (k : Fin 3) : Continuous (closedCone x k) := by
  have h (i : Fin 3) : Continuous fun z : stdSimplex ℝ (Fin 3) => z i :=
    (continuous_apply i).comp continuous_subtype_val
  exact ((((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)).subtype_mk _

/-- The cones over the three sides cover the closed triangle. -/
theorem exists_closedCone_eq (x : InteriorPoint) (w : stdSimplex ℝ (Fin 3)) :
    ∃ k z, closedCone x k z = w := by
  by_cases hw : ∀ i, w.1 i ≠ 1
  · by_cases h : (⟨w.1, w.2, hw⟩ : idealTriangle) = x.1
    · refine ⟨0, ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩, Subtype.ext ?_⟩
      simp [closedCone, ← h]
    · obtain ⟨k, y, hy⟩ := exists_coneMap_eq_of_ne x h
      have h' : (coneMap x k y).1 = w.1 := by rw [hy]
      exact ⟨k, toSimplex y, Subtype.ext h'⟩
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    refine ⟨i, ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, Subtype.ext ?_⟩
    obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords w
    have : w.1 = Pi.single i 1 := by
      funext j
      have hi' : w i = 1 := hi
      show w j = _
      fin_cases i <;> fin_cases j <;> simp at hi' ⊢ <;> linarith
    simp [closedCone, this]

/-- Agreement. Let `R` realise a combinatorial triangulation of the library in a Hausdorff space,
and let `T` triangulate the complement of its vertices by the same maps. A realisation of the
subdivided combinatorial triangulation that is given, away from the vertices, by the characteristic
maps of the star subdivision is a subdivision of `R` in the sense of the library. -/
theorem isSubdivision {X : Type*} [TopologicalSpace X] [T2Space X] {Δ : CombinatorialTriangulation}
    (R : Δ.Realization X) (T : Surface.IdealTriangulation S Δ.Face Δ.Edge) {ι : S → X}
    (hR : ∀ g y, R.toFun ⟨g, toSimplex y⟩ = ι (T.faceMap g y)) {f : Δ.Face} (x : InteriorPoint)
    (R' : (Δ.subdivide f).Realization X)
    (hR' : ∀ g y, R'.toFun ⟨g, toSimplex y⟩ = ι (starFaceMap T f x g y)) : R.IsSubdivision R' := by
  have hold (g : {g // g ≠ f}) (z) : R'.toFun ⟨.inl g, z⟩ = R.toFun ⟨g.1, z⟩ := by
    refine congrFun (denseRange_toSimplex.equalizer (R'.toFun.continuous.comp continuous_sigmaMk)
      (R.toFun.continuous.comp continuous_sigmaMk) (funext fun y => ?_)) z
    exact (hR' (.inl g) y).trans (hR g y).symm
  have hnew (k : Fin 3) (z) : R'.toFun ⟨.inr k, z⟩ = R.toFun ⟨f, closedCone x k z⟩ := by
    refine congrFun (denseRange_toSimplex.equalizer (R'.toFun.continuous.comp continuous_sigmaMk)
      (R.toFun.continuous.comp (continuous_sigmaMk.comp (continuous_closedCone x k)))
      (funext fun y => ?_)) z
    exact (hR' (.inr k) y).trans (hR f (coneMap x k y)).symm
  refine ⟨hold, ?_, fun k t => ?_⟩
  · refine Set.Subset.antisymm (Set.iUnion_subset fun k => ?_) ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨closedCone x k z, (hnew k z).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨k, z, rfl⟩ := exists_closedCone_eq x w
      exact Set.mem_iUnion.2 ⟨k, z, hnew k z⟩
  · rw [hnew]
    congr 2
    refine Subtype.ext ?_
    show (CombinatorialTriangulation.triangleEdge 0 t).1 0 • Pi.single k 1 +
      (CombinatorialTriangulation.triangleEdge 0 t).1 1 • Pi.single (k + 1) 1 +
      (CombinatorialTriangulation.triangleEdge 0 t).1 2 • x.1.1 =
        (1 - (t : ℝ)) • Pi.single k 1 + (t : ℝ) • Pi.single (k + 1) 1
    simp [CombinatorialTriangulation.triangleEdge]

end StarFaceMapSanity

end Published.IdealTriangulation
