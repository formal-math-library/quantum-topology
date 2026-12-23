/-
Line fields seen through a linear map that is invertible on the polyhedra.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Transport
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Transport of line fields

Under linear maps that are inverse to each other on two oriented 4-dimensional complexes a line
field of a region goes to one of the image region, with the same indices and the same Möbius
circles.

## Main results

* `HandleCalculus.exists_lineField_image`: the image line field.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Topology Filter

namespace HandleCalculus

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {J : E →L[ℝ] F} {J' : F →L[ℝ] E}
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {ω : W.Orientation 4}
  {ω' : W'.Orientation 4} {X : Set E}

omit [DecidableEq E] in
/-- Adapted charts go to adapted charts. -/
theorem isAdaptedChart_image (hW : W.faces.Finite) (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) (hXW : X ⊆ W.space) {k : ℕ} {C : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} {x : Fin k → ℝ} {g : (Fin 4 → ℝ) → E} {N : Set (Fin k → ℝ)}
    (h : IsAdaptedChart W.space X C f x g N) :
    IsAdaptedChart W'.space (J '' X) C (fun y ↦ J (f y)) x (fun p ↦ J (g p)) N := by
  obtain ⟨hg, hsub, hnhds, h0, hNC, hN, hinj, hplane, hX⟩ := h
  have himg : (fun p ↦ J (g p)) '' Icc (-1) 1 = J '' (g '' Icc (-1) 1) := (image_image J g _).symm
  have hfx : f x ∈ W.space :=
    h0 ▸ hsub (mem_image_of_mem g ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩)
  have hmem : ∀ y ∈ N, f y ∈ W.space := fun y hy ↦ by
    obtain ⟨q, hq, -, hqy⟩ := hplane y hy
    exact hqy ▸ hsub (mem_image_of_mem g hq)
  refine ⟨isPLEmbeddingOn_image hg hJ hsub, ?_, ?_, congrArg J h0, hNC, hN,
    fun y hy z hz e ↦ hinj hy hz (hJ.injOn (hmem y hy) (hmem z hz) e), fun y hy ↦ ?_,
    fun q hq hqX ↦ ?_⟩
  · rw [himg, space_image hW']
    exact image_mono hsub
  · rw [himg, space_image hW']
    exact image_mem_nhdsWithin (isCompact_space_of_finite_faces hW) hJ.injOn hfx hnhds
  · obtain ⟨q, hq, hq0, hqy⟩ := hplane y hy
    exact ⟨q, hq, hq0, congrArg J hqy⟩
  · obtain ⟨z, hz, he⟩ := hqX
    exact hX q hq (hJ.injOn (hXW hz) (hsub (mem_image_of_mem g hq)) he ▸ hz)

omit [DecidableEq E] [DecidableEq F] in
/-- A chart with sheets on both sides of the plane goes to such a chart. -/
theorem isTwoSided_image (hJ : LeftInvOn J' J W.space) (hXW : X ⊆ W.space)
    {g : (Fin 4 → ℝ) → E} (hg : g '' Icc (-1) 1 ⊆ W.space) (h : IsTwoSided X g) :
    IsTwoSided (J '' X) (fun p ↦ J (g p)) := by
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with δ hδ h1
  have key : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → (J (g q) ∈ J '' X ↔ g q ∈ X) := fun q hq ↦ by
    have hqI : q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
      ⟨fun i ↦ (abs_le.1 ((Real.norm_eq_abs _ ▸ norm_le_pi_norm q i).trans (hq.trans h1.2.le))).1,
        fun i ↦ (abs_le.1 ((Real.norm_eq_abs _ ▸ norm_le_pi_norm q i).trans (hq.trans h1.2.le))).2⟩
    exact ⟨fun ⟨z, hz, he⟩ ↦ hJ.injOn (hXW hz) (hg (mem_image_of_mem g hqI)) he ▸ hz,
      fun hz ↦ mem_image_of_mem J hz⟩
  have hset : ∀ P : (Fin 4 → ℝ) → Prop, {q | ‖q‖ ≤ δ ∧ J (g q) ∈ J '' X ∧ P q} =
      {q | ‖q‖ ≤ δ ∧ g q ∈ X ∧ P q} := fun P ↦
    Set.ext fun q ↦ and_congr_right fun hq ↦ and_congr_left fun _ ↦ key q hq
  exact ⟨(hset fun q ↦ 0 < q 2) ▸ hδ.1, (hset fun q ↦ q 2 < 0) ▸ hδ.2⟩

/-- Away from the singular points the pushed-off points near the boundary lie in the manifold. -/
theorem exists_pair_subset {D : Set E} (L : RegionLineField ω X D) :
    ∃ ε > (0 : ℝ), ∀ y ∈ (L.surface.boundary 2).space, ∀ s ∈ Ioc (0 : ℝ) ε,
      ∀ z ∈ L.pair y s, z ∈ W.space := by
  have hsub : (L.surface.boundary 2).space ⊆ L.surface.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact L.surface.convexHull_subset_space hs.1 hxs
  have hcpt : IsCompact (L.surface.boundary 2).space :=
    isCompact_space_of_finite_faces (L.surface_manifold.1.subset fun s hs ↦ hs.1)
  refine hcpt.induction_on
    (p := fun A ↦ ∃ ε > (0 : ℝ), ∀ y ∈ A, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ z ∈ L.pair y s, z ∈ W.space)
    ⟨1, one_pos, fun _ h ↦ h.elim⟩ (fun A B hAB ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun y hy ↦ h y (hAB hy)⟩)
    ?_ ?_
  · rintro A B ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩
    refine ⟨min ε δ, lt_min hε hδ, fun y hy s hs ↦ hy.elim
      (fun hy ↦ h y hy s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun hy ↦ h' y hy s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)⟩
  · intro x hx
    obtain ⟨g, N, ε, a, b, ⟨-, hgW, -, -, -, hN, -, -, -⟩, -, hε, -, -, hpair⟩ :=
      L.isPushOffAt x (hsub hx) fun h ↦ (L.singular_interior h).2 hx
    refine ⟨N, nhdsWithin_mono x hsub hN, ε, hε, fun y hy s hs z hz ↦ ?_⟩
    obtain ⟨ha, hb, he, -⟩ := hpair y hy s hs
    rw [he, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    exacts [hgW (mem_image_of_mem g ha), hgW (mem_image_of_mem g hb)]

/-- **A line field goes to a line field of the image region**, with the same gleam, the same
number of Möbius circles and the same cut-open surface. -/
theorem exists_lineField_image (hW : W.faces.Finite)
    (hW' : W'.faces = Finset.image J '' W.faces) (hJ : LeftInvOn J' J W.space)
    (hω : ∀ u, W.IsOrderedFace u → ω'.toFun (J ∘ u) = ω.toFun u) (hXc : IsCompact X)
    (hXW : X ⊆ W.space) {D : Set E} (hD : D ⊆ X) {X' D' : Set F} (hX' : J '' X = X')
    (hD' : J '' D = D') (L : RegionLineField ω X D) :
    ∃ L' : RegionLineField ω' X' D', L'.gleam = L.gleam ∧ L'.mobiusCount = L.mobiusCount ∧
      (⟨L'.ambientDim, L'.surface⟩ : Σ d, SimplicialComplex ℝ (Fin d → ℝ)) =
        ⟨L.ambientDim, L.surface⟩ := by
  subst hX' hD'
  have hmap : ∀ y ∈ L.surface.space, L.map y ∈ X := fun y hy ↦ by
    by_cases hb : y ∈ (L.surface.boundary 2).space
    · exact (L.map_boundary hb).1
    · exact hD (L.map_interior.mapsTo ⟨hy, hb⟩)
  have hd := discPoints_image hW hW' hJ hXc hXW
  let L' : RegionLineField ω' (J '' X) (J '' D) :=
    { ambientDim := L.ambientDim
      surface := L.surface
      map := fun y ↦ J (L.map y)
      singular := L.singular
      pair := fun y s ↦ Sym2.map J (L.pair y s)
      index := L.index
      surface_manifold := L.surface_manifold
      map_isPL := isPLMap_linear_comp L.map_isPL J
      map_immersive := fun y hy ↦ by
        obtain ⟨N, hN, hinj⟩ := L.map_immersive y hy
        refine ⟨N ∩ L.surface.space, inter_mem hN self_mem_nhdsWithin, fun a ha b hb e ↦ ?_⟩
        exact hinj ha.1 hb.1 (hJ.injOn (hXW (hmap a ha.2)) (hXW (hmap b hb.2)) e)
      map_interior :=
        ((hJ.injOn.mono (hD.trans hXW)).bijOn_image).comp L.map_interior
      map_boundary := fun y hy ↦ by
        obtain ⟨h1, h2⟩ := L.map_boundary hy
        refine ⟨mem_image_of_mem J h1, fun h ↦ h2 ?_⟩
        rw [hd] at h
        obtain ⟨z, hz, he⟩ := h
        exact hJ.injOn (hXW hz.1) (hXW h1) he ▸ hz
      singular_interior := L.singular_interior
      isPushOffAt := fun y hy hns ↦ by
        obtain ⟨g, N, ε, a, b, hchart, htwo, hε, hcont, hzero, hpair⟩ := L.isPushOffAt y hy hns
        have hgW := hchart.2.1
        refine ⟨fun p ↦ J (g p), N, ε, a, b, isAdaptedChart_image hW hW' hJ hXW hchart,
          fun hb ↦ isTwoSided_image hJ hXW hgW (htwo hb), hε, hcont,
          fun z hz ↦ ?_, fun z hz s hs ↦ ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hzero z hz
          exact ⟨h1, h2, congrArg J h3, congrArg J h4⟩
        · obtain ⟨h1, h2, h3, h4, h5, hin, hout⟩ := hpair z hz s hs
          have hoff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∉ X → J (g q) ∉ J '' X :=
            fun q hq hqX ⟨w, hw, he⟩ ↦
              hqX (hJ.injOn (hXW hw) (hgW (mem_image_of_mem g hq)) he ▸ hw)
          exact ⟨h1, h2, by simp only [h3, Sym2.map_mk], h4, h5,
            fun hb ↦ ⟨mem_image_of_mem J (hin hb).1, mem_image_of_mem J (hin hb).2.1,
              (hin hb).2.2⟩,
            fun hb ↦ ⟨hoff _ h1 (hout hb).1, hoff _ h2 (hout hb).2.1, (hout hb).2.2⟩⟩
      hasIndexAt := fun y hy ↦ by
        obtain ⟨g, N, r, hchart, hpos, hr, hS, hball, hev⟩ := L.hasIndexAt y hy
        refine ⟨fun p ↦ J (g p), N, r, isAdaptedChart_image hW hW' hJ hXW hchart,
          isPositiveCube_image hW hW' hJ hω hpos, hr, hS, fun q hq ↦ ?_,
          fun r' hr' ↦ (hev r' hr').mono ?_⟩
        · obtain ⟨z, hz, he⟩ := hball q hq
          exact ⟨z, hz, congrArg J he⟩
        · rintro s ⟨z, a, b, θ, ha, hb, hθ, hturn, h⟩
          refine ⟨z, a, b, θ, ha, hb, hθ, hturn, fun t ht ↦ ?_⟩
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h t ht
          exact ⟨h1, congrArg J h2, h3, h4, by simp only [h5, Sym2.map_mk], h6⟩ }
  refine ⟨L', rfl, ?_, rfl⟩
  obtain ⟨δ, hδ, hin⟩ := exists_pair_subset L
  have hmob : ∀ K ⊆ (L.surface.boundary 2).space, L'.IsMobiusOn K ↔ L.IsMobiusOn K := by
    intro K hK
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨ε, hε, a, ha, hmem⟩
      refine ⟨min ε δ, lt_min hε hδ, fun p ↦ J' (a p), J'.continuous.comp_continuousOn
        (ha.mono (prod_mono subset_rfl (Ioc_subset_Ioc_right (min_le_left _ _)))),
        fun y hy s hs ↦ ?_⟩
      have hm := hmem y hy s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      obtain ⟨z, hz, he⟩ := Sym2.mem_map.1 hm
      simp only
      rw [← he, hJ (hin y (hK hy) s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ z hz)]
      exact hz
    · rintro ⟨ε, hε, a, ha, hmem⟩
      exact ⟨ε, hε, fun p ↦ J (a p), J.continuous.comp_continuousOn ha,
        fun y hy s hs ↦ Sym2.mem_map.2 ⟨a (y, s), hmem y hy s hs, rfl⟩⟩
  show Set.ncard _ = Set.ncard _
  congr 1
  ext K
  refine and_congr_right fun ⟨y, hy, hK⟩ ↦ hmob K ?_
  exact hK ▸ connectedComponentIn_subset _ _

end HandleCalculus
