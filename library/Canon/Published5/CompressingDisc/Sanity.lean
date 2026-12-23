/-
Tests and examples for compressing discs.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Manifold3.WeakReducibility
import Canon.Published5.CompressingDisc

/-!
# Tests for compressing discs

The first tests compare the notion with the loop condition, essential discs and smooth compressing
discs of the library; the others treat tori, cylinders and spheres.
-/

namespace Published5.CompressingDiscSanity

open Set Metric Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {F D : Set M}

/-! ### Links with the notions of the library -/

/-- Link. The compressing discs for the boundary of a 3-manifold are its essential discs. -/
theorem isCompressingDisc_boundary_iff :
    IsCompressingDisc (TopManifold.boundary 3 M) D ↔ Manifold3.IsEssentialDisc D :=
  ⟨fun ⟨d, hd, hr, hF, hb⟩ => ⟨⟨d, hd, hr, hF⟩, hb⟩,
    fun ⟨⟨d, hd, hr, hF⟩, hb⟩ => ⟨d, hd, hr, hF, hb⟩⟩

/-- Link. A surface satisfies the loop condition exactly when it has no compressing disc. -/
theorem isLoopIncompressible_iff :
    Manifold3.IsLoopIncompressible F ↔ ∀ D, ¬ IsCompressingDisc F D := by
  constructor
  · rintro h _ ⟨d, hd, rfl, hF, hb⟩
    apply hb
    rw [← Manifold3.range_boundaryLoop d hd.continuous hF,
      Manifold3.range_boundaryLoop_eq_preimage_image]
    exact h d hd hF
  · intro h d hd hF
    by_contra hb
    refine h (range d) ⟨d, hd, rfl, hF, fun hb' => hb ?_⟩
    rwa [← Manifold3.range_boundaryLoop_eq_preimage_image d hd.continuous hF,
      Manifold3.range_boundaryLoop]

/-- Link. In a smooth 3-manifold a smooth compressing disc is a compressing disc. -/
theorem isCompressingDisc_of_smooth [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : Manifold3.IsCompressingDisc F D) : IsCompressingDisc F D := by
  obtain ⟨⟨f, ⟨U, -, hU, hf⟩, hinj, -, hD, hC⟩, hb⟩ := h
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => f z :=
    (hf.continuousOn.mono hU).domRestrict
  have hi : Function.Injective fun z : closedBall (0 : ℂ) 1 => f z := fun z w hzw =>
    Subtype.ext (hinj z.2 w.2 hzw)
  have hr : range (fun z : closedBall (0 : ℂ) 1 => f z) = D := by
    rw [← hD, image_eq_range]
  refine ⟨fun z => f z, (hc.isClosedEmbedding hi).isEmbedding, hr, ?_, hb⟩
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, hwz⟩ : f z ∈ f '' sphere 0 1 := hC.ge ⟨hr.le (mem_range_self z), hz⟩
    exact mem_sphere_zero_iff_norm.1 (hinj (sphere_subset_closedBall hw) z.2 hwz ▸ hw)
  · intro hz
    exact (hC.le (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hz))).2

/-! ### Properties -/

/-- Property. The disc meets the surface in a simple closed curve of the surface. -/
theorem isSimpleClosedCurve_of_isCompressingDisc (h : IsCompressingDisc F D) :
    Surface.IsSimpleClosedCurve (X := F) (Subtype.val ⁻¹' D) := by
  obtain ⟨d, hd, rfl, hF, -⟩ := h
  exact ⟨Manifold3.boundaryLoop d hd.continuous hF, Manifold3.isEmbedding_boundaryLoop hd hF,
    Manifold3.range_boundaryLoop d hd.continuous hF⟩

/-- Property. The boundary circle of a compressing disc for a torus is not contractible in the
torus, and this is enough for a disc that meets the torus in its boundary circle. -/
theorem isCompressingDisc_torus_iff (e : F ≃ₜ Circle × Circle) {d : closedBall (0 : ℂ) 1 → M}
    (hd : IsEmbedding d) (hF : d ⁻¹' F = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    IsCompressingDisc F (range d) ↔
      ¬ Surface.IsContractibleCurve (X := F) (Subtype.val ⁻¹' range d) := by
  rw [← Surface.isContractibleCurve_image_homeomorph e, ← Surface.boundsDisk_torus_iff,
    Surface.boundsDisk_image_homeomorph e]
  exact ⟨fun ⟨_, _, _, _, hb⟩ => hb, fun hb => ⟨d, hd, rfl, hF, hb⟩⟩

/-- Property. Compressing discs are preserved by an embedding into a larger space. -/
theorem isCompressingDisc_image_iff {i : M → N} (hi : IsEmbedding i) :
    IsCompressingDisc (i '' F) (i '' D) ↔ IsCompressingDisc F D := by
  have hb : Surface.BoundsDisk (X := i '' F) (Subtype.val ⁻¹' (i '' D)) ↔
      Surface.BoundsDisk (X := F) (Subtype.val ⁻¹' D) := by
    rw [← Surface.boundsDisk_image_homeomorph (hi.homeomorphImage F)]
    refine iff_of_eq (congrArg _ ?_)
    ext ⟨_, x, hx, rfl⟩
    constructor
    · intro hxD
      exact ⟨⟨x, hx⟩, hi.injective.mem_set_image.1 hxD, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, congrArg Subtype.val hyx⟩
  constructor
  · rintro ⟨d, hd, hr, hF, hd'⟩
    choose g hg using fun z => image_subset_range i D (hr.le (mem_range_self z))
    have hgd : i ∘ g = d := funext hg
    have hgc : Continuous g := hi.continuous_iff.2 (hgd ▸ hd.continuous)
    refine ⟨g, IsEmbedding.of_comp hgc hi.continuous (hgd ▸ hd), ?_, ?_, fun h => hd' (hb.2 h)⟩
    · rw [← hi.injective.image_injective.eq_iff, ← range_comp, hgd, hr]
    · rw [← hF, ← hgd, preimage_comp, hi.injective.preimage_image]
  · rintro ⟨d, hd, rfl, hF, hd'⟩
    refine ⟨i ∘ d, hi.comp hd, range_comp i d, ?_, fun h => hd' (hb.1 h)⟩
    rw [preimage_comp, hi.injective.preimage_image, hF]

/-! ### Examples -/

/-- Example. The meridian disc compresses the boundary torus of the solid torus `D² × S¹`. -/
theorem isCompressingDisc_solidTorus :
    IsCompressingDisc {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1} {p | p.2 = 1} := by
  have h := isCompressingDisc_boundary_iff.2 Manifold3.SolidTorus.isEssentialDisc_spanningDisc
  rwa [TopManifold.boundary_solidTorus] at h

/-- Example. In the open solid torus `ℂ × S¹` the disc `|z| ≤ 1`, `w = 1` compresses the torus
`|z| = 1`. -/
theorem isCompressingDisc_innerTorus :
    IsCompressingDisc {p : ℂ × Circle | ‖p.1‖ = 1} {p | ‖p.1‖ ≤ 1 ∧ p.2 = 1} := by
  have hi : IsEmbedding (Prod.map Subtype.val id : closedBall (0 : ℂ) 1 × Circle → ℂ × Circle) :=
    IsEmbedding.subtypeVal.prodMap .id
  have h := (isCompressingDisc_image_iff hi).2 isCompressingDisc_solidTorus
  convert h using 1
  · ext ⟨z, w⟩
    exact ⟨fun hz => ⟨(⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩, w), hz, rfl⟩,
      fun ⟨_, hp, he⟩ => he ▸ hp⟩
  · ext ⟨z, w⟩
    exact ⟨fun hz => ⟨(⟨z, mem_closedBall_zero_iff.2 hz.1⟩, w), hz.2, rfl⟩,
      fun ⟨p, hp, he⟩ => he ▸ ⟨mem_closedBall_zero_iff.1 p.1.2, hp⟩⟩

/-- Example. The disc `|z| ≤ 1`, `t = 0` compresses the cylinder `|z| = 1` of the space `ℂ × ℝ`,
although its boundary circle cuts the cylinder into two pieces. -/
theorem isCompressingDisc_cylinder :
    IsCompressingDisc {p : ℂ × ℝ | ‖p.1‖ = 1} {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0} := by
  have hd : IsEmbedding fun z : closedBall (0 : ℂ) 1 => ((z : ℂ), (0 : ℝ)) :=
    (isEmbedding_prodMkLeft 0).comp .subtypeVal
  refine ⟨_, hd, ?_, rfl, fun hb => ?_⟩
  · ext ⟨z, t⟩
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      exact ⟨mem_closedBall_zero_iff.1 w.2, rfl⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  · let e : {p : ℂ × ℝ | ‖p.1‖ = 1} → Circle × ℝ := fun p =>
      (⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩, p.1.2)
    have he : IsEmbedding e := IsEmbedding.of_comp (by fun_prop)
      (continuous_subtype_val.prodMap continuous_id) IsEmbedding.subtypeVal
    refine Surface.not_isContractibleCurve_circle_prod_level (0 : ℝ) ?_
    convert (hb.image he).isContractibleCurve using 1
    ext ⟨z, t⟩
    constructor
    · rintro rfl
      exact ⟨⟨(z, 0), Circle.norm_coe z⟩, ⟨(Circle.norm_coe z).le, rfl⟩, rfl⟩
    · rintro ⟨p, hp, hpe⟩
      exact (congrArg Prod.snd hpe).symm.trans hp.2

/-- Non-example. A disc that meets the surface in its inside is not a compressing disc: the disc
`|z| ≤ 2`, `w = 1` crosses the inner one of the two tori `|z| = 1` and `|z| = 2`. -/
theorem not_isCompressingDisc_of_crossing :
    ¬ IsCompressingDisc {p : ℂ × Circle | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2} {p | ‖p.1‖ ≤ 2 ∧ p.2 = 1} := by
  intro h
  have hc := (isSimpleClosedCurve_of_isCompressingDisc h).isConnected.isPreconnected.image
    (fun p => ‖p.1.1‖) (by fun_prop)
  obtain ⟨p, -, hp⟩ := hc.Icc_subset (a := 1) (b := 2)
    ⟨⟨(1, 1), Or.inl (by simp)⟩, ⟨by simp, rfl⟩, by simp⟩
    ⟨⟨(2, 1), Or.inr (by simp)⟩, ⟨by simp, rfl⟩, by simp⟩ (show (3 / 2 : ℝ) ∈ Icc 1 2 by norm_num)
  rcases p.2 with h1 | h2
  · exact absurd (hp.symm.trans h1) (by norm_num)
  · exact absurd (hp.symm.trans h2) (by norm_num)

/-- Non-example. The torus `T² × {0}` in `T² × ℝ` has no compressing disc. -/
theorem not_isCompressingDisc_level (D : Set ((Circle × Circle) × ℝ)) :
    ¬ IsCompressingDisc {p | p.2 = 0} D :=
  isLoopIncompressible_iff.1 (Manifold3.LevelTorus.isLoopIncompressible_level 0) D

/-- Non-example, the theorem of Schoenflies. A sphere has no compressing disc in any space. -/
theorem not_isCompressingDisc_sphere (e : F ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsCompressingDisc F D := fun h => by
  have hs := (Surface.isSimpleClosedCurve_image_homeomorph e _).2
    (isSimpleClosedCurve_of_isCompressingDisc h)
  obtain ⟨_, _, _, _, hb⟩ := h
  exact hb ((Surface.boundsDisk_image_homeomorph e _).1 hs.boundsDisk_sphere)

end Published5.CompressingDiscSanity
