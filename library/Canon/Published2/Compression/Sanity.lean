/-
Tests for surgery of a surface along a disc.
-/
import Canon.Lemmas.Links2.Compression
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.WeakReducibility
import Canon.Published2.Compression
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for surgery along a disc

The torus in the open solid torus has the meridian disc as a thickened disc, and surgery along it
gives a sphere.  The general properties: where the disc and the surface meet, where surgery changes
the surface, that the result is a surface again, and which thickened discs are compressing discs.
-/

namespace Published2.CompressionSanity

open Compression Metric Set

variable {M : Type*} [TopologicalSpace M] {S : Set M} {Φ : OpenPartialHomeomorph M (ℂ × ℝ)}

/-! ### The torus in the open solid torus -/

/-- The open solid torus: a circle of length `4` times the plane. -/
abbrev SolidTorus : Type :=
  AddCircle (4 : ℝ) × ℂ

/-- The chart of the solid torus on the complement of the meridian disc at `2`. -/
noncomputable def meridianChart : OpenPartialHomeomorph SolidTorus (ℂ × ℝ) :=
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  ((AddCircle.openPartialHomeomorphCoe (4 : ℝ) (-2)).symm.prod
    (OpenPartialHomeomorph.refl ℂ)).transHomeomorph (Homeomorph.prodComm ℝ ℂ)

/-- The inverse of the chart. -/
theorem meridianChart_symm (p : ℂ × ℝ) : meridianChart.symm p = ((p.2 : AddCircle (4 : ℝ)), p.1) :=
  rfl

/-- The image of the chart. -/
theorem meridianChart_target : meridianChart.target = univ ×ˢ Ioo (-2 : ℝ) 2 := by
  have : meridianChart.target =
      (Homeomorph.prodComm ℝ ℂ).symm ⁻¹' (Ioo (-2 : ℝ) (-2 + 4) ×ˢ univ) := rfl
  rw [this]
  ext p
  norm_num [and_comm]

/-- Example. In the solid torus, the meridian disc at `0` is a thickened disc for the torus of
radius `1`. -/
theorem torus_isThickenedDisc :
    IsThickenedDisc {x : SolidTorus | ‖x.2‖ = 1} meridianChart where
  cylinder_subset := by
    rw [meridianChart_target]
    rintro p ⟨-, h1, h2⟩
    exact ⟨mem_univ _, by linarith, by linarith⟩
  mem_iff x hx := Iff.rfl

/-- The points of the solid torus that the chart places over a set `A` of the solid cylinder. -/
theorem mem_meridianChart_image {A : Set (ℂ × ℝ)} {x : SolidTorus} :
    x ∈ meridianChart.symm '' A ↔ ∃ t : ℝ, (t : AddCircle (4 : ℝ)) = x.1 ∧ (x.2, t) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, rfl, hp⟩
  · rintro ⟨t, ht, hA⟩
    exact ⟨_, hA, Prod.ext ht rfl⟩

/-- Value. Surgery of the torus along the meridian disc gives the boundary sphere of the ball
`[1, 3] × D`, which is what remains of the solid torus when the thickened disc is removed. -/
theorem surgery_torus :
    surgery {x : SolidTorus | ‖x.2‖ = 1} meridianChart =
      (fun q : ℝ × ℂ => ((q.1 : AddCircle (4 : ℝ)), q.2)) ''
        frontier (Icc (1 : ℝ) 3 ×ˢ closedBall (0 : ℂ) 1) := by
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have h3 : ((3 : ℝ) : AddCircle (4 : ℝ)) = ((-1 : ℝ) : AddCircle (4 : ℝ)) := by
    rw [show (3 : ℝ) = -1 + 4 by norm_num]
    exact AddCircle.coe_add_period 4 _
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_closedBall.closure_eq,
    frontier_Icc (by norm_num), frontier_closedBall _ one_ne_zero]
  ext ⟨θ, z⟩
  constructor
  · rintro (⟨hz, hx⟩ | hx)
    · rw [mem_meridianChart_image] at hx
      obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ : θ ∈ ((↑) : ℝ → AddCircle (4 : ℝ)) '' Ico (-1) (-1 + 4) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ _
      have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      rcases eq_or_lt_of_le ht with rfl | ht
      · exact ⟨(3, z), Or.inl ⟨right_mem_Icc.2 (by norm_num), hz'⟩, Prod.ext h3 rfl⟩
      · have h1 : 1 ≤ t := not_lt.1 fun h => hx ⟨t, rfl, hz', ht, h⟩
        exact ⟨(t, z), Or.inl ⟨⟨h1, by linarith⟩, hz'⟩, rfl⟩
    · obtain ⟨t, rfl, hz, ht⟩ := mem_meridianChart_image.1 hx
      rcases ht with rfl | rfl
      · exact ⟨(3, z), Or.inr ⟨Or.inr rfl, hz⟩, Prod.ext h3 rfl⟩
      · exact ⟨(1, z), Or.inr ⟨Or.inl rfl, hz⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hends : (t = 1 ∨ t = 3) → w ∈ closedBall (0 : ℂ) 1 →
        ((t : AddCircle (4 : ℝ)), w) ∈ surgery {x : SolidTorus | ‖x.2‖ = 1} meridianChart := by
      rintro (rfl | rfl) hw
      · exact Or.inr (mem_meridianChart_image.2 ⟨1, rfl, hw, Or.inr rfl⟩)
      · exact Or.inr (mem_meridianChart_image.2 ⟨-1, h3.symm, hw, Or.inl rfl⟩)
    rcases hx with ⟨⟨h1, h2⟩, hw⟩ | ⟨ht, hw⟩
    · by_cases ht : t = 1 ∨ t = 3
      · exact hends ht (sphere_subset_closedBall hw)
      · rw [not_or] at ht
        refine Or.inl ⟨mem_sphere_zero_iff_norm.1 hw, fun hx => ?_⟩
        obtain ⟨s, hs, -, hs1, hs2⟩ := mem_meridianChart_image.1 hx
        have hst : s = t := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (4 : ℝ)) (a := -1)
          ⟨hs1.le, by linarith⟩ ⟨by linarith, by linarith [lt_of_le_of_ne h2 ht.2]⟩).1 hs
        exact absurd (hst ▸ hs2) (not_lt.2 h1)
    · exact hends ht hw

/-- Non-example. The same disc is not a thickened disc for two nested tori: it meets the inner torus
in its interior. -/
theorem nested_tori_not_isThickenedDisc :
    ¬ IsThickenedDisc {x : SolidTorus | ‖x.2‖ = 1 ∨ ‖x.2‖ = 1 / 2} meridianChart := by
  intro h
  have ht : (((1 / 2 : ℝ) : ℂ), (0 : ℝ)) ∈ meridianChart.target := by
    rw [meridianChart_target]
    exact ⟨mem_univ _, by norm_num⟩
  have hn : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real]
    norm_num
  have h1 := (h.mem_iff _ (meridianChart.map_target ht)).1 (Or.inr hn)
  rw [meridianChart.right_inv ht, hn] at h1
  norm_num at h1

/-- Non-example. The empty surface has no thickened disc. -/
theorem empty_not_isThickenedDisc : ¬ IsThickenedDisc (∅ : Set M) Φ := by
  intro h
  have ht : ((1 : ℂ), (0 : ℝ)) ∈ Φ.target := h.cylinder_subset (by simp)
  refine (h.mem_iff _ (Φ.map_target ht)).2 ?_
  rw [Φ.right_inv ht, norm_one]

/-! ### First properties -/

/-- Property. The disc in the middle of a thickened disc meets the surface exactly in its rim. -/
theorem disc_inter (h : IsThickenedDisc S Φ) :
    Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ {0}) ∩ S = Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}) := by
  have hc : ∀ {p : ℂ × ℝ}, p.1 ∈ closedBall (0 : ℂ) 1 → p.2 = 0 → p ∈ Φ.target :=
    fun h1 h2 => h.cylinder_subset ⟨h1, by rw [h2]; norm_num⟩
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hS⟩
    have ht := hc hp.1 hp.2
    have := (h.mem_iff _ (Φ.map_target ht)).1 hS
    rw [Φ.right_inv ht] at this
    exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 this, hp.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have ht := hc (sphere_subset_closedBall hp.1) hp.2
    refine ⟨⟨p, ⟨sphere_subset_closedBall hp.1, hp.2⟩, rfl⟩, (h.mem_iff _ (Φ.map_target ht)).2 ?_⟩
    rw [Φ.right_inv ht]
    exact mem_sphere_zero_iff_norm.1 hp.1

/-- Property. Surgery changes the surface only inside the thickened disc. -/
theorem surgery_diff (S : Set M) (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) :
    surgery S Φ \ Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      S \ Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ({-1, 1} : Set ℝ) ⊆ Icc (-1) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  ext x
  constructor
  · rintro ⟨hx | hx, hc⟩
    · exact ⟨hx.1, hc⟩
    · exact absurd (image_mono (prod_mono subset_rfl h1) hx) hc
  · rintro ⟨hx, hc⟩
    exact ⟨Or.inl ⟨hx, fun hx' =>
      hc (image_mono (prod_mono sphere_subset_closedBall Ioo_subset_Icc_self) hx')⟩, hc⟩

/-- Property. Inside the thickened disc the surface after surgery is the union of the two discs at
heights `-1` and `1`. -/
theorem surgery_inter (h : IsThickenedDisc S Φ) :
    surgery S Φ ∩ Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ {-1, 1}) := by
  have h1 : ({-1, 1} : Set ℝ) ⊆ Icc (-1) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  ext x
  constructor
  · rintro ⟨hx | hx, p, hp, rfl⟩
    · have hz := (h.mem_iff _ (Φ.map_target (h.cylinder_subset hp))).1 hx.1
      rw [Φ.right_inv (h.cylinder_subset hp)] at hz
      by_contra hne
      refine hx.2 ⟨p, ⟨mem_sphere_zero_iff_norm.2 hz, ?_⟩, rfl⟩
      refine ⟨lt_of_le_of_ne hp.2.1 fun h0 => ?_, lt_of_le_of_ne hp.2.2 fun h0 => ?_⟩
      · exact hne ⟨p, ⟨hp.1, Or.inl h0.symm⟩, rfl⟩
      · exact hne ⟨p, ⟨hp.1, Or.inr h0⟩, rfl⟩
    · exact hx
  · exact fun hx => ⟨Or.inr hx, image_mono (prod_mono subset_rfl h1) hx⟩

/-- The open disc inside one of the two new discs, as a subset of the surface after surgery. -/
noncomputable def capDisc (S : Set M) (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) {s : ℝ}
    (hs : s = -1 ∨ s = 1) (z : ball (0 : ℂ) 1) : surgery S Φ :=
  ⟨Φ.symm (z, s), Or.inr ⟨(z, s), ⟨ball_subset_closedBall z.2, hs⟩, rfl⟩⟩

/-- The open disc inside one of the two new discs is open in the surface after surgery. -/
theorem isOpenEmbedding_capDisc (h : IsThickenedDisc S Φ) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    Topology.IsOpenEmbedding (capDisc S Φ hs) := by
  have ht : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → (z, s) ∈ Φ.target := fun z hz =>
    h.cylinder_subset ⟨hz, by rcases hs with rfl | rfl <;> norm_num⟩
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine Continuous.subtype_mk (Φ.continuousOn_symm.comp_continuous (by fun_prop) fun z => ?_) _
    exact ht _ (ball_subset_closedBall z.2)
  · intro z w hzw
    have := Φ.symm.injOn (ht _ (ball_subset_closedBall z.2)) (ht _ (ball_subset_closedBall w.2))
      (congrArg Subtype.val hzw)
    exact Subtype.ext (Prod.mk.inj this).1
  · rintro - ⟨V, hV, rfl⟩
    have hU : IsOpen (Φ.source ∩ Φ ⁻¹' ((V ∩ ball 0 1) ×ˢ {t : ℝ | 0 < s * t})) :=
      Φ.isOpen_inter_preimage ((hV.inter isOpen_ball).prod (isOpen_lt (by fun_prop) (by fun_prop)))
    convert hU.preimage continuous_subtype_val using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := ht _ (ball_subset_closedBall z.2)
      refine ⟨Φ.map_target hz', ?_⟩
      have he : Φ (capDisc S Φ hs z) = (↑z, s) := Φ.right_inv hz'
      rw [mem_preimage, he]
      exact ⟨⟨hz, z.2⟩, by rcases hs with rfl | rfl <;> simp⟩
    · rintro ⟨hx, ⟨hV', hz⟩, hst⟩
      refine ⟨⟨(Φ x).1, hz⟩, hV', Subtype.ext ?_⟩
      have hx2 : (Φ x).2 = s := by
        rcases x.2 with hS | ⟨p, hp, he⟩
        · exact absurd ((h.mem_iff _ hx).1 hS.1) (mem_ball_zero_iff.1 hz).ne
        · have hp' : p ∈ Φ.target := h.cylinder_subset
            ⟨hp.1, by rcases hp.2 with h | h <;> rw [h] <;> norm_num⟩
          rw [← he, Φ.right_inv hp'] at hst ⊢
          have hst' : 0 < s * p.2 := hst
          rcases hp.2 with h | h <;> rcases hs with rfl | rfl <;> rw [h] at hst' ⊢ <;>
            norm_num at hst'
      change Φ.symm ((Φ x).1, s) = x
      rw [← hx2]
      exact Φ.left_inv hx

/-- A point in the image of an open embedding of a surface has a chart. -/
theorem exists_chart_of_isOpenEmbedding {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    {f : N → X} (hf : Topology.IsOpenEmbedding f) (hN : TopManifold.IsTopologicalManifold 2 N)
    (y : N) : (∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), f y ∈ Ψ.source) ∨
      ∃ (_ : NeZero 2) (Ψ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)),
        f y ∈ Ψ.source ∧ (Ψ (f y)).1 0 = 0 := by
  have : Nonempty N := ⟨y⟩
  have hy : f y ∈ (hf.toOpenPartialHomeomorph f).symm.source := ⟨y, mem_univ _, rfl⟩
  have he : (hf.toOpenPartialHomeomorph f).symm (f y) = y :=
    (hf.toOpenPartialHomeomorph f).left_inv (mem_univ y)
  rcases hN.2.2 y with ⟨Ψ, hΨ⟩ | ⟨_, Ψ, hΨ, h0⟩
  · refine Or.inl ⟨(hf.toOpenPartialHomeomorph f).symm.trans Ψ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy, by rwa [mem_preimage, he]⟩
  · refine Or.inr ⟨inferInstance, (hf.toOpenPartialHomeomorph f).symm.trans Ψ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hy, by rwa [mem_preimage, he]⟩
    · rwa [OpenPartialHomeomorph.trans_apply, he]

/-- Property. In a second countable Hausdorff space, surgery turns a surface, with or without
boundary, into a surface. -/
theorem surgery_isTopologicalManifold [T2Space M] [SecondCountableTopology M]
    (h : IsThickenedDisc S Φ) (hS : TopManifold.IsTopologicalManifold 2 S) :
    TopManifold.IsTopologicalManifold 2 (surgery S Φ) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : M) ∈ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})
  · obtain ⟨⟨z, s⟩, ⟨rfl, hs⟩, he⟩ := hx
    obtain rfl : capDisc S Φ hs ⟨0, mem_ball_self one_pos⟩ = x := Subtype.ext he
    refine exists_chart_of_isOpenEmbedding (isOpenEmbedding_capDisc h hs) ?_ _
    exact (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace.of_homeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm).of_isOpen isOpen_ball
  · have hr : IsClosed (Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) := by
      refine (((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
        (Φ.continuousOn_symm.mono fun p hp => h.cylinder_subset ?_)).isClosed
      exact ⟨sphere_subset_closedBall hp.1, by rw [hp.2]; norm_num⟩
    have hc : IsClosed (Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) :=
      (((finite_singleton _).prod (toFinite _)).image _).isClosed
    have hi : Topology.IsOpenEmbedding
        (inclusion (sdiff_subset : S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}) ⊆ S)) := by
      refine ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      convert hr.isOpen_compl.preimage continuous_subtype_val using 1
      ext y
      exact ⟨fun hy => hy.2, fun hy => ⟨y.2, hy⟩⟩
    have hj : Topology.IsOpenEmbedding (inclusion
        (sdiff_subset : surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1}) ⊆ surgery S Φ)) := by
      refine ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      convert hc.isOpen_compl.preimage continuous_subtype_val using 1
      ext y
      exact ⟨fun hy => hy.2, fun hy => ⟨y.2, hy⟩⟩
    exact exists_chart_of_isOpenEmbedding hj
      ((hS.of_isOpenEmbedding hi).of_homeomorph (radialCutHomeomorph h)) ⟨(x : M), x.2, hx⟩

/-- Property. Surgery cuts the surface along the rim of the disc and closes the two ends: the surface
without the rim is homeomorphic to the new one without the centres of the two discs, by a map that
changes nothing outside the thickened disc. -/
theorem exists_homeomorph_surgery [T2Space M] (h : IsThickenedDisc S Φ) :
    ∃ e : ↥(S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) ≃ₜ
        ↥(surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})),
      ∀ x : ↥(S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})),
        (x : M) ∉ Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) → (e x : M) = x :=
  ⟨radialCutHomeomorph h, fun _ => radialCutHomeomorph_of_notMem h⟩

/-- Example. The torus without a meridian is a sphere without two points: the boundary sphere of
the ball `[1, 3] × D` without the centres of the two discs at its ends. -/
theorem torus_diff_meridian :
    Nonempty (↥({x : SolidTorus | ‖x.2‖ = 1} \ {x | x.1 = 0}) ≃ₜ
      ↥((fun q : ℝ × ℂ => ((q.1 : AddCircle (4 : ℝ)), q.2)) ''
        frontier (Icc (1 : ℝ) 3 ×ˢ closedBall (0 : ℂ) 1) \ {(((-1 : ℝ) : AddCircle (4 : ℝ)), 0),
          (((1 : ℝ) : AddCircle (4 : ℝ)), 0)})) := by
  have h1 : {x : SolidTorus | ‖x.2‖ = 1} \ {x | x.1 = 0} =
      {x : SolidTorus | ‖x.2‖ = 1} \ meridianChart.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}) := by
    ext x
    refine and_congr_right fun hx => not_congr ?_
    rw [mem_meridianChart_image]
    constructor
    · exact fun h0 => ⟨0, h0.symm, mem_sphere_zero_iff_norm.2 hx, rfl⟩
    · rintro ⟨t, ht, -, rfl⟩
      exact ht.symm
  have h2 : ({(((-1 : ℝ) : AddCircle (4 : ℝ)), 0), (((1 : ℝ) : AddCircle (4 : ℝ)), 0)} :
      Set SolidTorus) = meridianChart.symm '' ({(0 : ℂ)} ×ˢ {-1, 1}) := by
    ext x
    rw [mem_meridianChart_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨-1, rfl, rfl, Or.inl rfl⟩
      · exact ⟨1, rfl, rfl, Or.inr rfl⟩
    · rintro ⟨t, ht, h0, rfl | rfl⟩
      · exact Or.inl (Prod.ext ht.symm h0)
      · exact Or.inr (Prod.ext ht.symm h0)
  rw [h1, h2, ← surgery_torus]
  exact ⟨radialCutHomeomorph torus_isThickenedDisc⟩

/-! ### Compressing discs -/

section Smooth

open scoped Manifold ContDiff

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {T : Set N}
  {Ψ : OpenPartialHomeomorph N (ℂ × ℝ)}

/-- Link. In a smooth three-manifold, and for a smooth chart with smooth inverse, the thickened disc
is a compressing disc of the surface exactly when its rim bounds no disc in the surface. -/
theorem isCompressingDisc_iff (h : IsThickenedDisc T Ψ)
    (hΨ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ.symm Ψ.target) :
    Manifold3.IsCompressingDisc T (Ψ.symm '' (closedBall (0 : ℂ) 1 ×ˢ {0})) ↔
      ¬ Surface.BoundsDisk (X := T) (Subtype.val ⁻¹' (Ψ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}))) := by
  have hpre : (Subtype.val ⁻¹' (Ψ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) : Set T) =
      Subtype.val ⁻¹' (Ψ.symm '' (closedBall (0 : ℂ) 1 ×ˢ {0})) := by
    rw [← disc_inter h]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  rw [hpre]
  refine ⟨fun hD => hD.2, fun hD => ⟨?_, hD⟩⟩
  have ht : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ Ψ.target := fun z hz =>
    h.cylinder_subset ⟨hz, by norm_num⟩
  have hU : IsOpen {z : ℂ | (z, (0 : ℝ)) ∈ Ψ.target} :=
    Ψ.open_target.preimage (by fun_prop)
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z : ℂ => Ψ.symm (z, (0 : ℝ)))
      {z : ℂ | (z, (0 : ℝ)) ∈ Ψ.target} :=
    hΨ'.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun z hz => hz
  refine ⟨fun z => Ψ.symm (z, (0 : ℝ)), ⟨_, hU, ht, hf⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    exact (Prod.mk.inj (Ψ.symm.injOn (ht z hz) (ht w hw) hzw)).1
  · intro z hz
    have hfz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z : ℂ => Ψ.symm (z, (0 : ℝ))) z :=
      (hf.contMDiffAt (hU.mem_nhds (ht z hz))).mdifferentiableAt (by simp)
    have hgz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ψ (Ψ.symm (z, (0 : ℝ))) :=
      (hΨ.contMDiffAt (Ψ.open_source.mem_nhds (Ψ.map_target (ht z hz)))).mdifferentiableAt
        (by simp)
    have hid : Ψ ∘ (fun z : ℂ => Ψ.symm (z, (0 : ℝ))) =ᶠ[nhds z] fun z => (z, (0 : ℝ)) := by
      filter_upwards [hU.mem_nhds (ht z hz)] with w hw
      exact Ψ.right_inv hw
    have hc := mfderiv_comp z hgz hfz
    rw [hid.mfderiv_eq, mfderiv_eq_fderiv] at hc
    have hd : fderiv ℝ (fun z : ℂ => (z, (0 : ℝ))) z = .inl ℝ ℂ ℝ :=
      (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt.fderiv
    intro v w hvw
    have hv := DFunLike.congr_fun hc v
    have hw := DFunLike.congr_fun hc w
    rw [hd] at hv hw
    have he : ((v, (0 : ℝ)) : ℂ × ℝ) = (w, 0) :=
      hv.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ψ _) hvw).trans hw.symm)
    exact (Prod.mk.inj he).1
  · rw [prod_singleton, image_image]
  · rw [disc_inter h, prod_singleton, image_image]

end Smooth

end Published2.CompressionSanity
