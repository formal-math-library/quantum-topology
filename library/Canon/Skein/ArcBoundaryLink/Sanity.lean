/-
Tests for the disc over an arc and its boundary link.
-/
import Canon.Skein.ArcBoundaryLink
import Canon.Lemmas.Skein.ArcDiscImage
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryCurves.Sanity

/-!
# Tests for the disc over an arc and its boundary link

The boundary link is given by the formula of the source, `(α × {-1, 1}) ∪ (∂α × [-1, 1])`.
The disc over an arc is the image of the rectangle `[0, 1] × [-1, 1]` under
`(s, t) ↦ (γ s, t)`, and the boundary link is the image of the frontier of the rectangle; for an
embedded arc this map is a homeomorphism of the rectangle onto the disc.  The tests then take
the standard arcs of the twice-punctured disc, which are properly embedded arcs of a compact
surface with boundary: their boundary links are the curves `Φ₀`, `Φ₁`, `Φ₂`, `Φ₃`, closed curves
on the boundary of the thickened disc.
-/

namespace Skein.ArcBoundaryLinkSanity

open Set unitInterval TwicePuncturedDisc TwicePuncturedDiscSanity
  TwicePuncturedDisc.StandardArcsSanity TwicePuncturedDisc.ArcBoundaryCurvesSanity

section General

variable {X : Type} [TopologicalSpace X] {x y : X}

/-! ### The source's formula -/

/-- **The source's formula.** `Φ_α = (α × {-1, 1}) ∪ (∂α × [-1, 1])`: the two copies of the arc
at the heights `-1` and `1`, and the vertical segments over the two end points of the arc. -/
theorem arcBoundaryLink_eq (γ : Path x y) :
    arcBoundaryLink γ = range γ ×ˢ {-1, 1} ∪ {x, y} ×ˢ Icc (-1) 1 := by
  ext ⟨p, t⟩
  constructor
  · rintro ⟨⟨hp, ht⟩, h | h⟩
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨h, ht⟩
  · rintro (⟨hp, ht⟩ | ⟨hp, ht⟩)
    · refine ⟨⟨hp, ?_⟩, Or.inl ht⟩
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
    · refine ⟨⟨?_, ht⟩, Or.inr hp⟩
      rcases hp with rfl | rfl
      · exact ⟨0, γ.source⟩
      · exact ⟨1, γ.target⟩

/-! ### The disc and its boundary as images of a rectangle -/

/-- The disc `D_α` is the image of the rectangle `[0, 1] × [-1, 1]` under `(s, t) ↦ (γ s, t)`. -/
theorem arcDisc_eq_image (γ : Path x y) :
    arcDisc γ = (fun z : ℝ × ℝ => (γ.extend z.1, z.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
  (image_extend_rectangle γ).symm

/-- The link `Φ_α` is the image of the boundary of the rectangle `[0, 1] × [-1, 1]` under
`(s, t) ↦ (γ s, t)`. -/
theorem arcBoundaryLink_eq_image_frontier (γ : Path x y) :
    arcBoundaryLink γ =
      (fun z : ℝ × ℝ => (γ.extend z.1, z.2)) '' frontier (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rw [arcBoundaryLink_eq]
  exact (image_extend_frontier_rectangle γ).symm

/-- For an embedded arc, `D_α` is a disc with boundary `Φ_α`: there is a homeomorphism from the
rectangle `[0, 1] × [-1, 1]` onto `D_α` under which the boundary of the rectangle corresponds
to `Φ_α`. -/
theorem exists_homeomorph_rectangle [T2Space X] (γ : Path x y) (hγ : Function.Injective γ) :
    ∃ e : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ arcDisc γ,
      ∀ z, (e z : X × ℝ) ∈ arcBoundaryLink γ ↔
        (z : ℝ × ℝ) ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  set f : ℝ × ℝ → X × ℝ := fun z => (γ.extend z.1, z.2) with hf
  have hfc : Continuous f := (γ.extend.continuous.comp continuous_fst).prodMk continuous_snd
  have himg : f '' R = arcDisc γ := image_extend_rectangle γ
  have hfr : f '' frontier R = arcBoundaryLink γ := (arcBoundaryLink_eq_image_frontier γ).symm
  have hinj : InjOn f R := injOn_extend_rectangle γ hγ
  have hmaps : MapsTo f R (arcDisc γ) := fun z hz => himg ▸ mem_image_of_mem f hz
  have hbij : BijOn f R (arcDisc γ) := ⟨hmaps, hinj, himg ▸ surjOn_image f R⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hcont : Continuous (hbij.equiv f) :=
    (hfc.comp continuous_subtype_val).subtype_mk _
  refine ⟨hcont.homeoOfEquivCompactToT2, fun z => ?_⟩
  change f z ∈ arcBoundaryLink γ ↔ _
  rw [← hfr]
  constructor
  · rintro ⟨w, hw, hwz⟩
    have hwR : w ∈ R := (isClosed_Icc.prod isClosed_Icc).frontier_subset hw
    exact hinj hwR z.2 hwz ▸ hw
  · exact fun h => mem_image_of_mem f h

/-! ### First properties -/

/-- The link `Φ_α` lies on the disc `D_α`. -/
theorem arcBoundaryLink_subset_arcDisc (γ : Path x y) : arcBoundaryLink γ ⊆ arcDisc γ := by
  rw [arcDisc_eq_image, arcBoundaryLink_eq_image_frontier]
  exact image_mono (isClosed_Icc.prod isClosed_Icc).frontier_subset

/-- A point of the disc over an interior point of an embedded arc, at a height strictly between
`-1` and `1`, does not lie on `Φ_α`. -/
theorem notMem_arcBoundaryLink_of_mem_Ioo (γ : Path x y) (hγ : Function.Injective γ)
    (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (γ t, s) ∈ arcDisc γ ∧ (γ t, s) ∉ arcBoundaryLink γ := by
  refine ⟨⟨mem_range_self t, hs.1.le, hs.2.le⟩, ?_⟩
  rw [arcBoundaryLink_eq]
  rintro (⟨-, h | h⟩ | ⟨h | h, -⟩)
  · exact hs.1.ne' h
  · exact hs.2.ne h
  · exact h0 (hγ (h.trans γ.source.symm))
  · exact h1 (hγ (h.trans γ.target.symm))

/-- The disc `D_α` is compact. -/
theorem isCompact_arcDisc (γ : Path x y) : IsCompact (arcDisc γ) := by
  rw [arcDisc_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((γ.extend.continuous.comp continuous_fst).prodMk continuous_snd)

/-- The link `Φ_α` is compact and connected. -/
theorem isCompact_isConnected_arcBoundaryLink (γ : Path x y) :
    IsCompact (arcBoundaryLink γ) ∧ IsConnected (arcBoundaryLink γ) := by
  have hc : Continuous fun z : ℝ × ℝ => (γ.extend z.1, z.2) :=
    (γ.extend.continuous.comp continuous_fst).prodMk continuous_snd
  rw [arcBoundaryLink_eq_image_frontier]
  exact ⟨(isCompact_frontier_rectangle _ _ _ _).image hc,
    (isConnected_frontier_rectangle zero_le_one (by norm_num)).image _ hc.continuousOn⟩

/-- The disc and the link do not depend on the direction in which the arc is run through. -/
theorem arcDisc_symm_arcBoundaryLink_symm (γ : Path x y) :
    arcDisc γ.symm = arcDisc γ ∧ arcBoundaryLink γ.symm = arcBoundaryLink γ := by
  rw [arcBoundaryLink_eq, arcBoundaryLink_eq]
  unfold arcDisc
  rw [Path.symm_range, pair_comm y x]
  exact ⟨rfl, rfl⟩

/-- The vertical projection of the link `Φ_α` to the surface is the arc. -/
theorem fst_image_arcBoundaryLink (γ : Path x y) :
    Prod.fst '' arcBoundaryLink γ = range γ := by
  rw [arcBoundaryLink_eq]
  ext p
  constructor
  · rintro ⟨z, h | h, rfl⟩
    · exact h.1
    · rcases h.1 with h | h
      · exact ⟨0, γ.source.trans h.symm⟩
      · exact ⟨1, γ.target.trans h.symm⟩
  · intro hp
    exact ⟨(p, 1), Or.inl ⟨hp, by simp⟩, rfl⟩

/-- Outside the source's domain: over a constant path the disc and the link both are a vertical
segment. -/
theorem arcDisc_refl_arcBoundaryLink_refl (a : X) :
    arcDisc (Path.refl a) = {a} ×ˢ Icc (-1 : ℝ) 1 ∧
      arcBoundaryLink (Path.refl a) = {a} ×ˢ Icc (-1 : ℝ) 1 := by
  rw [arcBoundaryLink_eq]
  unfold arcDisc
  rw [Path.refl_range, pair_eq_singleton]
  refine ⟨rfl, union_eq_right.2 (prod_mono Subset.rfl ?_)⟩
  rintro t (rfl | rfl) <;> norm_num

end General

/-! ### The standard arcs of the twice-punctured disc -/

/-- The straight path from `(a, c)` to `(b, c)` in the plane. -/
def hPath (a b c : ℝ) : Path (!₂[a, c] : EuclideanSpace ℝ (Fin 2)) !₂[b, c] where
  toFun t := !₂[a + t * (b - a), c]
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The straight path from `(c, a)` to `(c, b)` in the plane. -/
def vPath (a b c : ℝ) : Path (!₂[c, a] : EuclideanSpace ℝ (Fin 2)) !₂[c, b] where
  toFun t := !₂[c, a + t * (b - a)]
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The path `t ↦ a + t (b - a)` runs through the interval `[a, b]`. -/
theorem exists_unitInterval_iff {a b : ℝ} (h : a < b) (u : ℝ) :
    (∃ t : unitInterval, a + t * (b - a) = u) ↔ u ∈ Icc a b := by
  constructor
  · rintro ⟨t, rfl⟩
    constructor
    · nlinarith [t.2.1, t.2.2]
    · nlinarith [t.2.1, t.2.2]
  · intro hu
    refine ⟨⟨(u - a) / (b - a), div_nonneg (by linarith [hu.1]) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]
      linarith [hu.2]
    · change a + (u - a) / (b - a) * (b - a) = u
      rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
      ring

/-- The straight path from `(a, c)` to `(b, c)` runs through the horizontal segment. -/
theorem range_hPath {a b : ℝ} (h : a < b) (c : ℝ) :
    range (hPath a b c) =
      (fun u : ℝ => (!₂[u, c] : EuclideanSpace ℝ (Fin 2))) '' Icc a b := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨a + t * (b - a), (exists_unitInterval_iff h _).1 ⟨t, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (exists_unitInterval_iff h u).2 hu
    exact ⟨t, by change !₂[a + t * (b - a), c] = _; rw [ht]⟩

/-- The straight path from `(c, a)` to `(c, b)` runs through the vertical segment. -/
theorem range_vPath {a b : ℝ} (h : a < b) (c : ℝ) :
    range (vPath a b c) =
      (fun u : ℝ => (!₂[c, u] : EuclideanSpace ℝ (Fin 2))) '' Icc a b := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨a + t * (b - a), (exists_unitInterval_iff h _).1 ⟨t, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (exists_unitInterval_iff h u).2 hu
    exact ⟨t, by change !₂[c, a + t * (b - a)] = _; rw [ht]⟩

/-- The discs over the standard arcs `α₀`, `α₁`, `α₂`, `α₃` of the twice-punctured disc, run
through by straight paths, are the bands `α_i × [-1, 1]`. -/
theorem arcDisc_standardArc :
    arcDisc (hPath (-1) 1 0) = standardArc 0 ×ˢ Icc (-1 : ℝ) 1 ∧
      arcDisc (hPath (-4) (-3) 0) = standardArc 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        arcDisc (hPath 3 4 0) = standardArc 2 ×ˢ Icc (-1 : ℝ) 1 ∧
          arcDisc (vPath (-4) 4 0) = standardArc 3 ×ˢ Icc (-1 : ℝ) 1 := by
  unfold arcDisc
  rw [range_hPath (by norm_num), range_hPath (by norm_num), range_hPath (by norm_num),
    range_vPath (by norm_num), ← standardArc_zero_eq, ← standardArc_one_eq, ← standardArc_two_eq,
    ← standardArc_three_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The boundary links of the standard arcs `α₀`, `α₁`, `α₂`, `α₃` of the twice-punctured disc
are the curves `Φ₀`, `Φ₁`, `Φ₂`, `Φ₃` (`Skein.TwicePuncturedDisc.arcBoundaryCurve`). -/
theorem arcBoundaryCurve_eq_arcBoundaryLink :
    arcBoundaryCurve 0 = arcBoundaryLink (hPath (-1) 1 0) ∧
      arcBoundaryCurve 1 = arcBoundaryLink (hPath (-4) (-3) 0) ∧
        arcBoundaryCurve 2 = arcBoundaryLink (hPath 3 4 0) ∧
          arcBoundaryCurve 3 = arcBoundaryLink (vPath (-4) 4 0) := by
  rw [arcBoundaryLink_eq, arcBoundaryLink_eq, arcBoundaryLink_eq, arcBoundaryLink_eq]
  unfold arcBoundaryCurve
  rw [range_hPath (by norm_num), range_hPath (by norm_num), range_hPath (by norm_num),
    range_vPath (by norm_num), ← standardArc_zero_eq, ← standardArc_one_eq, ← standardArc_two_eq,
    ← standardArc_three_eq, standardArc_zero_inter_frontier, standardArc_one_inter_frontier,
    standardArc_two_inter_frontier, standardArc_three_inter_frontier]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- For the arc `α₀` of the twice-punctured disc `D`, a properly embedded arc of a compact
surface with boundary, the link `Φ_α` lies on the boundary of the thickened surface
`D × [-1, 1]`, and is the part of the disc `D_α` on that boundary: the disc is properly
embedded. -/
theorem arcDisc_inter_frontier_thickened :
    arcBoundaryLink (hPath (-1) 1 0) ⊆ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) ∧
      arcDisc (hPath (-1) 1 0) ∩ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) =
        arcBoundaryLink (hPath (-1) 1 0) := by
  rw [← arcBoundaryCurve_eq_arcBoundaryLink.1, arcDisc_standardArc.1]
  exact ⟨arcBoundaryCurve_subset_frontier 0, (arcBoundaryCurve_eq_band_inter_frontier 0).symm⟩

/-- The same for the arc `α₃`, which joins the outer circle to itself. -/
theorem arcDisc_inter_frontier_thickened_three :
    arcBoundaryLink (vPath (-4) 4 0) ⊆ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) ∧
      arcDisc (vPath (-4) 4 0) ∩ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) =
        arcBoundaryLink (vPath (-4) 4 0) := by
  rw [← arcBoundaryCurve_eq_arcBoundaryLink.2.2.2, arcDisc_standardArc.2.2.2]
  exact ⟨arcBoundaryCurve_subset_frontier 3, (arcBoundaryCurve_eq_band_inter_frontier 3).symm⟩

/-- The centre of the disc over `α₀` lies on the disc and not on its boundary link; the point
over the end point `(1, 0)` of `α₀` at the height `0` lies on the link. -/
theorem centre_mem_arcDisc_notMem_arcBoundaryLink :
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ arcDisc (hPath (-1) 1 0) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ arcBoundaryLink (hPath (-1) 1 0) ∧
        ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ arcBoundaryLink (hPath (-1) 1 0) := by
  rw [← arcBoundaryCurve_eq_arcBoundaryLink.1, arcDisc_standardArc.1]
  exact ⟨⟨zero_mem_standardArc_zero, by norm_num, by norm_num⟩,
    origin_notMem_arcBoundaryCurve_zero, side_mem_arcBoundaryCurve_zero⟩

end Skein.ArcBoundaryLinkSanity
