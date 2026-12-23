import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Boxes
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The topology of graph regions

A graph region is open, its closed region is compact, and a disjointness of open regions extends
to the closed ones. A margin lemma: a condition that holds near every point of a compact set of
the plane holds uniformly near it.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface} (R : GraphRegion S)

/-- The closed band between the two bounds. -/
def closedBand : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc R.a R.b ∧ z 1 ∈ Icc (R.lo (z 0)) (R.hi (z 0))}

lemma planePoint_eta (z : EuclideanSpace ℝ (Fin 2)) : planePoint (z 0) (z 1) = z := by
  ext i; fin_cases i <;> simp [planePoint]

lemma closedBand_subset_target : R.closedBand ⊆ R.coords.target := fun z hz =>
  planePoint_eta z ▸ R.mem_target _ hz.1 _ hz.2

lemma bandRegion_subset_closedBand : bandRegion R.a R.b R.lo R.hi ⊆ R.closedBand :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

lemma lo_le_hi {u : ℝ} (hu : u ∈ Icc R.a R.b) : R.lo u ≤ R.hi u := by
  rcases eq_or_lt_of_le hu.1 with rfl | h
  · exact R.left_end.elim le_of_lt fun h => h.1.le
  · exact (R.lo_lt_hi u ⟨h, hu.2⟩).le

/-- The closed band is the continuous image of a rectangle, of which the inside goes into the open
band. -/
lemma exists_bandMap : ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
    ContinuousOn F (Icc R.a R.b ×ˢ Icc (0 : ℝ) 1) ∧
      F '' (Icc R.a R.b ×ˢ Icc (0 : ℝ) 1) = R.closedBand ∧
      F '' (Ioo R.a R.b ×ˢ Ioo (0 : ℝ) 1) ⊆ bandRegion R.a R.b R.lo R.hi := by
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    planePoint p.1 (R.lo p.1 + p.2 * (R.hi p.1 - R.lo p.1))
  have hfst : ContinuousOn Prod.fst (Icc R.a R.b ×ˢ Icc (0 : ℝ) 1) := continuousOn_fst
  have hF : ContinuousOn F (Icc R.a R.b ×ˢ Icc (0 : ℝ) 1) := by
    have hl := R.contDiffOn_lo.continuousOn.comp hfst fun p hp => hp.1
    have hh := R.contDiffOn_hi.continuousOn.comp hfst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ![p.1, R.lo p.1 + p.2 * (R.hi p.1 - R.lo p.1)])
        (Icc R.a R.b ×ˢ Icc (0 : ℝ) 1) := continuousOn_pi.2 fun i => by
      fin_cases i
      · exact hfst
      · exact hl.add (continuousOn_snd.mul (hh.sub hl))
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h2
  refine ⟨F, hF, ?_, ?_⟩
  swap
  · rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    have := R.lo_lt_hi u (Ioo_subset_Ioc_self hu)
    refine ⟨by simpa [F, planePoint] using hu, ?_⟩
    simp only [F, planePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith [hs.1, hs.2]
  symm
  ext z
  constructor
  · rintro ⟨hu, hv⟩
    rcases eq_or_lt_of_le (R.lo_le_hi hu) with h | h
    · exact ⟨(z 0, 0), ⟨hu, left_mem_Icc.2 zero_le_one⟩, by
        have : z 1 = R.lo (z 0) := le_antisymm (h ▸ hv.2) hv.1
        simp only [F, zero_mul, add_zero, ← this, planePoint_eta]⟩
    · refine ⟨(z 0, (z 1 - R.lo (z 0)) / (R.hi (z 0) - R.lo (z 0))), ⟨hu, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [hv.1]) (by linarith)
      · exact (div_le_one (by linarith)).2 (by linarith [hv.2])
      · simp only [F, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne'), add_sub_cancel, planePoint_eta]
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    have := R.lo_le_hi hu
    refine ⟨by simpa [F, planePoint] using hu, ?_⟩
    simp only [F, planePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith [hs.1, hs.2]

lemma isCompact_closedBand : IsCompact R.closedBand := by
  obtain ⟨F, hF, he, -⟩ := R.exists_bandMap
  exact he ▸ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hF

lemma closedBand_subset_closure : R.closedBand ⊆ closure (bandRegion R.a R.b R.lo R.hi) := by
  obtain ⟨F, hF, he, hsub⟩ := R.exists_bandMap
  have hcl : closure (Ioo R.a R.b ×ˢ Ioo (0 : ℝ) 1) = Icc R.a R.b ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo R.lt.ne, closure_Ioo zero_ne_one]
  rw [← he, ← hcl]
  exact ((hcl ▸ hF).image_closure).trans (closure_mono hsub)

lemma isCompact_closedCarrier : IsCompact R.closedCarrier :=
  R.isCompact_closedBand.image_of_continuousOn
    (R.coords.contMDiffOn_invFun.continuousOn.mono R.closedBand_subset_target)

/-- In coordinates the closed region is the closed band. -/
lemma mem_closedCarrier_iff {x : S.carrier} (hx : x ∈ R.coords.source) :
    x ∈ R.closedCarrier ↔ R.coords x ∈ R.closedBand := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (R.coords.right_inv (R.closedBand_subset_target hz)).symm ▸ hz
  · exact fun h => ⟨_, h, R.coords.left_inv hx⟩

lemma closedCarrier_subset_source : R.closedCarrier ⊆ R.coords.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact R.coords.map_target (R.closedBand_subset_target hz)

/-- In coordinates the region is the open band. -/
lemma carrier_eq : R.carrier = R.coords.source ∩ R.coords ⁻¹' bandRegion R.a R.b R.lo R.hi := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have ht := R.closedBand_subset_target (R.bandRegion_subset_closedBand hz)
    refine ⟨R.coords.map_target ht, ?_⟩
    rw [mem_preimage, show R.coords (R.coords.invFun z) = z from R.coords.right_inv ht]
    exact hz
  · exact fun ⟨hx, h⟩ => ⟨_, h, R.coords.left_inv hx⟩

lemma continuous_apply (i : Fin 2) : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma isOpen_bandRegion : IsOpen (bandRegion R.a R.b R.lo R.hi) := by
  have hV : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo R.a R.b} :=
    isOpen_Ioo.preimage (continuous_apply 0)
  have hm : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      {z | z 0 ∈ Ioo R.a R.b} (Icc R.a R.b) := fun z hz => Ioo_subset_Icc_self hz
  have hc := ((continuous_apply 1).continuousOn.sub (R.contDiffOn_lo.continuousOn.comp
    (continuous_apply 0).continuousOn hm)).prodMk
    ((R.contDiffOn_hi.continuousOn.comp (continuous_apply 0).continuousOn hm).sub
      (continuous_apply 1).continuousOn)
  convert hc.isOpen_inter_preimage hV ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ))))
      using 1
  ext z
  simp [bandRegion, mem_prod, sub_pos]

lemma isOpen_carrier : IsOpen R.carrier := by
  rw [carrier_eq]
  exact R.coords.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage R.coords.open_source
    R.isOpen_bandRegion

/-- The closed region lies in the closure of the region. -/
lemma closedCarrier_subset_closure : R.closedCarrier ⊆ closure R.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  have hsub : bandRegion R.a R.b R.lo R.hi ⊆ R.closedBand := R.bandRegion_subset_closedBand
  exact ((R.coords.contMDiffOn_invFun.continuousOn z (R.closedBand_subset_target hz)).mono
    (hsub.trans R.closedBand_subset_target)).mem_closure_image (R.closedBand_subset_closure hz)

/-- In a region that closes at the left end, all short vectors from the vertex with a direction near
one inside the wedge end in the band. -/
lemma exists_wedge (hclose : R.lo R.a = R.hi R.a) {w₀ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < w₀ 0)
    (hslope : w₀ 1 / w₀ 0 ∈
      Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a)) :
    ∃ ρ > 0, ∃ δ > 0, ∀ w ∈ ball w₀ ρ, (0 < w 0 ∧ w 1 / w 0 ∈
        Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a)) ∧
      ∀ τ ∈ Ioc (0 : ℝ) δ,
        planePoint R.a (R.lo R.a) + τ • w ∈ bandRegion R.a R.b R.lo R.hi := by
  set L := derivWithin R.lo (Icc R.a R.b) R.a
  set H := derivWithin R.hi (Icc R.a R.b) R.a
  obtain ⟨hL, hH⟩ := hslope
  rw [lt_div_iff₀ hw] at hL
  rw [div_lt_iff₀ hw] at hH
  -- a cone of vectors around `w₀`, inside the wedge with room to spare
  set ε : ℝ := min (w₀ 1 - L * w₀ 0) (H * w₀ 0 - w₀ 1) / (2 * w₀ 0)
  have hε : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by linarith)
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | 0 < w 0 ∧ w 0 < 2 * w₀ 0 ∧ (L + ε) * w 0 < w 1 ∧ w 1 < (H - ε) * w 0}
  have hKo : IsOpen K :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt ((continuous_apply 0).const_mul _) (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) ((continuous_apply 0).const_mul _))))
  have hwK : w₀ ∈ K := by
    have h1 : 2 * (ε * w₀ 0) = min (w₀ 1 - L * w₀ 0) (H * w₀ 0 - w₀ 1) := by
      simp only [ε]; field_simp
    have h2 := min_le_left (w₀ 1 - L * w₀ 0) (H * w₀ 0 - w₀ 1)
    have h3 := min_le_right (w₀ 1 - L * w₀ 0) (H * w₀ 0 - w₀ 1)
    have h4 : 0 < ε * w₀ 0 := mul_pos hε hw
    exact ⟨hw, by linarith, by rw [add_mul]; linarith, by rw [sub_mul]; linarith⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hKo w₀ hwK
  -- the bounds near the left end
  have hnear : ∀ᶠ u in 𝓝[Icc R.a R.b] R.a, R.lo u - R.lo R.a ≤ (L + ε) * (u - R.a) ∧
      (H - ε) * (u - R.a) ≤ R.hi u - R.hi R.a := by
    have hl := ((R.contDiffOn_lo.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)
      ).hasDerivWithinAt).isLittleO.def hε
    have hh := ((R.contDiffOn_hi.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)
      ).hasDerivWithinAt).isLittleO.def hε
    filter_upwards [hl, hh, self_mem_nhdsWithin] with u h1 h2 hu
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu.1), smul_eq_mul] at h1 h2
    exact ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h2).1]⟩
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have hba : 0 < R.b - R.a := sub_pos.2 R.lt
  refine ⟨ρ, hρ, min δ₂ (R.b - R.a) / (2 * w₀ 0), by positivity, fun w hw' => ?_⟩
  obtain ⟨k0, k1, k2, k3⟩ := hball hw'
  refine ⟨⟨k0, ?_, ?_⟩, fun τ hτ => ?_⟩
  · rw [lt_div_iff₀ k0]; nlinarith
  · rw [div_lt_iff₀ k0]; nlinarith
  have e0 : (planePoint R.a (R.lo R.a) + τ • w) 0 = R.a + τ * w 0 := by simp
  have e1 : (planePoint R.a (R.lo R.a) + τ • w) 1 = R.lo R.a + τ * w 1 := by simp
  obtain ⟨hτ0, hτ1⟩ := hτ
  rw [le_div_iff₀ (by linarith)] at hτ1
  have hτ' : τ * w 0 < min δ₂ (R.b - R.a) := by nlinarith
  have h00 : 0 < τ * w 0 := mul_pos hτ0 k0
  have hu : R.a + τ * w 0 ∈ Ioo R.a R.b :=
    ⟨by linarith, by linarith [min_le_right δ₂ (R.b - R.a)]⟩
  obtain ⟨n1, n2⟩ := hsub (show R.a + τ * w 0 ∈ ball R.a δ₂ ∩ Icc R.a R.b from
    ⟨by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos h00]
        linarith [min_le_left δ₂ (R.b - R.a)], Ioo_subset_Icc_self hu⟩)
  rw [add_sub_cancel_left] at n1 n2
  refine ⟨e0 ▸ hu, ?_⟩
  rw [e0, e1]
  constructor <;> nlinarith

/-- A condition that holds near each point of a compact set of the plane holds uniformly near
it. -/
lemma exists_margin {T : Set ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hT : IsCompact T)
    (hP : ContinuousOn P T) {G : Set (EuclideanSpace ℝ (Fin 2))} (h : ∀ t ∈ T, G ∈ 𝓝 (P t)) :
    ∃ η > 0, ∀ t ∈ T, ∀ z, ‖z - P t‖ ≤ η → z ∈ G := by
  obtain ⟨η, hη, hsub⟩ := (hT.image_of_continuousOn hP).exists_cthickening_subset_open
    (isOpen_interior (s := G)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (h t ht))
  exact ⟨η, hη, fun t ht z hz => interior_subset (hsub
    (mem_cthickening_of_dist_le z (P t) η _ (mem_image_of_mem _ ht) (by rwa [dist_eq_norm])))⟩

end Canon.MarkedSurface.GraphRegion

end
