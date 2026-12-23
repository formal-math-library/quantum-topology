/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Surface

/-!
# A smooth structure on the open collar extension of a three-manifold

The extension of a three-manifold with boundary by an open collar has a smooth structure in which
the height of the collar is a coordinate far out along it.

Route: a smooth atlas of the boundary surface times the line gives charts along the collar, and
the smooth structure is extended from there over a compact exhaustion.

## Main results

* `Manifold3.exists_smoothStructure_collarExtension`
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- The coordinates `(1 - height, point of the plane)` of a point of the collar. -/
private def collarCoord : ℂ × ℝ ≃ₜ E3 where
  toFun p := !₂[1 - p.2, p.1.re, p.1.im]
  invFun v := (⟨v 1, v 2⟩, 1 - v 0)
  left_inv p := by simp
  right_inv v := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := by
    have h : Continuous fun v : E3 => ((v 1, v 2), 1 - v 0) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.prodMap continuous_id).comp h

private theorem contDiff_collarCoord : ContDiff ℝ ∞ collarCoord := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub contDiff_snd
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst

private theorem contDiff_collarCoord_symm : ContDiff ℝ ∞ collarCoord.symm := by
  have h : ContDiff ℝ ∞ fun v : E3 => ((v 1, v 2), 1 - v 0) := by fun_prop
  exact (Complex.equivRealProdCLM.symm.contDiff.prodMap contDiff_id).comp h

open Classical in
/-- A chart of the boundary times the height, on the attached collar. -/
private def collarChart (χ : OpenPartialHomeomorph (manifoldBoundary 3 M) ℂ)
    (b₀ : manifoldBoundary 3 M) : OpenPartialHomeomorph (OpenCollarExtension 3 M) E3 where
  toFun z := collarCoord
    (χ (if hz : z.1.1 ∈ manifoldBoundary 3 M then ⟨z.1.1, hz⟩ else b₀), z.1.2)
  invFun v := ⟨((χ.symm (collarCoord.symm v).1 : M), max (collarCoord.symm v).2 0),
    Or.inr ⟨(χ.symm (collarCoord.symm v).1).2, le_max_right _ _⟩⟩
  source := {z | 0 < z.1.2 ∧ z.1.1 ∈ (Subtype.val '' χ.source : Set M)}
  target := collarCoord.symm ⁻¹' (χ.target ×ˢ Ioi 0)
  map_source' := by
    rintro z ⟨hz, b, hb, hbz⟩
    have hzb : z.1.1 ∈ manifoldBoundary 3 M := hbz ▸ b.2
    simp only [mem_preimage, Homeomorph.symm_apply_apply, dif_pos hzb, mem_prod, mem_Ioi]
    exact ⟨χ.map_source ((Subtype.ext hbz.symm : (⟨z.1.1, hzb⟩ : manifoldBoundary 3 M) = b) ▸ hb),
      hz⟩
  map_target' := by
    rintro v ⟨hv, ht⟩
    exact ⟨lt_max_of_lt_left ht, _, χ.map_target hv, rfl⟩
  left_inv' := by
    rintro z ⟨hz, b, hb, hbz⟩
    have hzb : z.1.1 ∈ manifoldBoundary 3 M := hbz ▸ b.2
    simp only [Homeomorph.symm_apply_apply, dif_pos hzb]
    have : (⟨z.1.1, hzb⟩ : manifoldBoundary 3 M) = b := Subtype.ext hbz.symm
    refine Subtype.ext (Prod.ext ?_ (max_eq_left hz.le))
    show ((χ.symm (χ ⟨z.1.1, hzb⟩) : manifoldBoundary 3 M) : M) = z.1.1
    rw [this, χ.left_inv hb, hbz]
  right_inv' := by
    rintro v ⟨hv, ht⟩
    simp only [dif_pos (χ.symm (collarCoord.symm v).1).2, Subtype.coe_eta, χ.right_inv hv,
      max_eq_left (le_of_lt (mem_Ioi.1 ht)), Prod.mk.eta, Homeomorph.apply_symm_apply]
  open_source := by
    obtain ⟨O, hO, hOχ⟩ := isOpen_induced_iff.1 χ.open_source
    convert (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (continuous_snd.comp continuous_subtype_val)).inter
      (hO.preimage (continuous_fst.comp continuous_subtype_val)) using 1
    ext z
    refine and_congr_right fun (hz : 0 < z.1.2) => ?_
    have hzb : z.1.1 ∈ manifoldBoundary 3 M :=
      z.2.elim (fun h => absurd h hz.ne') And.left
    rw [← hOχ]
    exact ⟨fun ⟨b, hb, hbz⟩ => show z.1.1 ∈ O from hbz ▸ (hb : (b : M) ∈ O),
      fun hO' => ⟨⟨_, hzb⟩, hO', rfl⟩⟩
  open_target := (χ.open_target.prod isOpen_Ioi).preimage collarCoord.symm.continuous
  continuousOn_toFun := by
    refine collarCoord.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
      (continuous_snd.comp continuous_subtype_val).continuousOn)
    refine χ.continuousOn.comp (IsInducing.subtypeVal.continuousOn_iff.2 ?_) ?_
    · refine (continuous_fst.comp continuous_subtype_val).continuousOn.congr fun z hz => ?_
      obtain ⟨-, b, hb, hbz⟩ := hz
      simp [dif_pos (show z.1.1 ∈ manifoldBoundary 3 M from hbz ▸ b.2)]
    · rintro z ⟨-, b, hb, hbz⟩
      beta_reduce
      rw [dif_pos (show z.1.1 ∈ manifoldBoundary 3 M from hbz ▸ b.2)]
      convert hb using 1
      exact Subtype.ext hbz.symm
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.prodMk ?_ ?_)
    · exact continuous_subtype_val.comp_continuousOn (χ.continuousOn_symm.comp
        (continuous_fst.comp collarCoord.symm.continuous).continuousOn fun v hv => hv.1)
    · exact ((continuous_snd.comp collarCoord.symm.continuous).max continuous_const).continuousOn

private theorem contDiffAt_collarChart_comp_symm
    {χ χ' : OpenPartialHomeomorph (manifoldBoundary 3 M) ℂ}
    {b₀ b₀' : manifoldBoundary 3 M} {z : OpenCollarExtension 3 M}
    (hz : z ∈ (collarChart χ b₀).source) (hz' : z ∈ (collarChart χ' b₀').source)
    (h : ∀ b ∈ χ.source, b ∈ χ'.source → ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (χ b)) :
    ContDiffAt ℝ ∞ (collarChart χ' b₀' ∘ (collarChart χ b₀).symm) (collarChart χ b₀ z) := by
  obtain ⟨ht, b, hb, hbz⟩ := hz
  obtain ⟨-, b', hb', hbz'⟩ := hz'
  obtain rfl : b' = b := Subtype.ext (hbz'.trans hbz.symm)
  set v := collarChart χ b₀ z
  have hv : (collarCoord.symm v).1 = χ b' := by
    simp [v, collarChart, dif_pos (show z.1.1 ∈ manifoldBoundary 3 M from hbz ▸ b'.2),
      show (⟨z.1.1, hbz ▸ b'.2⟩ : manifoldBoundary 3 M) = b' from Subtype.ext hbz.symm]
  have h1 : ContDiffAt ℝ ∞ (fun w : E3 => ((χ' ∘ χ.symm) (collarCoord.symm w).1,
      (collarCoord.symm w).2)) v :=
    ((hv.symm ▸ h b' hb hb').comp v (contDiff_fst.comp contDiff_collarCoord_symm).contDiffAt
      ).prodMk (contDiff_snd.comp contDiff_collarCoord_symm).contDiffAt
  refine (contDiff_collarCoord.contDiffAt.comp v h1).congr_of_eventuallyEq ?_
  filter_upwards [(collarChart χ b₀).open_target.mem_nhds
    ((collarChart χ b₀).map_source ⟨ht, b', hb, hbz⟩)] with w hw
  simp [collarChart,
    max_eq_left (le_of_lt (mem_Ioi.1 hw.2))]

/-- **A smooth structure adapted to the collar.** The open collar extension of a three-manifold
with boundary has a smooth structure in which, about every point at height one, some chart has
one minus the height as its first coordinate. -/
theorem exists_smoothStructure_collarExtension (h : IsTopologicalManifoldWithBoundary 3 M) :
    ∃ cs : ChartedSpace E3 (OpenCollarExtension 3 M),
      letI := cs
      IsManifold (𝓡 3) ∞ (OpenCollarExtension 3 M) ∧
        ∀ z : OpenCollarExtension 3 M, z.1.2 = 1 →
          ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (OpenCollarExtension 3 M), z ∈ φ.source ∧
            ∀ q ∈ φ.source, φ q 0 = 1 - q.1.2 := by
  classical
  have := h.t2Space
  have := h.secondCountable
  have := h.locallyCompactSpace
  have : LocallyCompactSpace (manifoldBoundary 3 M) :=
    isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨𝒜, h𝒜, hcov⟩ :=
    exists_isSmoothFamily_cover (DehnLemma.hasPlaneCharts_manifoldBoundary h)
  let := OpenCollarExtension.chartedSpace h
  have : SecondCountableTopology (OpenCollarExtension 3 M) :=
    IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace (OpenCollarExtension 3 M) := ChartedSpace.locallyCompactSpace E3 _
  let P : Set (OpenPartialHomeomorph (OpenCollarExtension 3 M) E3) :=
    {e | ∃ χ ∈ 𝒜, ∃ b₀, e = collarChart χ b₀}
  have hP : SmoothlyRelated P P univ := by
    rintro _ ⟨χ, hχ, b₀, rfl⟩ _ ⟨χ', hχ', b₀', rfl⟩ z - hz hz'
    exact ⟨contDiffAt_collarChart_comp_symm hz hz' fun b hb hb' =>
        (h𝒜 χ' hχ' b hb' χ hχ hb).contDiffAt,
      contDiffAt_collarChart_comp_symm hz' hz fun b hb hb' =>
        (h𝒜 χ hχ b hb' χ' hχ' hb).contDiffAt⟩
  let ht : OpenCollarExtension 3 M → ℝ := fun z => z.1.2
  have htc : Continuous ht := continuous_snd.comp continuous_subtype_val
  have hPcov : ∀ z : OpenCollarExtension 3 M, 0 < ht z → ∃ e ∈ P, z ∈ e.source := by
    intro z hz
    have hzb : z.1.1 ∈ manifoldBoundary 3 M := z.2.elim (fun h0 => absurd h0 hz.ne') And.left
    obtain ⟨χ, hχ, hb⟩ := hcov ⟨_, hzb⟩
    exact ⟨_, ⟨χ, hχ, ⟨_, hzb⟩, rfl⟩, hz, _, hb, rfl⟩
  obtain ⟨F, hF, hFcov, hPF⟩ := exists_smoothCharts_extend
    (fun z => ⟨chartAt E3 z, mem_chart_source E3 z⟩) hP htc (show (0 : ℝ) < 1 / 2 by norm_num)
    hPcov
  obtain ⟨cs, hcs, hatlas⟩ := exists_chartedSpace_of_smoothCharts hF hFcov
  refine ⟨cs, hcs, fun z hz => ?_⟩
  obtain ⟨e, he, hze⟩ := hPcov z (by simp [ht, hz])
  refine ⟨e.restrOpen _ (isOpen_lt continuous_const htc : IsOpen {q | 1 / 2 < ht q}),
    IsManifold.subset_maximalAtlas (hatlas.ge (hPF (mem_image_of_mem _ he))),
    ⟨hze, by simp [ht, hz]; norm_num⟩, fun q _ => ?_⟩
  obtain ⟨χ, -, b₀, rfl⟩ := he
  rfl

end Manifold3

end
