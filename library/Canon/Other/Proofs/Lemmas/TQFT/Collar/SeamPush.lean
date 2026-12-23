import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Manifold.ProductSlide
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Compact sets carried off the first part of a composite

A compact set of a composite of two bordisms that meets the first part only in the collar of the
seam is carried into the second part by a diffeomorphism that is the identity near the boundary:
a slide along the seam.

## Main results

* `Canon.Bordism.exists_diffeomorph_off_first`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold

variable {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y) (V : Bordism Y Z)

/-- A compact set of a composite that meets the first part only in the seam is carried into the
second part by an orientation preserving diffeomorphism fixed near the boundary. -/
theorem exists_diffeomorph_off_first [Nonempty Y.carrier] {K : Set (W.comp V).carrier}
    (hK : IsCompact K) (hsub : K ∩ range (W.gluing V).inl ⊆ range (W.gluing V).seam) :
    ∃ Φ : (W.comp V).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (W.comp V).carrier,
      IsOrientationPreserving (W.comp V).orientation (W.comp V).orientation Φ ∧
      (∀ z ∈ (collarModel 2).boundary (W.comp V).carrier, Φ =ᶠ[𝓝 z] id) ∧
      Φ '' K ⊆ (W.gluing V).inr '' (W.gluing V).away₂ := by
  set G := W.gluing V
  have hclosed : IsClosed (range G.inl) := (isCompact_range G.continuous_inl).isClosed
  have hcpt : IsCompact (G.seam ⁻¹' (K ∩ range G.inl)) :=
    G.isOpenEmbedding_seam.isInducing.isCompact_preimage' (hK.inter_right hclosed) hsub
  obtain ⟨b, hb⟩ := (hcpt.image continuous_snd).bddBelow
  set a := min b (-1)
  have ha : a ≤ -1 := min_le_right _ _
  obtain ⟨h, hh, hh', hfix, hval⟩ := exists_increasing_fixed_outside 0 ![a] ![1 / 2]
    (Subsingleton.strictMono (α := Fin 1) _) (Subsingleton.strictMono (α := Fin 1) _)
    (l := a - 1) (r := 1)
    (fun i => ⟨by fin_cases i; simp, by fin_cases i; simp; linarith⟩)
    (fun i => ⟨by fin_cases i; simp; linarith, by fin_cases i; simp; norm_num⟩)
  obtain ⟨Φ, hΦψ, hΦC, hΦo⟩ := exists_diffeomorph_slide G.isOpenEmbedding_seam
    G.isLocalDiffeomorph_seam.contMDiff
    (fun p => ((G.isLocalDiffeomorph_seam p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    hh hh' hfix (W.comp V).orientation
  refine ⟨Φ, hΦo, fun z hz => ?_, ?_⟩
  · have hz' : z ∉ G.seam '' (univ ×ˢ Icc (a - 1) 1) := fun ⟨p, _, hp⟩ => by
      have hb : (collarModel 2).IsBoundaryPoint z := hz
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← hp] at hb
      exact hb (G.isInteriorPoint_seam p)
    filter_upwards [((isCompact_univ.prod (isCompact_Icc (a := a - 1) (b := 1))).image
      G.continuous_seam).isClosed.isOpen_compl.mem_nhds hz'] with x hx
    exact hΦC x hx
  rintro _ ⟨k, hk, rfl⟩
  have hseam : ∀ q, G.seam q = k → a ≤ q.2 → Φ k ∈ G.inr '' G.away₂ := fun q hq hqa => by
    have hpos : 0 < h q.2 := (by
      rw [show h a = 1 / 2 from hval 0]
      norm_num : (0 : ℝ) < h a).trans_le ((strictMono_of_deriv_pos hh').monotone hqa)
    rw [← hq, hΦψ, G.seam_of_nonneg hpos.le]
    refine mem_image_of_mem _ fun ⟨y, hy⟩ => ?_
    have h3 := congrArg halfLineCoord (Prod.ext_iff.1 (G.injective₂ hy)).2
    rw [halfLineCoord_mk, max_eq_left hpos.le, halfLineCoord_eq_zero.2 rfl] at h3
    exact hpos.ne h3
  by_cases hs : k ∈ range G.seam
  · obtain ⟨q, hq⟩ := hs
    rcases le_or_gt q.2 0 with hq0 | hq0
    · refine hseam q hq ((min_le_left _ _).trans (hb ⟨q, ⟨?_, ?_⟩, rfl⟩))
      · exact hq ▸ hk
      · rw [G.seam_of_nonpos hq0]; exact mem_range_self _
    · exact hseam q hq (by linarith)
  · rcases G.exists_inl_or_inr k with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact absurd (hsub ⟨hk, w, hw⟩) hs
    · refine ⟨w, fun ⟨y, hy⟩ => hs ⟨(y, 0), ?_⟩,
        hw.trans (hΦC _ fun ⟨p, _, hp⟩ => hs ⟨p, hp⟩).symm⟩
      rw [G.seam_of_nonneg le_rfl, ← hw, ← hy, halfLineMk_of_nonpos le_rfl]

end Canon.Bordism

end
