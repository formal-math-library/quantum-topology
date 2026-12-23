import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.CutTangent
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep

/-!
# Strands at a cut, seen from the pieces

Where strands cross a cut transversally, the lifts of their positions to a piece meet the boundary
of the piece transversally, and a lift that arrives there does not leave at the same point.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {ι : Type*} {b : ι → LevelBand S.punctured}
  (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
include hb hcuts

omit hb in
/-- A point on a cut is an interior point. -/
lemma isInteriorPoint_of_notMem_offCut {x : S.punctured} (hx : x ∉ G.offCut) :
    (𝓡∂ 2).IsInteriorPoint x := by
  by_contra hn
  exact hx (hcuts x fun e he => hn ((b e).isInteriorPoint ((b e).strip_subset_range 0 0 he)))

/-- Near a point on a cut all cuts lie on the zero line of one band. -/
lemma exists_band_of_notMem_offCut {x : S.punctured} (hx : x ∉ G.offCut) :
    ∃ e, x ∈ (b e).strip 0 0 ∧ ∀ᶠ y in 𝓝 x, y ∉ G.offCut → (b e).level y = (b e).level x := by
  obtain ⟨e, he⟩ : ∃ e, x ∈ (b e).strip 0 0 := by
    by_contra h
    exact hx (hcuts x (not_exists.1 h))
  refine ⟨e, he, ?_⟩
  have h0 : ∀ {y}, y ∈ (b e).strip 0 0 → (b e).level y = 0 := fun hy =>
    le_antisymm ((b e).mem_strip.1 hy).2.2 ((b e).mem_strip.1 hy).2.1
  filter_upwards [(b e).isOpen_range.mem_nhds ((b e).strip_subset_range 0 0 he)] with y hy hyc
  obtain ⟨e', he'⟩ : ∃ e', y ∈ (b e').strip 0 0 := by
    by_contra h
    exact hyc (hcuts y (not_exists.1 h))
  rcases eq_or_ne e' e with rfl | hne
  · rw [h0 he', h0 he]
  · exact absurd hy ((hb hne).notMem_of_mem_left ((b e').strip_subset_range 0 0 he'))

omit hb hcuts in
/-- The level is differentiable on its band. -/
lemma mdifferentiableAt_level {e : ι} {x : S.punctured} (hx : x ∈ (b e).range) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) (b e).level x := by
  obtain ⟨q, rfl⟩ := hx
  exact ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp _
    (contMDiffAt_invFun (b e).contMDiff (b e).isOpenEmbedding
      ((b e).bijective_mfderiv q))).mdifferentiableAt (by simp)

/-- A vector at a boundary point over a cut that is moved across the cut is transverse to the
boundary. -/
lemma apply_zero_ne_zero {k : Fin G.numPieces} {z : (G.piece k).punctured}
    (hz : (𝓡∂ 2).IsBoundaryPoint z) (hcut : G.proj k z ∉ G.offCut)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ e, G.proj k z ∈ (b e).strip 0 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e).level (G.proj k z)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z v) ≠ (0 : ℝ)) :
    v 0 ≠ 0 := fun h => by
  obtain ⟨e, he, hev⟩ := exists_band_of_notMem_offCut hb hcuts hcut
  exact hv e he (G.mfderiv_mfderiv_proj_eq_zero hz (isInteriorPoint_of_notMem_offCut hcuts hcut)
    (mdifferentiableAt_level ((b e).strip_subset_range 0 0 he)) hev v h)

omit hb hcuts in
/-- A transverse strand moves across the zero line. -/
lemma mfderiv_level_ne_zero {n m : ℕ} {γ : Strands S.punctured n m} (hT : IsTangle γ) {e : ι}
    (hγ : IsTransverseAt (b e) 0 γ) {c : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ innerTimes c)
    (he : (γ c t).proj.1 ∈ (b e).strip 0 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e).level (γ c t).proj.1
      (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun s => (γ c s).proj.1) t (1 : ℝ)) ≠ (0 : ℝ) := by
  have hr := (b e).strip_subset_range 0 0 he
  have hc : DifferentiableAt ℝ (fun u => ((b e).coords (γ c u)).1) t :=
    ((b e).contDiffAt_coords_comp (hT.contMDiffAt ht) hr).differentiableAt (by simp) |>.fst
  have hpos : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s => (γ c s).proj.1) t :=
    (contMDiffAt_fst.comp t (contMDiffAt_proj_comp (hT.contMDiffAt ht))).mdifferentiableAt
      (n := ∞) (by simp)
  have h1 := hγ c t (innerTimes_subset_times c ht) he
  rw [coordVelocity, show (deriv (fun u => ((b e).coords (γ c u)).1) t).1 =
    deriv (fun u => (b e).level (γ c u).proj.1) t from
      ((hasFDerivAt_fst.comp_hasDerivAt t hc.hasDerivAt).deriv).symm] at h1
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, show (fun u => (b e).level (γ c u).proj.1) =
    (b e).level ∘ fun u => (γ c u).proj.1 from rfl,
    mfderiv_comp t (mdifferentiableAt_level hr) hpos] at h1
  exact h1

omit hb hcuts in
/-- A curve in a piece leaves the boundary inwards and arrives at it outwards. -/
lemma velocity_sign {k : Fin G.numPieces} {g : ℝ → (G.piece k).punctured} {u : ℝ}
    (hu : u = 0 ∨ u = 1) (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) u)
    (hb : (𝓡∂ 2).IsBoundaryPoint (g u)) :
    (u = 0 → 0 ≤ (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) u (1 : ℝ)) 0) ∧
    (u = 1 → (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) u (1 : ℝ)) 0 ≤ 0) := by
  set f := fun t => extChartAt (𝓡∂ 2) (g u) (g t)
  set h := fun t => f t 0
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2),
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) u (1 : ℝ) = v := ⟨_, rfl⟩
  rw [hv]
  obtain ⟨L, hL, hLv⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt f L (Icc 0 1) u ∧ L 1 = v := by
    have h2 := hg.hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
      comp_id, id_eq] at h2
    exact ⟨_, h2, hv⟩
  have hd0 : HasDerivWithinAt h (v 0) (Icc 0 1) u :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt u (hLv ▸ hL.hasDerivWithinAt)
  have h0 : h u = 0 := extChartAt_zero_of_isBoundaryPoint hb
  have hnn : ∀ t, 0 ≤ h t := fun t => (chartAt (EuclideanHalfSpace 2) (g u) (g t)).2
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hd0
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {u}] u).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {u} := fun t ht => ⟨Ioo_subset_Icc_self ht, fun e => by
      rcases hu with h | h <;> rw [show t = u from e, h] at ht <;>
        [exact lt_irrefl _ ht.1; exact lt_irrefl _ ht.2]⟩
    refine closure_mono hsub ?_
    rw [closure_Ioo zero_ne_one]
    rcases hu with rfl | rfl <;> simp
  refine ⟨fun e => ge_of_tendsto hs ?_, fun e => le_of_tendsto hs ?_⟩ <;>
    filter_upwards [self_mem_nhdsWithin] with t ht <;>
    rw [slope_def_field, h0, sub_zero] <;> subst e
  · exact div_nonneg (hnn t) (by linarith [ht.1.1])
  · exact div_nonpos_of_nonneg_of_nonpos (hnn t) (by linarith [ht.1.2])

end Canon.SurfaceGluing

end
