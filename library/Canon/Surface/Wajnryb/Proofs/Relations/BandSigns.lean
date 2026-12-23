/-
The orientation of bands of the standard surface over the upper sheet.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardBands
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.UpperSheet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bands over the upper sheet

A band is positively oriented for the orientation of the standard surface given by its collar if
over one flat point of the upper sheet its horizontal projection has positive Jacobian. The bands
about the circles over the gaps, with the signs of their coordinates, are so.

## Main results

* `Canon.StandardSurface.isOrientationPreserving_of_plane`: the criterion.
* `Canon.StandardSurface.isOrientationPreserving_of_gapSigns`: bands about circles over gaps.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g k : ℕ} {e : ℝ × ℝ → Surface g}

/-- A band with positive horizontal Jacobian at a flat point of the upper sheet is positive. -/
theorem isOrientationPreserving_of_plane (he : IsAnnularBand (𝓡 2) e) {q : ℝ × ℝ}
    (hz : 0 < incl (e q) 2) (hflat : profile g =ᶠ[𝓝 (incl (e q))] fun _ => edge)
    (hdet : 0 < LinearMap.det (fderiv ℝ (plane ∘ e) q).toLinearMap) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e := by
  have h : PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g) e q := by
    refine (preservesOrientationAt_plane hz hflat).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation planeOrientation
    rw [differential, mfderiv_eq_fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet
  exact fun p => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y)
    (mem_univ q) h (mem_univ p)

/-- A function above its value to the right of a point has derivative at least zero there. -/
theorem hasDerivAt_nonneg_of_eventually_le {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a)
    (h : ∀ᶠ u in 𝓝[>] a, f a ≤ f u) : 0 ≤ f' := by
  refine ge_of_tendsto (hf.tendsto_slope.mono_left
    (nhdsWithin_mono a fun u (hu : u ∈ Ioi a) => ne_of_gt (show a < u from hu))) ?_
  filter_upwards [h, self_mem_nhdsWithin] with u hu hau
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 (le_of_lt hau))

/-- **Bands about circles over gaps.** A band whose coordinates have the signs of those of the
circle over a gap, the second horizontal one that of the height in the band, is positive. -/
theorem isOrientationPreserving_of_gapSigns (he : IsAnnularBand (𝓡 2) e) (hk : k ≤ g)
    (hs : ∀ u t, SignType.sign (incl (e (u, t)) 1) = SignType.sign t ∧
        SignType.sign (incl (e (u, t)) 2) = SignType.sign (Real.sin (2 * π * u)) ∧
        SignType.sign (gapCentre k - incl (e (u, t)) 0) =
          SignType.sign (Real.cos (2 * π * u))) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e := by
  have hsin : Real.sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hz : 0 < incl (e (1 / 4, 0)) 2 := sign_eq_one_iff.1 (by
    rw [(hs _ _).2.1, hsin, sign_one])
  have hx : ∀ t, incl (e (1 / 4, t)) 0 = gapCentre k := fun t => by
    have h := (hs (1 / 4) t).2.2
    rw [hcos, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h
    exact h.symm
  have hy : ∀ u, incl (e (u, 0)) 1 = 0 := fun u => sign_eq_zero_iff.1 (by
    rw [(hs u 0).1, sign_zero])
  have hflat : profile g =ᶠ[𝓝 (incl (e (1 / 4, 0)))] fun _ => edge := by
    have hkR : (k : ℝ) ≤ g := by exact_mod_cast hk
    have hF : ∀ j, 1 / 2 < factor g j (incl (e (1 / 4, 0))) := fun j => by
      obtain ⟨p, hp⟩ : ∃ p, incl (e (1 / 4, 0)) = p := ⟨_, rfl⟩
      have h0 := hx 0
      have h1 := hy (1 / 4)
      rw [hp] at h0 h1 ⊢
      rcases j with _ | i
      · simp [factor, h0, h1, gapCentre]
        nlinarith [k.cast_nonneg (α := ℝ)]
      · simp [factor, h0, h1, gapCentre]
        rcases Nat.lt_or_ge (i : ℕ) k with h | h
        · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
          nlinarith
        · have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
          nlinarith
    filter_upwards [eventually_all.2 fun j =>
        ((contDiff_factor g j).continuous.continuousAt).eventually
      (eventually_gt_nhds (hF j))] with a ha
    exact profile_eq_edge fun j => (ha j).le
  refine isOrientationPreserving_of_plane he hz hflat ?_
  set f : ℝ × ℝ → ℝ × ℝ := plane ∘ e with hf
  set L := fderiv ℝ f (1 / 4, 0) with hL
  have hd : DifferentiableAt ℝ f (1 / 4, 0) :=
    (contMDiff_plane.comp he.contMDiff).contDiff.differentiable (by simp) _
  have hu : HasDerivAt (fun u : ℝ => f (u, 0)) (L (1, 0)) (1 / 4) :=
    hd.hasFDerivAt.comp_hasDerivAt (1 / 4 : ℝ)
      ((hasDerivAt_id' (1 / 4 : ℝ)).prodMk (hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)))
  have ht : HasDerivAt (fun t : ℝ => f (1 / 4, t)) (L (0, 1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
  have h10 : (L (1, 0)).2 = 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt (1 / 4 : ℝ) hu).unique
      ((hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (f₁ := fun u => (plane (e (u, 0))).2) (.of_forall fun u => hy u))
  have h01 : (L (0, 1)).1 = 0 :=
    (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) ht).unique
      ((hasDerivAt_const (0 : ℝ) (gapCentre k)).congr_of_eventuallyEq
        (f₁ := fun t => (plane (e (1 / 4, t))).1) (.of_forall fun t => hx t))
  have h1 : 0 ≤ (L (1, 0)).1 := by
    refine hasDerivAt_nonneg_of_eventually_le (hasFDerivAt_fst.comp_hasDerivAt (1 / 4 : ℝ) hu) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 3 / 4 by norm_num)] with u hu
    show incl (e (1 / 4, 0)) 0 ≤ incl (e (u, 0)) 0
    rw [hx]
    have hc : Real.cos (2 * π * u) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [hu.1, Real.pi_pos]) (by nlinarith [hu.2, Real.pi_pos])
    have := sign_eq_neg_one_iff.1 ((hs u 0).2.2.trans (sign_neg hc))
    linarith
  have h2 : 0 ≤ (L (0, 1)).2 := by
    refine hasDerivAt_nonneg_of_eventually_le (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) ht) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show incl (e (1 / 4, 0)) 1 ≤ incl (e (1 / 4, t)) 1
    rw [hy]
    exact (sign_eq_one_iff.1 ((hs _ t).1.trans (sign_pos (show (0 : ℝ) < t from ht)))).le
  have hinj : Function.Injective L := by
    rw [hL, hf, ← mfderiv_eq_fderiv, mfderiv_comp _ (contMDiff_plane.mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))]
    exact ((preservesOrientationAt_plane hz hflat).bijective.comp (he.bijective_mfderiv _)).1
  have hne : ∀ v, v ≠ 0 → L v ≠ 0 := fun v hv h => hv (hinj (by rw [h, map_zero]))
  have p1 : 0 < (L (1, 0)).1 :=
    h1.lt_of_ne fun h => hne (1, 0) (by simp) (Prod.ext h.symm h10)
  have p2 : 0 < (L (0, 1)).2 :=
    h2.lt_of_ne fun h => hne (0, 1) (by simp) (Prod.ext h01 h.symm)
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h10, h01]
  exact mul_pos p1 p2

end Canon.StandardSurface

end
