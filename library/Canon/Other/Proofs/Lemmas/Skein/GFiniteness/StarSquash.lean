import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarCube

/-!
# Coordinates of a star moved near the bottom face

The coordinates of a star precomposed with a motion supported in small balls about points of the
bottom face, and with a squash of space that leaves the cube alone, are a positive embedding of
space into a slightly larger ball.

## Main definitions

* `Canon.Skein.StarCube.squashDepth`

## Main statements

* `Canon.Skein.StarCube.isPositiveEmbedding_comp_squashDepth`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StarCube

/-- Space squashed along the vertical axis of the drawing into `|z₁| < 1 + e`, left alone where
`|z₁| ≤ 1 + e / 4`. -/
def squashDepth (e : ℝ) (z : Space) : Space :=
  !₂[z 0, GraphSplitting.squashTo (1 + e / 4) (e / 4) (z 1), z 2]

/-- The squash is smooth, injective and immersive, and keeps space above its depth. -/
lemma squashDepth_spec {e : ℝ} (he : 0 < e) :
    ContDiff ℝ ∞ (squashDepth e) ∧ Injective (squashDepth e) ∧
      (∀ p, Injective (fderiv ℝ (squashDepth e) p)) ∧ (∀ z, -1 - e ≤ squashDepth e z 1) ∧
      ∀ z : Space, |z 1| ≤ 1 + e / 4 → squashDepth e z = z := by
  set f := GraphSplitting.squashTo (1 + e / 4) (e / 4) with hf
  have hs : ContDiff ℝ ∞ (squashDepth e) := contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))
    · exact GraphSplitting.contDiff_squashTo.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3)))
    · exact contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))
  refine ⟨hs, fun p q hpq => ?_, fun p => ?_, fun z => ?_, fun z hz => ?_⟩
  · have hi : ∀ i, squashDepth e p i = squashDepth e q i := fun i => by rw [hpq]
    ext i
    fin_cases i
    exacts [hi 0, GraphSplitting.squashTo_injective (a := 1 + e / 4) (δ := e / 4) (by linarith)
      (hi 1), hi 2]
  · have hc : ∀ i v, fderiv ℝ (squashDepth e) p v i =
        fderiv ℝ (fun z => squashDepth e z i) p v := fun i v =>
      (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
        ((hs.differentiable (by simp)) p).hasFDerivAt).fderiv v).symm
    have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have e1 : HasFDerivAt (fun z : Space => squashDepth e z 1)
        (deriv f (p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
      (GraphSplitting.contDiff_squashTo.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt
        (f := fun z : Space => z 1) p (hp 1)
    rw [injective_iff_map_eq_zero]
    intro v hv
    have c0 : (0 : ℝ) = v 0 := by
      have h := hc 0 v
      rw [hv] at h
      simpa [squashDepth, (hp 0).fderiv] using h
    have c1 : (0 : ℝ) = deriv f (p 1) * v 1 := by
      have h := hc 1 v
      rw [hv, e1.fderiv] at h
      simpa using h
    have c2 : (0 : ℝ) = v 2 := by
      have h := hc 2 v
      rw [hv] at h
      simpa [squashDepth, (hp 2).fderiv] using h
    ext i
    fin_cases i
    exacts [c0.symm, (mul_eq_zero.1 c1.symm).resolve_left
      (GraphSplitting.deriv_squashTo_pos (by linarith) (p 1)).ne', c2.symm]
  · have := (abs_lt.1 (GraphSplitting.abs_squashTo_lt (a := 1 + e / 4) (δ := e / 4) (by linarith)
      (by linarith) (z 1))).1
    simp [squashDepth]
    linarith
  · ext i
    fin_cases i <;> simp [squashDepth,
      GraphSplitting.squashTo_eq_self (a := 1 + e / 4) (δ := e / 4) (by linarith) hz]

/-- The coordinates of a star, moved in small balls about points of the bottom face and squashed,
are a positive embedding of space into a slightly larger ball. -/
theorem isPositiveEmbedding_comp_squashDepth {ι : Type*} {θ R L e r : ℝ} {P : ι → Space}
    {g : Space → Space} (hR : 0 < R) (hL : 0 < L) (he : e = 1 / (200 * L)) (hr : 0 < r)
    (hre : r ≤ e) (hr1 : r < 1) (hP : ∀ i, |P i 0| ≤ 1 ∧ P i 1 = -1) (hgs : ContDiff ℝ ∞ g)
    (hgi : Injective g) (hgd : ∀ z, Injective (fderiv ℝ g z))
    (hgout : ∀ z, (∀ i, z ∉ closedBall (P i) r) → g z = z) :
    IsPositiveEmbedding (standardOrientation 3) (starCoord θ R L ∘ g ∘ squashDepth e) ∧
      ∀ z, ‖starCoord θ R L (g (squashDepth e z))‖ < 41 / 40 * R := by
  have he0 : 0 < e := he ▸ by positivity
  obtain ⟨hqs, hqi, hqd, hqlow, hqid⟩ := squashDepth_spec he0
  refine ⟨?_, fun z => norm_starCoord_lt_of_exp_le θ hR ?_⟩
  · have hG : ContDiff ℝ ∞ (g ∘ squashDepth e) := hgs.comp hqs
    have hstar := isPositiveEmbedding_starCoord θ hR hL
    refine (isPositiveEmbedding_of_isOrientationPreserving (o := standardOrientation 3) hG.contMDiff
      (hgi.comp hqi) fun p => ?_).comp hstar.2.1 hstar.1.injective hstar.isOrientationPreserving
    have hinj : ∀ y, Injective (fderiv ℝ (g ∘ squashDepth e) y) := fun y => by
      rw [fderiv_comp y ((hgs.differentiable (by simp)) _) ((hqs.differentiable (by simp)) y)]
      exact (hgd _).comp (hqd y)
    have hbij : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) (g ∘ squashDepth e) y) := fun y => by
      rw [show differential (𝓡 3) (𝓡 3) (g ∘ squashDepth e) y = fderiv ℝ (g ∘ squashDepth e) y from
        Closure.differential_eq_fderiv _ _]
      exact ⟨hinj y, LinearMap.surjective_of_injective
        (f := (fderiv ℝ (g ∘ squashDepth e) y).toLinearMap) (hinj y)⟩
    have hev : g ∘ squashDepth e =ᶠ[𝓝 !₂[5, 0, 0]] id := by
      have c1 : ContinuousAt (fun z : Space => |z 1|) !₂[5, 0, 0] := by fun_prop
      have c0 : ContinuousAt (fun z : Space => z 0) !₂[5, 0, 0] := by fun_prop
      filter_upwards [c1.eventually_lt_const
        (show |(!₂[(5 : ℝ), 0, 0] : Space) 1| < 1 + e / 4 by simp; linarith),
        c0.eventually_const_lt (show (4 : ℝ) < (!₂[(5 : ℝ), 0, 0] : Space) 0 by simp; norm_num)]
        with z z1 z0
      show g (squashDepth e z) = z
      rw [hqid z z1.le]
      refine hgout z fun i hzi => ?_
      have h1 := (PiLp.norm_apply_le (p := 2) (z - P i) (0 : Fin 3)).trans
        ((dist_eq_norm z (P i)).symm.trans_le (mem_closedBall.1 hzi))
      simp at h1
      linarith [(abs_le.1 h1).2, (abs_le.1 (hP i).1).2]
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hG.contMDiff y).of_le (by simp)) (fun y _ => hbij y)
      (mem_univ !₂[5, 0, 0]) ?_ (mem_univ p)
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [show differential (𝓡 3) (𝓡 3) (g ∘ squashDepth e) !₂[5, 0, 0] = fderiv ℝ id !₂[5, 0, 0] by
      rw [← hev.fderiv_eq]; exact Closure.differential_eq_fderiv _ _, fderiv_id]
    simp
  · set y := squashDepth e z
    have hw : -1 - 2 * e ≤ g y 1 := by
      by_cases hy : ∃ i, g y ∈ closedBall (P i) r
      · obtain ⟨i, hi⟩ := hy
        have h1 := (PiLp.norm_apply_le (p := 2) (g y - P i) (1 : Fin 3)).trans
          ((dist_eq_norm (g y) (P i)).symm.trans_le (mem_closedBall.1 hi))
        simp [(hP i).2] at h1
        linarith [(abs_le.1 h1).1]
      · push Not at hy
        have h := hgi (hgout _ hy)
        rw [h]
        linarith [hqlow z]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h1 : L * (-(2 * e)) ≤ L * (g y 1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    have h2 : L * (-(2 * e)) = -(1 / 100) := by rw [he]; field_simp; ring
    linarith

end Canon.Skein.StarCube
