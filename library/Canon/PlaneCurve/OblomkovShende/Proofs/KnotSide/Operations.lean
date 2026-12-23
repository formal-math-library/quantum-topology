/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem

/-!
# Translations of root systems

Moving all the roots by one function of `x` moves the points of the small loops by one vector.
This does not change the braid.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.translate`: all roots moved by the function `g`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.translate`: the braid of a translate.
-/

open scoped ContDiff Topology
open Filter Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid

namespace RootSystem

variable {n : ℕ} (S : RootSystem n)

/-- All roots moved by one function of `x`, given as an invariant function of `T`. -/
def translate (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hs : ∀ᶠ T in 𝓝 (0 : ℂ),
    g (Complex.exp (2 * Real.pi / S.N * Complex.I) * T) = g T) : RootSystem n where
  N := S.N
  N_pos := S.N_pos
  root i T := S.root i T + g T
  perm := S.perm
  analyticAt i := (S.analyticAt i).fun_add hg
  shift i := by
    filter_upwards [S.shift i, hs] with T h h'
    rw [h, h']
  distinct i j hij := (S.distinct i j hij).mono fun _ h e => h (add_right_cancel e)

/-- The roots of a translate. -/
@[simp]
theorem translate_root (g : ℂ → ℂ) (hg hs) (i : Fin n) :
    (S.translate g hg hs).root i = fun T => S.root i T + g T :=
  rfl

/-- A translate keeps the ramification index. -/
@[simp]
theorem translate_N (g : ℂ → ℂ) (hg hs) : (S.translate g hg hs).N = S.N :=
  rfl

/-- The small loops of a translate are homotopic to those of the system. -/
theorem planeHomotopic_translate {δ r : ℝ} (g : ℂ → ℂ) (hg hs) (h : S.IsRadius δ)
    (hga : AnalyticOnNhd ℂ g (ball 0 δ))
    (hgs : ∀ T ∈ ball (0 : ℂ) δ, g (Complex.exp (2 * Real.pi / S.N * Complex.I) * T) = g T)
    (hr : 0 < r) (hrδ : r < δ) :
    PlaneHomotopic S.perm (S.loop r) ((S.translate g hg hs).loop r) := by
  have hl := S.isPlaneLoop_loop h hr hrδ
  have hmem : ∀ θ, S.param r θ ∈ ball (0 : ℂ) δ := fun θ =>
    mem_ball_zero_iff.2 (by rwa [norm_param, abs_of_pos hr])
  have hgc : ContDiff ℝ ∞ fun θ => g (S.param r θ) :=
    contDiff_iff_contDiffAt.2 fun θ =>
      ((hga _ (hmem θ)).contDiffAt (n := ∞).restrict_scalars ℝ).comp θ
        (S.contDiff_param.comp ((contDiff_const (c := r)).prodMk contDiff_id)).contDiffAt
  refine ⟨fun u i θ => S.loop r i θ + (u : ℂ) * g (S.param r θ), fun i => ?_,
    fun u _ => ⟨fun i => ?_, fun θ a b e => hl.injective θ a b (add_right_cancel e),
      fun i θ => ?_⟩, ?_, ?_⟩
  · exact ((hl.contDiff i).comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hgc.comp contDiff_snd))
  · exact (hl.contDiff i).add (contDiff_const.mul hgc)
  · simp only [hl.shift, param_add_two_pi, hgs _ (hmem θ)]
  · funext i θ
    simp
  · funext i θ
    simp [loop, param]

/-- **A translation of the roots keeps the braid.** -/
theorem HasBraid.translate {β : BraidGroup n} (h : S.HasBraid β) (g : ℂ → ℂ) (hg hs) :
    (S.translate g hg hs).HasBraid β := by
  obtain ⟨δ₁, hδ₁⟩ := S.exists_isRadius
  obtain ⟨δ₂, hδ₂, hball⟩ := eventually_nhds_iff_ball.1 (hg.eventually_analyticAt.and hs)
  have hδ := hδ₁.mono S (lt_min hδ₁.pos hδ₂) (min_le_left δ₁ δ₂)
  have hsub : ball (0 : ℂ) (min δ₁ δ₂) ⊆ ball 0 δ₂ := ball_subset_ball (min_le_right _ _)
  filter_upwards [h, Ioo_mem_nhdsGT hδ.pos] with r hβ hr
  exact hβ.of_homotopic (S.planeHomotopic_translate g hg hs hδ
    (fun T hT => (hball T (hsub hT)).1) (fun T hT => (hball T (hsub hT)).2) hr.1 hr.2)

end RootSystem

end SkeinStructure.PlaneCurve
