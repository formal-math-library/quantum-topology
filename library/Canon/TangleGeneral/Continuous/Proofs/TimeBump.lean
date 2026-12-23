import Canon.CobordismLow.Structured.Proofs.Generic.Bump
import Canon.TangleGeneral.Continuous.Proofs.TimeMove

/-!
# Universal small moves of the times over a window

Given a family without heights over a simplex, a window inside its boxes and a space of smooth
perturbations of the times with parameters in `ℝ^L`, there is one move of the times over the
simplex times `ℝ^L` which is trivial at the parameter zero, carries the family to a family and is
the perturbation itself near all points that it brings into the window, for small parameters.  It
does nothing outside a compact part of the boxes.

## Main results

* `TangleGeneral.Continuous.exists_timeBumpMove`.
-/

open Set Filter Canon Canon.Bordism HigherBord
open CobordismLow.Generic
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Continuous

/-- A continuous map of a normed space into a closed ball which fixes a smaller ball and vanishes
outside the ball. -/
theorem exists_vanishingClamp {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] {ε : ℝ}
    (hε : 0 < ε) : ∃ f : C → C, Continuous f ∧ (∀ c, ‖f c‖ ≤ 2 * ε) ∧
      (∀ c, ‖c‖ ≤ ε → f c = c) ∧ ∀ c, 2 * ε ≤ ‖c‖ → f c = 0 := by
  refine ⟨fun c ↦ max 0 (min 1 (2 - ‖c‖ / ε)) • c, by fun_prop, fun c ↦ ?_, fun c hc ↦ ?_,
    fun c hc ↦ ?_⟩
  · by_cases hc : ‖c‖ ≤ 2 * ε
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg c)
        (max_le zero_le_one (min_le_left _ _))).trans hc
    · have h : 2 - ‖c‖ / ε ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hε]
        exact (not_le.1 hc).le
      simp only [max_eq_left ((min_le_right _ _).trans h), zero_smul, norm_zero]
      positivity
  · have h : 1 ≤ 2 - ‖c‖ / ε := by
      linarith [(div_le_one hε).2 hc]
    simp [min_eq_left h]
  · have h : 2 - ‖c‖ / ε ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hε]
      exact hc
    simp [max_eq_left ((min_le_right 1 _).trans h)]

variable {n d l L : ℕ} {K : Fin d → ℕ} {I : ParamGrid K (TopologicalSimplex l)}
  {M : Set (Canon.Bordism.Ambient d × TopologicalSimplex l)}

/-- **The universal move of the times.** -/
theorem exists_timeBumpMove (hM : IsParamFamilyIn n 0 I M)
    (ev : (Fin L → ℝ) →ₗ[ℝ] (Fin d → ℝ) → Fin d → ℝ)
    (hev : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin d → ℝ) ↦ ev z.1 z.2)
    (lo hi : C(TopologicalSimplex l, Fin d → ℝ)) (hlo : ∀ s i, I.lo i 0 s < lo s i)
    (hhi : ∀ s i, hi s i < I.hi i (Fin.last _) s) :
    ∃ ε > 0, ∃ F : Move d 0 (TopologicalSimplex l × (Fin L → ℝ)),
      (∀ x s, F.change (x, (s, 0)) = 0) ∧
      IsParamFamilyIn n 0
        (I.pull (ContinuousMap.fst : C(TopologicalSimplex l × (Fin L → ℝ), TopologicalSimplex l)))
        (F.apply '' (Prod.map id Prod.fst ⁻¹' M)) ∧
      (∀ (s : TopologicalSimplex l) (c : Fin L → ℝ) (x : (Fin 0 → ℝ) × (Fin d → ℝ)), ‖c‖ ≤ ε →
        (x + F.change (x, (s, c))).2 ∈ Icc (lo s) (hi s) →
          ∀ᶠ y in 𝓝 x, F.change (y, (s, c)) = (0, ev c y.2)) ∧
      ∃ Kt, IsCompact Kt ∧ Kt ⊆ I.box ∧
        ∀ x s c, (x.2, s) ∉ Kt → F.change (x, (s, c)) = 0 := by
  let ev₀ : (Fin L → ℝ) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin d → ℝ)) → (Fin 0 → ℝ) × (Fin d → ℝ) :=
    { toFun := fun c x ↦ (0, ev c x.2)
      map_add' := fun c c' ↦ funext fun x ↦ by simp
      map_smul' := fun r c ↦ funext fun x ↦ by simp }
  have hev₀ : ContDiff ℝ ∞
      fun z : (Fin L → ℝ) × ((Fin 0 → ℝ) × (Fin d → ℝ)) ↦ ev₀ z.1 z.2 :=
    contDiff_const.prodMk (hev.comp (contDiff_fst.prodMk contDiff_snd.snd))
  -- the window inside the box
  let gL : Fin d → TopologicalSimplex l → ℝ := fun i s ↦ (lo s i - I.lo i 0 s) / 3
  let gR : Fin d → TopologicalSimplex l → ℝ := fun i s ↦ (I.hi i (Fin.last _) s - hi s i) / 3
  have hgL : ∀ i, Continuous (gL i) := fun i ↦ by
    have := (I.lo i 0).continuous
    fun_prop
  have hgR : ∀ i, Continuous (gR i) := fun i ↦ by
    have := (I.hi i (Fin.last _)).continuous
    fun_prop
  have gLpos : ∀ i s, 0 < gL i s := fun i s ↦ div_pos (sub_pos.2 (hlo s i)) three_pos
  have gRpos : ∀ i s, 0 < gR i s := fun i s ↦ div_pos (sub_pos.2 (hhi s i)) three_pos
  obtain ⟨δ₁, hδ₁, hδL⟩ := exists_pos_le hgL gLpos
  obtain ⟨δ₂, hδ₂, hδR⟩ := exists_pos_le hgR gRpos
  have ha : ∀ i, Continuous fun s ↦ I.lo i 0 s + gL i s :=
    fun i ↦ (I.lo i 0).continuous.add (hgL i)
  have hb : ∀ i, Continuous fun s ↦ I.hi i (Fin.last _) s - gR i s :=
    fun i ↦ (I.hi i _).continuous.sub (hgR i)
  obtain ⟨raw, hraw, hhom, hzero, hone⟩ :=
    exists_cutPerturbation ev₀ hev₀ le_rfl ha hb hgL hgR gLpos gRpos
  let Kt : Set ((Fin d → ℝ) × TopologicalSimplex l) :=
    {q | ∀ i, I.lo i 0 q.2 + gL i q.2 ≤ q.1 i ∧ q.1 i ≤ I.hi i (Fin.last _) q.2 - gR i q.2}
  have hKt : IsCompact Kt := isCompact_setOf_between ha hb
  obtain ⟨Cb, hC0, hC⟩ := exists_bound_of_homogeneous hraw
    (isCompact_setOf_norm_le_and_mem (N := 0) (0 + 2) hKt) hzero hhom
  have hraw0 : ∀ x s, raw (x, (s, 0)) = 0 := fun x s ↦ by simpa using hhom 0 x s 0
  -- the support in the times and all parameters
  let T : Set ((Fin d → ℝ) × (TopologicalSimplex l × (Fin L → ℝ))) :=
    (fun z : ((Fin d → ℝ) × TopologicalSimplex l) × (Fin L → ℝ) ↦ (z.1.1, (z.1.2, z.2))) ''
      (Kt ×ˢ Metric.closedBall 0 1)
  have hT : IsCompact T := (hKt.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hTI : T ⊆
      (I.pull (ContinuousMap.fst : C(TopologicalSimplex l × (Fin L → ℝ), _))).box := by
    rintro _ ⟨⟨⟨t, s⟩, c⟩, ⟨ht, -⟩, rfl⟩ i
    exact ⟨(lt_add_of_pos_right _ (gLpos i s)).trans_le (ht i).1,
      (ht i).2.trans_lt (sub_lt_self _ (gRpos i s))⟩
  have hM' := hM.pull (ContinuousMap.fst : C(TopologicalSimplex l × (Fin L → ℝ), _))
  obtain ⟨ε₀, hε₀, hsub⟩ := exists_submersive_move hM' hT hTI
  -- the radius
  obtain ⟨r, hr, hr1, hrε, hrδ⟩ :=
    exists_small_radius hC0 (lt_min hε₀ (by norm_num : (0 : ℝ) < 1 / 2)) (lt_min hδ₁ hδ₂)
  obtain ⟨clamp, hclamp, hclamp_le, hclamp_self, hclamp_zero⟩ :=
    exists_vanishingClamp (C := Fin L → ℝ) (half_pos hr)
  simp only [mul_div_cancel₀ r two_ne_zero] at hclamp_le hclamp_zero
  let g : ((Fin 0 → ℝ) × (Fin d → ℝ)) × (TopologicalSimplex l × (Fin L → ℝ)) →
      (Fin 0 → ℝ) × (Fin d → ℝ) := fun q ↦ raw (q.1, (q.2.1, clamp q.2.2))
  have hg : IsSmoothAlongFibres g univ :=
    (hraw.pullback (g := fun p : TopologicalSimplex l × (Fin L → ℝ) ↦ (p.1, clamp p.2))
      (by fun_prop)).mono (by simp)
  have hgr : ∀ q, ‖g q‖ ≤ Cb * r ∧ ‖fibreDeriv g q‖ ≤ Cb * r := fun q ↦ by
    have h := hC q.1 q.2.1 _ ((hclamp_le q.2.2).trans hr1)
    have hm := mul_le_mul_of_nonneg_left (hclamp_le q.2.2) hC0.le
    exact ⟨h.1.trans hm, h.2.trans hm⟩
  let F : Move d 0 (TopologicalSimplex l × (Fin L → ℝ)) := Move.ofContracting g hg
    (fun s x x' ↦ by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y ↦ g (y, s))
        (fun y _ ↦ ?_) (fun y _ ↦ ?_) convex_univ trivial trivial
      · exact (hg.1 (y, s) trivial).differentiableAt (by simp)
      · exact (hgr (y, s)).2.trans (hrε.trans (min_le_right _ _)))
    ⟨_, fun q ↦ (hgr q).1⟩
  have hFT : F.SupportedIn T := by
    rintro ⟨x, s, c⟩ hq
    change raw (x, (s, clamp c)) = 0
    by_cases hc : ‖c‖ ≤ 1
    · exact hzero _ _ _ fun h ↦
        hq ⟨((x.2, s), c), ⟨h.2, mem_closedBall_zero_iff.2 hc⟩, rfl⟩
    · rw [hclamp_zero c (hr1.trans (not_le.1 hc).le), hraw0]
  refine ⟨r / 2, half_pos hr, F, fun x s ↦ ?_,
    isParamFamilyIn_image_move hM' F hT.isClosed hTI hFT
      (hsub F hFT (fun q ↦ (hgr q).1.trans (hrε.trans (min_le_left _ _)))
        fun q ↦ (hgr q).2.trans (hrε.trans (min_le_left _ _))),
    fun s c x hc hwin ↦ ?_, Kt, hKt,
    fun q hq i ↦ ⟨(lt_add_of_pos_right _ (gLpos i q.2)).trans_le (hq i).1,
      (hq i).2.trans_lt (sub_lt_self _ (gRpos i q.2))⟩,
    fun x s c h ↦ hzero _ _ _ fun h' ↦ h h'.2⟩
  · change raw (x, (s, clamp 0)) = 0
    rw [hclamp_self 0 (by rw [norm_zero]; positivity), hraw0]
  have hx₂ : ∀ i, I.lo i 0 s + gL i s + gL i s < x.2 i ∧
      x.2 i < I.hi i (Fin.last _) s - gR i s - gR i s := fun i ↦ by
    have hb : |(F.change (x, (s, c))).2 i| < min δ₁ δ₂ := by
      refine lt_of_le_of_lt ?_ hrδ
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm (F.change (x, (s, c))).2 i).trans
        (norm_snd_le (F.change (x, (s, c))))).trans (hgr _).1
    have hL : lo s i = I.lo i 0 s + 3 * gL i s := by simp only [gL]; ring
    have hH : hi s i = I.hi i (Fin.last _) s - 3 * gR i s := by simp only [gR]; ring
    have w₁ := hwin.1 i
    have w₂ := hwin.2 i
    simp only [Prod.snd_add, Pi.add_apply] at w₁ w₂
    have := abs_lt.1 hb
    constructor <;> linarith [hδL i s, hδR i s, min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  filter_upwards [eventually_all.2 fun i ↦ (continuousAt_const.eventually_lt
      (((continuous_apply i).comp continuous_snd).continuousAt) (hx₂ i).1).and
        ((((continuous_apply i).comp continuous_snd).continuousAt).eventually_lt
          continuousAt_const (hx₂ i).2)] with y hy
  change raw (y, (s, clamp c)) = ev₀ c y
  rw [hclamp_self c hc]
  exact hone y s c (by rw [Subsingleton.elim y.1 0, norm_zero]; norm_num) fun i ↦
    ⟨(hy i).1.le, (hy i).2.le⟩

end TangleGeneral.Continuous
