/-
The radial derivative of a function at an axis on which it vanishes.
-/
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The radial derivative near an axis

Let `G` be a function on a surface times the plane which vanishes where the second coordinate of
the plane does and is regular there, falling into the upper half plane.  Close to the surface it
then has the sign opposite to that coordinate, and on the upper side it falls along the radial
vector of the plane.

## Main results

* `HandleCalculus.eventually_radial_neg`: the statement in coordinates.
* `HandleCalculus.exists_radial_neg`: the statement on a compact surface.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × EuclideanSpace ℝ (Fin 2) → ℝ} {a : E}

/-- Near a point of the axis a function which vanishes there and falls across it has the sign
opposite to the height and falls radially above the axis. -/
theorem eventually_radial_neg (hf : ContDiffAt ℝ 2 f (a, 0))
    (hz : ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))), z.2 1 = 0 → f z = 0)
    (hd : fderiv ℝ f (a, 0) (0, EuclideanSpace.single 1 1) < 0) :
    ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))),
      (z.2 1 < 0 → 0 < f z) ∧ (0 < z.2 1 → f z < 0 ∧ fderiv ℝ f z (0, z.2) < 0) := by
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set c : ℝ := -(fderiv ℝ f (a, 0) (0, e₁)) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have h1 : ContinuousAt (fun z => fderiv ℝ f z (0, e₁)) (a, 0) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) (a, 0) := hf.fderiv_right (by norm_num)
  obtain ⟨K₀, t, ht, hlip⟩ := ContDiffAt.exists_lipschitzOnWith hf'
  set K : ℝ := K₀ + 1
  have hK : 0 < K := by positivity
  have h1' : ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))), fderiv ℝ f z (0, e₁) < -c :=
    h1.eventually_lt continuousAt_const (by rw [hc]; linarith)
  have hev : ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 2 f z ∧
      (z.2 1 = 0 → f z = 0) ∧ fderiv ℝ f z (0, e₁) < -c ∧ z ∈ t :=
    (hf.eventually (by simp)).and (hz.and (h1'.and ht))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hs : (0 : ℝ) < min r (c / K) := lt_min hr (div_pos hc0 hK)
  filter_upwards [ball_mem_nhds (a, (0 : EuclideanSpace ℝ (Fin 2))) hs] with z hz'
  obtain ⟨x, w⟩ := z
  -- the segment from the axis to the point stays in the ball
  have hmem : ∀ s, |s| ≤ |w 1| → (x, w 0 • e₀ + s • e₁) ∈ ball (a, (0 : EuclideanSpace ℝ (Fin 2)))
      r := fun s hs' => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz' ⊢
    refine ⟨hz'.1.trans_le (min_le_left _ _), lt_of_le_of_lt ?_ (hz'.2.trans_le (min_le_left _ _))⟩
    simp only [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp [e₀, e₁]
    exact sq_le_sq.2 hs'
  have hw : w 0 • e₀ + w 1 • e₁ = w := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hdiff : ∀ s, |s| ≤ |w 1| →
      HasFDerivAt f (fderiv ℝ f (x, w 0 • e₀ + s • e₁)) (x, w 0 • e₀ + s • e₁) := fun s hs' =>
    (((hball _ (hmem s hs')).1).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ s, |s| ≤ |w 1| → HasDerivAt (fun t : ℝ => f (x, w 0 • e₀ + t • e₁))
      (fderiv ℝ f (x, w 0 • e₀ + s • e₁) (0, e₁)) s := fun s hs' => by
    have hpath : HasDerivAt (fun t : ℝ => (x, w 0 • e₀ + t • e₁)) ((0 : E), e₁) s :=
      (hasDerivAt_const s x).prodMk
        (((hasDerivAt_id' s).smul_const e₁).const_add _ |>.congr_deriv (one_smul ℝ e₁))
    exact (hdiff s hs').comp_hasDerivAt s hpath
  have hanti : StrictAntiOn (fun t : ℝ => f (x, w 0 • e₀ + t • e₁)) (Icc (-|w 1|) |w 1|) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs' => (hline s (abs_le.2 hs')).continuousAt.continuousWithinAt) fun s hs' => ?_
    rw [interior_Icc] at hs'
    have hs'' : |s| ≤ |w 1| := abs_le.2 ⟨hs'.1.le, hs'.2.le⟩
    rw [(hline s hs'').deriv]
    have := (hball _ (hmem s hs'')).2.2.1
    linarith
  have h0 : f (x, w 0 • e₀ + (0 : ℝ) • e₁) = 0 :=
    (hball _ (hmem 0 (by simp))).2.1 (by simp [e₀, e₁])
  refine ⟨fun hneg => ?_, fun hpos => ⟨?_, ?_⟩⟩
  · have := hanti (a := w 1) ⟨neg_abs_le _, le_abs_self _⟩ (b := 0)
      ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩ hneg
    simpa only [h0, hw] using this
  · have := hanti (a := 0) ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩ (b := w 1)
      ⟨neg_abs_le _, le_abs_self _⟩ hpos
    simpa only [h0, hw] using this
  -- the derivative along the axis vanishes on it, so is small near it
  set φ : E × EuclideanSpace ℝ (Fin 2) → ℝ := fun z => fderiv ℝ f z (0, e₀)
  have hφ0 : φ (x, w 0 • e₀ + (0 : ℝ) • e₁) = 0 := by
    have hpath : HasDerivAt (fun t : ℝ => (x, t • e₀ + (0 : ℝ) • e₁)) ((0 : E), e₀) (w 0) :=
      (hasDerivAt_const (w 0) x).prodMk
        ((((hasDerivAt_id' (w 0)).smul_const e₀).add_const ((0 : ℝ) • e₁)).congr_deriv
          (one_smul ℝ e₀))
    have hd1 : HasDerivAt (fun t : ℝ => f (x, t • e₀ + (0 : ℝ) • e₁))
        (φ (x, w 0 • e₀ + (0 : ℝ) • e₁)) (w 0) :=
      (hdiff 0 (by simp)).comp_hasDerivAt (w 0) hpath
    have hev0 : (fun t : ℝ => f (x, t • e₀ + (0 : ℝ) • e₁)) =ᶠ[𝓝 (w 0)] fun _ => (0 : ℝ) := by
      filter_upwards [hpath.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hmem 0 (by simp)))]
        with t ht
      exact (hball _ ht).2.1 (by simp [e₀, e₁])
    exact hd1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev0)
  have hφ : |φ (x, w)| ≤ K * w 1 := by
    have hb := hlip.norm_sub_le ((hball _ (hw ▸ hmem (w 1) le_rfl)).2.2.2)
      ((hball _ (hmem 0 (by simp))).2.2.2)
    have hn : ‖((x, w) : E × EuclideanSpace ℝ (Fin 2)) - (x, w 0 • e₀ + (0 : ℝ) • e₁)‖ = w 1 := by
      have : w - (w 0 • e₀ + (0 : ℝ) • e₁) = w 1 • e₁ := by
        rw [zero_smul, add_zero, sub_eq_iff_eq_add', hw]
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, this, sub_self, norm_zero]
      simp [e₁, norm_smul, abs_of_pos hpos, hpos.le]
    have he : ‖((0 : E), e₀)‖ = 1 := by simp [Prod.norm_def, e₀]
    calc |φ (x, w)| = |φ (x, w) - φ (x, w 0 • e₀ + (0 : ℝ) • e₁)| := by rw [hφ0, sub_zero]
      _ ≤ ‖fderiv ℝ f (x, w) - fderiv ℝ f (x, w 0 • e₀ + (0 : ℝ) • e₁)‖ * ‖((0 : E), e₀)‖ :=
          (fderiv ℝ f (x, w) - fderiv ℝ f (x, w 0 • e₀ + (0 : ℝ) • e₁)).le_opNorm _
      _ ≤ K * w 1 := by
          rw [he, mul_one]
          refine hb.trans ?_
          rw [hn]
          nlinarith [K₀.2]
  have hzw : (x, w) ∈ ball (a, (0 : EuclideanSpace ℝ (Fin 2))) r := hw ▸ hmem (w 1) le_rfl
  have h3 := (hball _ hzw).2.2.1
  have hsplit : fderiv ℝ f (x, w) (0, w) = w 0 * φ (x, w) + w 1 * fderiv ℝ f (x, w) (0, e₁) := by
    have : ((0 : E), w) = w 0 • ((0 : E), e₀) + w 1 • ((0 : E), e₁) := by
      simp [hw]
    rw [this, map_add, map_smul, map_smul]
    rfl
  have hw0 : |w 0| * K < c := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz'
    rw [← lt_div_iff₀ hK]
    refine lt_of_le_of_lt ?_ (hz'.2.trans_le (min_le_right _ _))
    simpa using PiLp.norm_apply_le w 0
  rw [hsplit]
  have h4 : w 0 * φ (x, w) ≤ |w 0| * (K * w 1) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφ (abs_nonneg _))
  nlinarith [mul_lt_mul_of_pos_right hw0 hpos, mul_lt_mul_of_pos_left h3 hpos]

end Coordinates

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {G : S × EuclideanSpace ℝ (Fin 2) → ℝ}

/-- On a compact surface a function which vanishes on the axis, falls into the upper half plane
and is regular at the surface has near it the sign opposite to the height and falls radially on
the upper side. -/
theorem exists_radial_neg (hG : ∀ y, ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ G (y, 0))
    (hz : ∀ x w, ‖w‖ < 1 → w 1 = 0 → G (x, w) = 0)
    (hle : ∀ x w, ‖w‖ < 1 → 0 < w 1 → G (x, w) ≤ 0)
    (hd : ∀ y, mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (y, 0) ≠ 0) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ x w, ‖w‖ < ρ → (w 1 < 0 → 0 < G (x, w)) ∧ (0 < w 1 → G (x, w) < 0 ∧
      Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (x, w) (0, w) < 0) := by
  set P : S × EuclideanSpace ℝ (Fin 2) → Prop := fun q => (q.2 1 < 0 → 0 < G q) ∧
    (0 < q.2 1 → G q < 0 ∧ Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G q (0, q.2) < 0)
  suffices h : ∀ y : S, ∀ᶠ q in 𝓝 (y, (0 : EuclideanSpace ℝ (Fin 2))), P q by
    have hev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ x ∈ (univ : Set S), P (x, w) :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
        (continuous_swap.tendsto ((0 : EuclideanSpace ℝ (Fin 2)), y)).eventually (h y)
    obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨min r 1, ⟨lt_min hr one_pos, min_le_right _ _⟩, fun x w hw =>
      hP w (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _))) x (mem_univ _)⟩
  intro y
  set χ := extChartAt (𝓡 2) y
  set a := χ y
  have hsymm : ContMDiffAt (𝓡 2) (𝓡 2) ∞ χ.symm a :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  have hay : χ.symm a = y := extChartAt_to_inv y
  set L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → S × EuclideanSpace ℝ (Fin 2) :=
    fun z => (χ.symm z.1, z.2)
  set f := G ∘ L
  have hL : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), z.1 ∈ χ.target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        ((𝓡 2).prod (𝓡 2)) ∞ L z := fun z hz' =>
    (((contMDiffOn_extChartAt_symm y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds hz')).comp
      z contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
  have hdL : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), z.1 ∈ χ.target →
      ∀ u v : EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ((𝓡 2).prod (𝓡 2)) L z
        (u, v) = (mfderiv (𝓡 2) (𝓡 2) χ.symm z.1 u, v) := fun z hz' u v => by
    have h1 := (((contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hz')).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt
    have h2 := (h1.comp z ((hasFDerivAt_fst (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2)) (p := z)).hasMFDerivAt)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (p := z)).hasMFDerivAt)
    exact DFunLike.congr_fun h2.mfderiv (u, v)
  have hLa : L (a, 0) = (y, 0) := Prod.ext hay rfl
  have hGa : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ G (L (a, 0)) := by rw [hLa]; exact hG y
  have hf : ContDiffAt ℝ ∞ f (a, 0) :=
    (hGa.comp _ (hL _ (mem_extChartAt_target y))).contDiffAt
  have hcont : ContinuousAt L (a, 0) := (hL _ (mem_extChartAt_target y)).continuousAt
  have hnorm : ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))), ‖z.2‖ < 1 :=
    (continuous_snd.norm.tendsto' _ _ (by simp)).eventually_lt_const one_pos
  have hfz : ∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℝ (Fin 2))), z.2 1 = 0 → f z = 0 :=
    hnorm.mono fun z hz' h1 => hz _ _ hz' h1
  -- the derivative across the axis is negative
  have hdf : fderiv ℝ f (a, 0) (0, EuclideanSpace.single 1 1) < 0 := by
    set D := fderiv ℝ f (a, 0)
    have hD : HasFDerivAt f D (a, 0) := (hf.differentiableAt (by simp)).hasFDerivAt
    have hflat : ∀ u v : EuclideanSpace ℝ (Fin 2), v 1 = 0 → D (u, v) = 0 := fun u v hv => by
      have hd1 : HasDerivAt (fun t : ℝ => f ((a, 0) + t • (u, v))) (D (u, v)) 0 :=
        hD.comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u, v)).const_add (a, 0)) (by simp)
      refine hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hc : ContinuousAt (fun t : ℝ => ((a, (0 : EuclideanSpace ℝ (Fin 2))) + t • (u, v))) 0 := by
        fun_prop
      have := hc.eventually (by simpa using hfz)
      filter_upwards [this] with t ht
      exact ht (by simp [hv])
    have hne : D (0, EuclideanSpace.single 1 1) ≠ 0 := fun h0 => hd y <| by
      refine ContinuousLinearMap.ext fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) => ?_
      have hDp : ∀ q, D q = 0 := fun q => by
        have : q = (q.1, q.2 0 • EuclideanSpace.single 0 1) +
            q.2 1 • ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 1) := by
          refine Prod.ext (by simp) ?_
          ext i; fin_cases i <;> simp
        rw [this, map_add, map_smul, h0, hflat _ _ (by simp)]
        simp
      have hb : ∃ u, mfderiv (𝓡 2) (𝓡 2) χ.symm a u = p.1 := by
        obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2)
          (mem_extChartAt_target y)
        rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hA
        exact ⟨A.symm p.1, by rw [← hA]; exact A.apply_symm_apply _⟩
      obtain ⟨u, hu⟩ := hb
      have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f
          (a, 0) = D := mfderiv_eq_fderiv
      have hchain := mfderiv_comp (a, (0 : EuclideanSpace ℝ (Fin 2)))
        (hGa.mdifferentiableAt (by simp)) ((hL _ (mem_extChartAt_target y)).mdifferentiableAt
          (by simp))
      have hev := DFunLike.congr_fun (hchain.symm.trans hcomp) (u, p.2)
      replace hev : mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (L (a, 0)) (mfderiv
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ((𝓡 2).prod (𝓡 2)) L (a, 0)
            (u, p.2)) = 0 := hev.trans (hDp _)
      have hLp := (hdL (a, (0 : EuclideanSpace ℝ (Fin 2))) (mem_extChartAt_target y) u p.2).trans
        (congrArg (fun u' : EuclideanSpace ℝ (Fin 2) => (u', p.2)) hu)
      have key : ∀ q, q = (y, (0 : EuclideanSpace ℝ (Fin 2))) →
          mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G q p = 0 →
          mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (y, 0) p = 0 := by
        rintro q rfl h
        exact h
      exact key _ hLa ((congrArg (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (L (a, 0)))
        hLp).symm.trans hev)
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hne
    have hd1 : HasDerivAt (fun t : ℝ => f ((a, 0) + t • (0, EuclideanSpace.single 1 1)))
        (D (0, EuclideanSpace.single 1 1)) 0 :=
      hD.comp_hasDerivAt_of_eq 0 (by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : EuclideanSpace ℝ (Fin 2)),
          (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))).const_add (a, 0)) (by simp)
    have hlt := ((hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))).eventually_const_lt hpos
    obtain ⟨t, ht1, ht0, ht2⟩ := (hlt.and
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (nhdsWithin_le_nhds (eventually_lt_nhds one_pos)))).exists
    have htp : (0 : ℝ) < t := ht0
    rw [slope_def_field] at ht1
    have h1 : f ((a, 0) + t • (0, EuclideanSpace.single 1 1)) ≤ 0 :=
      hle _ _ (by simp [norm_smul, abs_of_pos htp, ht2]) (by simpa using htp)
    have h0 : f ((a, 0) + (0 : ℝ) • (0, EuclideanSpace.single 1 1)) = 0 :=
      hz _ _ (by simp) (by simp)
    rw [h0, sub_zero, sub_zero] at ht1
    exact absurd ht1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h1 htp.le))
  have hmain := eventually_radial_neg (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfz hdf
  -- back to the surface
  have hback : ContinuousAt (fun q : S × EuclideanSpace ℝ (Fin 2) => (χ q.1, q.2)) (y, 0) :=
    (((continuousAt_extChartAt y).comp_of_eq continuousAt_fst rfl)).prodMk continuousAt_snd
  have hsm : ∀ᶠ q in 𝓝 (y, (0 : EuclideanSpace ℝ (Fin 2))),
      ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) 1 G q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hG y).of_le (WithTop.coe_le_coe.2 le_top))
  have hsrc : ∀ᶠ q in 𝓝 (y, (0 : EuclideanSpace ℝ (Fin 2))), q.1 ∈ χ.source :=
    (continuous_fst.tendsto _).eventually (extChartAt_source_mem_nhds y)
  filter_upwards [hback.eventually hmain, hsm, hsrc] with q hq hGq hqs
  have hz1 : L (χ q.1, q.2) = q := Prod.ext (χ.left_inv hqs) rfl
  have hfq : f (χ q.1, q.2) = G q := congrArg G hz1
  refine ⟨fun h => hfq ▸ hq.1 h, fun h => ⟨hfq ▸ (hq.2 h).1, ?_⟩⟩
  have hchain := mfderiv_comp (χ q.1, q.2)
    ((hz1.symm ▸ hGq : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) 1 G
      (L (χ q.1, q.2))).mdifferentiableAt one_ne_zero)
    ((hL (χ q.1, q.2) (χ.map_source hqs)).mdifferentiableAt (by simp))
  have hev := DFunLike.congr_fun (hchain.symm.trans mfderiv_eq_fderiv) ((0, q.2) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  replace hev : mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (L (χ q.1, q.2)) (mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ((𝓡 2).prod (𝓡 2)) L (χ q.1, q.2)
        ((0 : EuclideanSpace ℝ (Fin 2)), q.2)) = fderiv ℝ f (χ q.1, q.2) (0, q.2) := hev
  have hLp := (hdL (χ q.1, q.2) (χ.map_source hqs) 0 q.2).trans
    (congrArg (fun u' : EuclideanSpace ℝ (Fin 2) => (u', q.2)) (map_zero _))
  have key : ∀ q', q' = q → mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G q' ((0, q.2) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G q (0, q.2) := by
    rintro q' rfl
    rfl
  exact lt_of_eq_of_lt (((key _ hz1).symm.trans
    (congrArg (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (L (χ q.1, q.2))) hLp).symm).trans hev)
    (hq.2 h).2

end HandleCalculus

end
