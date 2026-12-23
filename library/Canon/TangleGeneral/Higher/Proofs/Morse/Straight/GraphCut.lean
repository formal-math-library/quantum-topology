import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Cutoff
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphFamily
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphHessian

/-!
# Graphs continued over the whole planes

Near the centre the height of a graph is close to the quadratic form of its Hessian there.  With
the difference cut off at a small radius the graph continues over the whole plane, unchanged on
the ball, with Hessians of the same signs everywhere.  The radii small enough for this form an
open set and with a radius contain the smaller ones.

## Main definitions

* `TangleGeneral.Higher.IsCutRadius j σ c e ρ s r`: small enough radii.
* `TangleGeneral.Higher.cutRest`: the continued displacement.
* `TangleGeneral.Higher.IsSaddleChart.cutGraph`: the saddle graph.

## Main results

* `TangleGeneral.Higher.IsSaddleChart.eventually_isCutRadius`, `exists_isCutRadius`: small radii.
* `TangleGeneral.Higher.IsSaddleChart.isLift_cutGraph`: it lifts to the family.
-/

open Set Filter Function Metric HigherBord
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The factor by which second derivatives grow when functions are cut off. -/
def cutFactor (n : ℕ) : ℝ :=
  (exists_cutoff_bound (Fin (n + 1) → ℝ) ℝ).choose

variable {k n j l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **Radii small enough to cut off**: up to twice the radius the change of the Hessian of the
height is small against the Hessian at the centre, on the vectors with vanishing rows and on their
complement. -/
def IsCutRadius (j : ℕ) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) (s : ExtSimplex l) (r : ℝ) : Prop :=
  0 < r ∧ 3 * r < ρ s ∧ ∀ u ∈ closedBall (0 : Fin (n + 1) → ℝ) 2,
    ∀ z ∈ sphere (0 : Fin (n + 1) → ℝ) 1,
      (RowsVanish j e s z →
        cutFactor n * ‖graphHessian σ c e ρ s (r • u) - graphHessian σ c e ρ s 0‖ <
          graphHessian σ c e ρ s 0 z z) ∧
      ((∀ y, RowsVanish j e s y → graphHessian σ c e ρ s 0 z y = 0) →
        cutFactor n * ‖graphHessian σ c e ρ s (r • u) - graphHessian σ c e ρ s 0‖ <
          -graphHessian σ c e ρ s 0 z z)

/-- The part of the first two orders of the displacement. -/
def restModel (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    Fin (k + (n + 1)) → ℝ :=
  fderiv ℝ (graphRest σ c e ρ s) 0 v +
    (2⁻¹ * graphHessian σ c e ρ s 0 v v) • Pi.single (Fin.last (k + n)) 1

/-- **The displacement continued over the whole plane.** -/
def cutRest (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ r : ExtSimplex l → ℝ) (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Fin (k + (n + 1)) → ℝ :=
  restModel σ c e ρ s v +
    cutoff (r s) (fun w ↦ graphRest σ c e ρ s w - restModel σ c e ρ s w) v

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  {e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {ρ : ExtSimplex l → ℝ}

/-- Small radii pull back. -/
theorem isCutRadius_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) (r : ℝ) :
    IsCutRadius j (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f)
        (ρ ∘ ExtSimplex.map f) t r ↔
      IsCutRadius j σ c e ρ (ExtSimplex.map f t) r := by
  simp only [IsCutRadius, RowsVanish, comp_apply, graphHessian,
    show graphHeight (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f)
        (ρ ∘ ExtSimplex.map f) t = graphHeight σ c e ρ (ExtSimplex.map f t) from
      funext fun v ↦ by simp only [graphHeight, graphRest_spatial]]

/-- The continued displacement pulls back. -/
theorem cutRest_spatial (f : Fin (m + 1) → Fin (l + 1)) (r : ExtSimplex l → ℝ)
    (v : Fin (n + 1) → ℝ) (t : ExtSimplex m) :
    cutRest (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) (ρ ∘ ExtSimplex.map f)
        (r ∘ ExtSimplex.map f) v t =
      cutRest σ c e ρ r v (ExtSimplex.map f t) := by
  simp only [cutRest, restModel, comp_apply, graphRest_spatial, graphHessian,
    show graphHeight (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f)
        (ρ ∘ ExtSimplex.map f) t = graphHeight σ c e ρ (ExtSimplex.map f t) from
      funext fun v ↦ by simp only [graphHeight, graphRest_spatial]]

/-- A smaller radius is small enough. -/
theorem IsCutRadius.mono {s : ExtSimplex l} {r r' : ℝ} (h : IsCutRadius j σ c e ρ s r)
    (h0 : 0 < r') (hr : r' ≤ r) : IsCutRadius j σ c e ρ s r' := by
  refine ⟨h0, by linarith [h.2.1], fun u hu z hz ↦ ?_⟩
  have he : r' • u = r • ((r' / r) • u) := by
    rw [smul_smul, mul_div_cancel₀ _ h.1.ne']
  rw [he]
  refine h.2.2 _ (mem_closedBall_zero_iff.2 ?_) z hz
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0.le h.1.le)]
  exact (mul_le_of_le_one_left (norm_nonneg u) ((div_le_one h.1).2 hr)).trans
    (mem_closedBall_zero_iff.1 hu)

namespace IsSaddleChart

variable (h : IsSaddleChart j σ c e ρ)
include h

/-- The frame at projected parameters is continuous. -/
theorem continuous_frame : Continuous e :=
  ExtSimplex.IsSmooth.continuous h.smooth_frame

/-- **Small radii form an open set.** -/
theorem eventually_isCutRadius {s : ExtSimplex l} {r : ℝ} (hr : 0 ≤ r) (hr' : 3 * r < ρ s)
    (hz : ∀ u ∈ closedBall (0 : Fin (n + 1) → ℝ) 2, ∀ z ∈ sphere (0 : Fin (n + 1) → ℝ) 1,
      (RowsVanish j e s z →
        cutFactor n * ‖graphHessian σ c e ρ s (r • u) - graphHessian σ c e ρ s 0‖ <
          graphHessian σ c e ρ s 0 z z) ∧
      ((∀ y, RowsVanish j e s y → graphHessian σ c e ρ s 0 z y = 0) →
        cutFactor n * ‖graphHessian σ c e ρ s (r • u) - graphHessian σ c e ρ s 0‖ <
          -graphHessian σ c e ρ s 0 z z)) :
    ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s, r), 0 < q.2 → IsCutRadius j σ c e ρ q.1 q.2 := by
  let S := closedBall (0 : Fin (n + 1) → ℝ) 2 ×ˢ sphere (0 : Fin (n + 1) → ℝ) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let Z := (ExtSimplex l × ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)
  let H : Z → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun q ↦ graphHessian σ c e ρ q.1.1 0
  have hall : ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s, r), ∀ uz ∈ S,
      (RowsVanish j e q.1 uz.2 →
        cutFactor n * ‖graphHessian σ c e ρ q.1 (q.2 • uz.1) - graphHessian σ c e ρ q.1 0‖ <
          graphHessian σ c e ρ q.1 0 uz.2 uz.2) ∧
      ((∀ y, RowsVanish j e q.1 y → graphHessian σ c e ρ q.1 0 uz.2 y = 0) →
        cutFactor n * ‖graphHessian σ c e ρ q.1 (q.2 • uz.1) - graphHessian σ c e ρ q.1 0‖ <
          -graphHessian σ c e ρ q.1 0 uz.2 uz.2) := by
    refine hS.eventually_forall_of_forall_eventually fun ⟨u, z⟩ ⟨hu, hz'⟩ ↦ ?_
    have hru : ‖r • u‖ < 3 * ρ s := by
      rw [norm_smul, Real.norm_of_nonneg hr]
      nlinarith [mem_closedBall_zero_iff.1 hu, h.radius_pos s, norm_nonneg u]
    have hH : ContinuousAt H ((s, r), u, z) :=
      ContinuousAt.comp (g := fun p : ExtSimplex l × (Fin (n + 1) → ℝ) ↦
          graphHessian σ c e ρ p.1 p.2) (f := fun q : Z ↦ (q.1.1, (0 : Fin (n + 1) → ℝ)))
        (h.continuousAt_graphHessian (by simp [h.radius_pos s]))
        ((continuous_fst.comp continuous_fst).prodMk continuous_const).continuousAt
    have hL : ContinuousAt (fun q : Z ↦ cutFactor n *
        ‖graphHessian σ c e ρ q.1.1 (q.1.2 • q.2.1) - H q‖) ((s, r), u, z) :=
      continuousAt_const.mul ((ContinuousAt.comp
        (g := fun p : ExtSimplex l × (Fin (n + 1) → ℝ) ↦ graphHessian σ c e ρ p.1 p.2)
        (f := fun q : Z ↦ (q.1.1, q.1.2 • q.2.1)) (h.continuousAt_graphHessian hru)
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).smul
          (continuous_fst.comp continuous_snd))).continuousAt).sub hH).norm
    have hzc : ContinuousAt (fun q : Z ↦ q.2.2) ((s, r), u, z) := by fun_prop
    have hV : ContinuousAt (fun q : Z ↦ H q q.2.2 q.2.2) ((s, r), u, z) :=
      (hH.clm_apply hzc).clm_apply hzc
    have hpos : ∀ᶠ q : Z in 𝓝 ((s, r), u, z), RowsVanish j e q.1.1 q.2.2 →
        cutFactor n * ‖graphHessian σ c e ρ q.1.1 (q.1.2 • q.2.1) - H q‖ < H q q.2.2 q.2.2 := by
      by_cases hR : RowsVanish j e s z
      · exact ((hL.prodMk hV).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds
          ((hz u hu z hz').1 hR))).mono fun _ hq _ ↦ hq
      · simp only [RowsVanish, not_forall] at hR
        obtain ⟨a, ha, hne⟩ := hR
        have hev : ContinuousAt (fun q : Z ↦ e q.1.1 q.2.2 a.castSucc) ((s, r), u, z) :=
          ((continuous_apply a.castSucc).comp
            ((h.continuous_frame.comp (continuous_fst.comp continuous_fst)).clm_apply
              (continuous_snd.comp continuous_snd))).continuousAt
        filter_upwards [hev.eventually (isOpen_ne.mem_nhds hne)] with q hq hq' using
          absurd (hq' a ha) hq
    have hneg : ∀ᶠ q : Z in 𝓝 ((s, r), u, z),
        (∀ y, RowsVanish j e q.1.1 y → H q q.2.2 y = 0) →
        cutFactor n * ‖graphHessian σ c e ρ q.1.1 (q.1.2 • q.2.1) - H q‖ < -H q q.2.2 q.2.2 := by
      by_cases hR : ∀ y, RowsVanish j e s y → graphHessian σ c e ρ s 0 z y = 0
      · exact ((hL.prodMk hV.neg).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds
          ((hz u hu z hz').2 hR))).mono fun _ hq _ ↦ hq
      · simp only [not_forall] at hR
        obtain ⟨y, hy, hne⟩ := hR
        have hj : j ≤ n := by
          by_contra hj
          refine hne ?_
          have hy0 : y = 0 := h.injective_frame s <| funext fun i ↦ by
            rw [map_zero]
            induction i using Fin.lastCases with
            | last => exact h.frame_last s _
            | cast a => exact hy a (by rw [morseWeight_top hj]; norm_num)
          rw [hy0, map_zero]
        -- nearby vectors with vanishing rows
        let π : ExtSimplex l → Fin (n + 1) → ℝ :=
          fun t ↦ y - leftInverse (e t) (rowProj k n j (e t y))
        have hmem : ∀ t, RowsVanish j e t (π t) := fun t a ha ↦ by
          have hr : k + n ≤ (a : ℕ) + j := by
            by_contra hn
            rw [morseWeight_other hj hn] at ha
            linarith [show (0 : ℝ) ≤ 40 * ((n : ℝ) + 1) by positivity]
          simp only [π, map_sub, Pi.sub_apply, h.frame_leftInverse_row hj hr, rowProj_apply]
          rw [if_pos ⟨hj, by simpa using hr, by simp⟩, sub_self]
        have hπs : π s = y := by
          have h0 : rowProj k n j (e s y) = 0 := funext fun i ↦ by
            rw [rowProj_apply]
            split_ifs with hi
            · obtain ⟨a, rfl⟩ : ∃ a : Fin (k + n), a.castSucc = i := ⟨⟨i, hi.2.2⟩, rfl⟩
              exact hy a (by rw [morseWeight_row hj (by simpa using hi.2.1)]; norm_num)
            · rfl
          simp only [π, h0, map_zero, sub_zero]
        have hπc : ContinuousAt π s :=
          continuousAt_const.sub ((ContinuousAt.comp (g := leftInverse) (f := e)
            (contDiffAt_leftInverse (h.injective_frame s)).continuousAt
            h.continuous_frame.continuousAt).clm_apply
            ((rowProj k n j).continuous.comp
              (h.continuous_frame.clm_apply continuous_const)).continuousAt)
        have hev : ContinuousAt (fun q : Z ↦ H q q.2.2 (π q.1.1)) ((s, r), u, z) :=
          (hH.clm_apply hzc).clm_apply
            (hπc.comp_of_eq (by fun_prop : Continuous fun q : Z ↦ q.1.1).continuousAt rfl)
        filter_upwards [hev.eventually (isOpen_ne.mem_nhds
          (show H ((s, r), u, z) z (π s) ≠ 0 by rw [hπs]; exact hne))] with q hq hq' using
          absurd (hq' _ (hmem _)) hq
    exact hpos.and hneg
  filter_upwards [hall, (isOpen_lt (continuous_const.mul continuous_snd)
    (h.continuous_radius.comp continuous_fst)).mem_nhds (show (s, r) ∈ _ from hr')] with q hq hq' h0
  exact ⟨h0, hq', fun u hu z hz ↦ hq (u, z) ⟨hu, hz⟩⟩

/-- The small radii form an open set. -/
theorem isOpen_setOf_isCutRadius :
    IsOpen {q : ExtSimplex l × ℝ | IsCutRadius j σ c e ρ q.1 q.2} :=
  isOpen_iff_mem_nhds.2 fun q ⟨h0, h1, h2⟩ ↦ by
    filter_upwards [h.eventually_isCutRadius h0.le h1 h2,
      (isOpen_lt continuous_const continuous_snd).mem_nhds (show q ∈ _ from h0)] with p hp hp'
      using hp hp'

/-- **There are small radii.** -/
theorem exists_isCutRadius (s : ExtSimplex l) : ∃ r, IsCutRadius j σ c e ρ s r := by
  have hev := h.eventually_isCutRadius (s := s) (r := 0) le_rfl (by simp [h.radius_pos s])
    fun u _ z hz ↦ by
      have hz0 : z ≠ 0 := ne_zero_of_mem_unit_sphere ⟨z, hz⟩
      simp only [zero_smul, sub_self, norm_zero, mul_zero, neg_pos]
      exact ⟨h.graphHessian_pos hz0, h.graphHessian_neg hz0⟩
  obtain ⟨r, hr, hr'⟩ := ((((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually hev).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  exact ⟨r, hr hr'⟩

/-- The model is smooth. -/
theorem contDiff_restModel : ContDiff ℝ ∞ fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    restModel σ c e ρ (toSimplex b.2) b.1 := by
  refine contDiff_iff_contDiffAt.2 fun b ↦ ?_
  have hpos : ‖(0 : Fin (n + 1) → ℝ)‖ < 3 * ρ (toSimplex b.2) := by simp [h.radius_pos]
  have hz : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      ((0 : Fin (n + 1) → ℝ), q.2) := contDiff_const.prodMk contDiff_snd
  have hT := ContDiffAt.comp (g := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    fderiv ℝ (fun v ↦ graphRest σ c e ρ (toSimplex q.2) v) q.1) b
    (contDiffAt_fderiv_left (h.contDiffAt_graphRest hpos)) hz.contDiffAt
  have hH := ContDiffAt.comp (g := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    graphHessian σ c e ρ (toSimplex q.2) q.1) b (h.contDiffAt_graphHessian hpos) hz.contDiffAt
  exact (hT.clm_apply contDiffAt_fst).add
    ((contDiffAt_const.mul ((hH.clm_apply contDiffAt_fst).clm_apply contDiffAt_fst)).smul
      contDiffAt_const)

/-- The model is smooth at each parameter. -/
theorem contDiff_restModel_at (s : ExtSimplex l) : ContDiff ℝ ∞ (restModel σ c e ρ s) := by
  have h' := h.contDiff_restModel.comp (contDiff_id.prodMk (contDiff_const (c := s.1)))
  simpa only [comp_def, id_eq, toSimplex_val] using h'

/-- The first order part of the displacement is horizontal. -/
theorem fderiv_graphRest_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (graphRest σ c e ρ s) 0 v (Fin.last (k + n)) = 0 := by
  have h0 := DFunLike.congr_fun (h.fderiv_graphHeight_zero s) v
  rwa [show fderiv ℝ (graphHeight σ c e ρ s) 0 =
    (ContinuousLinearMap.proj (Fin.last (k + n))).comp (fderiv ℝ (graphRest σ c e ρ s) 0) from
      (hasFDerivAt_pi'.1 ((h.contDiffAt_graphRest_at (by simp [h.radius_pos s])).differentiableAt
        (by simp)).hasFDerivAt (Fin.last (k + n))).fderiv] at h0

/-- The height of the model. -/
theorem restModel_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    restModel σ c e ρ s v (Fin.last (k + n)) = 2⁻¹ * graphHessian σ c e ρ s 0 v v := by
  simp [restModel, h.fderiv_graphRest_last]

/-- The second derivatives of the height of the model. -/
theorem fderiv_fderiv_restModel_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ fun w ↦ restModel σ c e ρ s w (Fin.last (k + n))) v =
      graphHessian σ c e ρ s 0 := by
  set B := graphHessian σ c e ρ s 0
  have hfun : (fun w ↦ restModel σ c e ρ s w (Fin.last (k + n))) =
      fun w ↦ ((2⁻¹ : ℝ) • B) w w := funext fun w ↦ by simp [h.restModel_last, B]
  rw [hfun, SecondDerivative.fderiv_fderiv_bilin_self]
  refine ContinuousLinearMap.ext fun y ↦ ContinuousLinearMap.ext fun z ↦ ?_
  simp [B, h.graphHessian_comm s z y]
  ring

variable {r : ExtSimplex l → ℝ} (hr : ExtSimplex.IsSmooth r)
  (hcut : ∀ s, IsCutRadius j σ c e ρ s (r s))
include hcut

/-- Three times the radii are inside the balls. -/
theorem norm_lt_of_lt {s : ExtSimplex l} {v : Fin (n + 1) → ℝ} (hv : ‖v‖ < 3 * r s) :
    ‖v‖ < 3 * ρ s := by
  linarith [(hcut s).2.1, h.radius_pos s]

omit h in
/-- On the ball the displacement is unchanged. -/
theorem cutRest_of_norm_le {s : ExtSimplex l} {v : Fin (n + 1) → ℝ} (hv : ‖v‖ ≤ r s) :
    cutRest σ c e ρ r v s = graphRest σ c e ρ s v := by
  rw [cutRest, cutoff_of_norm_le (hcut s).1 _ hv, add_sub_cancel]

omit h hcut in
/-- The height of the continued displacement. -/
theorem cutRest_last (s : ExtSimplex l) :
    (fun v ↦ cutRest σ c e ρ r v s (Fin.last (k + n))) = fun v ↦
      restModel σ c e ρ s v (Fin.last (k + n)) + cutoff (r s)
        (fun w ↦ graphHeight σ c e ρ s w - restModel σ c e ρ s w (Fin.last (k + n))) v :=
  rfl

/-- **The Hessians of the continued height** are near that at the centre. -/
theorem exists_norm_hessian_sub_le (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    ∃ u ∈ closedBall (0 : Fin (n + 1) → ℝ) 2,
      ‖fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v -
          graphHessian σ c e ρ s 0‖ ≤
        cutFactor n * ‖graphHessian σ c e ρ s (r s • u) - graphHessian σ c e ρ s 0‖ := by
  set B := graphHessian σ c e ρ s 0
  set m₀ : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ restModel σ c e ρ s w (Fin.last (k + n))
  have hm : ContDiff ℝ ∞ m₀ :=
    (contDiff_apply ℝ ℝ (Fin.last (k + n))).comp (h.contDiff_restModel_at s)
  set g : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ graphHeight σ c e ρ s w - m₀ w
  have hg : ∀ w, ‖w‖ < 3 * r s → ContDiffAt ℝ ∞ g w := fun w hw ↦
    (h.contDiffAt_graphHeight_at (h.norm_lt_of_lt hcut hw)).sub hm.contDiffAt
  have h0 : ‖(0 : Fin (n + 1) → ℝ)‖ < 3 * r s := by simp [(hcut s).1]
  have hg0 : g 0 = 0 := by simp [g, m₀, h.graphHeight_zero, h.restModel_last]
  have hm1 : fderiv ℝ m₀ 0 = 0 := by
    have hfun : m₀ = fun w ↦ ((2⁻¹ : ℝ) • B) w w :=
      funext fun w ↦ by simp [m₀, h.restModel_last, B]
    rw [hfun, SecondDerivative.fderiv_bilin_self]
    simp
  have hg1 : fderiv ℝ g 0 = 0 := by
    rw [show g = graphHeight σ c e ρ s - m₀ from rfl, fderiv_sub
      ((h.contDiffAt_graphHeight_at (h.norm_lt_of_lt hcut h0)).differentiableAt (by simp))
      (hm.differentiable (by simp) 0), h.fderiv_graphHeight_zero, hm1, sub_zero]
  have hg2 : ∀ w, ‖w‖ < 3 * r s →
      fderiv ℝ (fderiv ℝ g) w = graphHessian σ c e ρ s w - B := fun w hw ↦ by
    have hev : fderiv ℝ g =ᶠ[𝓝 w] fun x ↦ fderiv ℝ (graphHeight σ c e ρ s) x - fderiv ℝ m₀ x := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with x hx
      exact fderiv_sub ((h.contDiffAt_graphHeight_at (h.norm_lt_of_lt hcut hx)).differentiableAt
        (by simp)) (hm.differentiable (by simp) x)
    rw [hev.fderiv_eq, fderiv_fun_sub
      (((h.contDiffAt_graphHeight_at (h.norm_lt_of_lt hcut hw)).fderiv_right (m := ∞)
        le_rfl).differentiableAt (by simp))
      ((hm.fderiv_right (m := ∞) le_rfl).differentiable (by simp) w),
      h.fderiv_fderiv_restModel_last s w]
    rfl
  have hc : ContinuousOn (fun u ↦ ‖graphHessian σ c e ρ s (r s • u) - B‖)
      (closedBall (0 : Fin (n + 1) → ℝ) 2) := fun u hu ↦ by
    have hu' : ‖r s • u‖ < 3 * ρ s := h.norm_lt_of_lt hcut (by
      rw [norm_smul, Real.norm_of_nonneg (hcut s).1.le]
      nlinarith [mem_closedBall_zero_iff.1 hu, (hcut s).1])
    exact (((ContinuousAt.comp (g := fun p : ExtSimplex l × (Fin (n + 1) → ℝ) ↦
        graphHessian σ c e ρ p.1 p.2) (f := fun u ↦ (s, r s • u))
      (h.continuousAt_graphHessian hu')
      ((continuous_const.prodMk (continuous_id.const_smul (r s))).continuousAt)).sub
        continuousAt_const).norm).continuousWithinAt
  obtain ⟨u, hu, hmax⟩ := (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 2).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_two⟩ hc
  refine ⟨u, hu, ?_⟩
  have hball : ContDiffOn ℝ ∞ g (ball 0 (3 * r s)) := fun w hw ↦
    (hg w (mem_ball_zero_iff.1 hw)).contDiffWithinAt
  have hbound := (exists_cutoff_bound (Fin (n + 1) → ℝ) ℝ).choose_spec.2 (r s) _ g (hcut s).1
    hball hg0 hg1 (fun w hw ↦ by
      have hw' : (r s)⁻¹ • w ∈ closedBall (0 : Fin (n + 1) → ℝ) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hcut s).1.le,
          inv_mul_le_iff₀ (hcut s).1, mul_comm]
        exact mem_closedBall_zero_iff.1 hw
      have h' : ‖graphHessian σ c e ρ s (r s • (r s)⁻¹ • w) - B‖ ≤ _ := hmax hw'
      rw [smul_inv_smul₀ (hcut s).1.ne'] at h'
      rw [hg2 w (by linarith [mem_closedBall_zero_iff.1 hw, (hcut s).1])]
      exact h') v
  refine le_trans (le_of_eq (congrArg norm ?_)) hbound
  have hcs : ContDiff ℝ ∞ (cutoff (r s) g) := (contDiff_cutoff (P := ℝ)
    (ρ := fun _ ↦ r s) contDiff_const (fun _ ↦ (hcut s).1) (g := fun _ ↦ g)
    fun w p hw ↦ ContDiffAt.comp (g := g) (f := Prod.fst) (w, p) (hg w hw) contDiffAt_fst).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  rw [cutRest_last, show (fun w ↦ m₀ w + cutoff (r s) g w) = m₀ + cutoff (r s) g from rfl,
    show fderiv ℝ (m₀ + cutoff (r s) g) = fun x ↦ fderiv ℝ m₀ x + fderiv ℝ (cutoff (r s) g) x from
      funext fun x ↦ fderiv_add (hm.differentiable (by simp) x) (hcs.differentiable (by simp) x),
    fderiv_fun_add ((hm.fderiv_right (m := ∞) le_rfl).differentiable (by simp) v)
      ((hcs.fderiv_right (m := ∞) le_rfl).differentiable (by simp) v),
    h.fderiv_fderiv_restModel_last s v, add_sub_cancel_left]

omit h in
/-- At the centre the Hessian is unchanged. -/
theorem hessian_cutRest_zero (s : ExtSimplex l) :
    fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) 0 =
      graphHessian σ c e ρ s 0 := by
  have hev : (fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) =ᶠ[𝓝 0]
      graphHeight σ c e ρ s := by
    filter_upwards [closedBall_mem_nhds (0 : Fin (n + 1) → ℝ) (hcut s).1] with w hw
    rw [cutRest_of_norm_le hcut (mem_closedBall_zero_iff.1 hw)]
    rfl
  exact hev.fderiv.fderiv_eq

include hr in
/-- The continued displacement is smooth. -/
theorem contDiff_cutRest : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    cutRest σ c e ρ r q.1 (toSimplex q.2) :=
  h.contDiff_restModel.add (contDiff_cutoff (g := fun p : Fin (l + 1) → ℝ ↦ fun w ↦
      graphRest σ c e ρ (toSimplex p) w - restModel σ c e ρ (toSimplex p) w)
    (contDiff_toSimplex_of_isSmooth hr) (fun _ ↦ (hcut _).1) fun _ _ hw ↦
      (h.contDiffAt_graphRest (h.norm_lt_of_lt hcut hw)).sub h.contDiff_restModel.contDiffAt)

omit hcut in
/-- The model has no coordinates. -/
theorem leftInverse_restModel (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    leftInverse (e s) (restModel σ c e ρ s v) = 0 := by
  have h1 : leftInverse (e s) (Pi.single (Fin.last (k + n)) 1) = 0 :=
    leftInverse_lastUnit_of_last (h.frame_last s)
  have h2 : leftInverse (e s) (fderiv ℝ (graphRest σ c e ρ s) 0 v) = 0 := by
    have hd : HasFDerivAt (fun w ↦ leftInverse (e s) (graphRest σ c e ρ s w))
        ((leftInverse (e s)).comp (fderiv ℝ (graphRest σ c e ρ s) 0)) 0 :=
      (leftInverse (e s)).hasFDerivAt.comp 0 ((h.contDiffAt_graphRest_at
        (by simp [h.radius_pos s])).differentiableAt (by simp)).hasFDerivAt
    have hev : (fun w ↦ leftInverse (e s) (graphRest σ c e ρ s w)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [closedBall_mem_nhds (0 : Fin (n + 1) → ℝ)
        (show 0 < 3 * ρ s by linarith [h.radius_pos s])] with w hw
      exact h.leftInverse_graphRest s (mem_closedBall_zero_iff.1 hw)
    exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hev)) v
  rw [restModel, map_add, map_smul, h1, h2, smul_zero, add_zero]

/-- The continued displacement has no coordinates. -/
theorem leftInverse_cutRest (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    leftInverse (e s) (cutRest σ c e ρ r v s) = 0 := by
  rw [cutRest, map_add, h.leftInverse_restModel, zero_add]
  rcases lt_or_ge ‖v‖ (2 * r s) with hv | hv
  · rw [cutoff, map_smul, map_sub, h.leftInverse_restModel, h.leftInverse_graphRest s
      (by linarith [h.norm_lt_of_lt hcut (show ‖v‖ < 3 * r s by linarith [(hcut s).1])]),
      sub_zero, smul_zero]
  · rw [cutoff_of_le_norm (hcut s).1 _ hv, map_zero]

omit h hcut in
/-- The bound at a vector, from the unit sphere. -/
theorem abs_hessian_sub_le {s : ExtSimplex l} {v z : Fin (n + 1) → ℝ} {b : ℝ}
    (hb : ‖fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v -
      graphHessian σ c e ρ s 0‖ ≤ b) :
    |fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v z z -
      graphHessian σ c e ρ s 0 z z| ≤ b * ‖z‖ ^ 2 := by
  have h2 := ((fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v -
    graphHessian σ c e ρ s 0).le_opNorm₂ z z)
  rw [sub_apply, sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

/-- **The continued Hessians are positive** where the rows vanish. -/
theorem hessian_cutRest_pos {s : ExtSimplex l} {v z : Fin (n + 1) → ℝ} (hz : z ≠ 0)
    (hR : RowsVanish j e s z) :
    0 < fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v z z := by
  obtain ⟨u, hu, hb⟩ := h.exists_norm_hessian_sub_le hcut s v
  have hn := norm_pos_iff.2 hz
  have h1 := ((hcut s).2.2 u hu (‖z‖⁻¹ • z) (by simp [norm_smul, hn.ne'])).1
    fun a ha ↦ by simp [hR a ha]
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 := (abs_le.1 (abs_hessian_sub_le (z := z) hb)).1
  have h3 := mul_lt_mul_of_pos_left h1 (pow_pos hn 2)
  field_simp at h3
  nlinarith

/-- **They are negative** on the complement at the centre. -/
theorem hessian_cutRest_neg {s : ExtSimplex l} {v z : Fin (n + 1) → ℝ} (hz : z ≠ 0)
    (hR : ∀ y, RowsVanish j e s y →
      fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) 0 z y = 0) :
    fderiv ℝ (fderiv ℝ fun w ↦ cutRest σ c e ρ r w s (Fin.last (k + n))) v z z < 0 := by
  rw [hessian_cutRest_zero hcut] at hR
  obtain ⟨u, hu, hb⟩ := h.exists_norm_hessian_sub_le hcut s v
  have hn := norm_pos_iff.2 hz
  have h1 := ((hcut s).2.2 u hu (‖z‖⁻¹ • z) (by simp [norm_smul, hn.ne'])).2
    fun y hy ↦ by simp [hR y hy]
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 := (abs_le.1 (abs_hessian_sub_le (z := z) hb)).2
  have h3 := mul_lt_mul_of_pos_left h1 (pow_pos hn 2)
  field_simp at h3
  nlinarith

include hr in
/-- **The saddle graph.** -/
def cutGraph : SaddleGraph k n j l where
  centre := c
  frame := e
  rest := cutRest σ c e ρ r
  smooth_centre := h.smooth
  smooth_frame := h.smooth_frame
  injective_frame := h.injective_frame
  frame_last := h.frame_last
  exists_row_axis := h.exists_row_axis
  contDiff_rest := h.contDiff_cutRest hr hcut
  leftInverse_rest := h.leftInverse_cutRest hcut
  rest_zero s := by
    rw [cutRest_of_norm_le hcut (by simpa using (hcut s).1.le), h.graphRest_zero]
  fderiv_last_zero s := by
    refine (EventuallyEq.fderiv_eq ?_).trans (h.fderiv_graphHeight_zero s)
    filter_upwards [closedBall_mem_nhds (0 : Fin (n + 1) → ℝ) (hcut s).1] with w hw
    rw [cutRest_of_norm_le hcut (mem_closedBall_zero_iff.1 hw)]
    rfl
  hessian_pos _ _ _ := h.hessian_cutRest_pos hcut
  hessian_neg _ _ _ := h.hessian_cutRest_neg hcut

include hr in
/-- **The saddle graph lifts to the family.** -/
theorem isLift_cutGraph : (h.cutGraph hr hcut).IsLift σ r (graphNear σ c e ρ r) where
  continuous_radius := ExtSimplex.IsSmooth.continuous hr
  radius_pos s := (hcut s).1
  point_mem s v hv := by
    have hv' : ‖v‖ ≤ 3 * ρ s := by linarith [(hcut s).2.1, h.radius_pos s]
    obtain ⟨⟨_, -, -, hm⟩, -⟩ := isGraphPoint_graphLift (h.exists_ball s) hv'
    show ((0 : Fin 0 → ℝ), c s + e s v + cutRest σ c e ρ r v s, s) ∈ σ.M
    rwa [cutRest_of_norm_le hcut hv.le, graphRest, sub_sub, add_sub_cancel]
  isOpen_near := h.isOpen_graphNear h.continuous_radius (fun t ↦ (h.radius_pos t).le)
    (ExtSimplex.IsSmooth.continuous hr)
  centre_mem_near s := by
    obtain ⟨δ, hb⟩ := h.exists_ball s
    exact ⟨by simpa [cutGraph, IsFramedCentre.graphCoord_centre] using (hcut s).1, δ, hb,
      by simpa [cutGraph] using hb.pos⟩
  eq_point y s hm := fun ⟨hv, δ, hb, hd⟩ ↦ by
    refine ⟨hv, ?_⟩
    show y = c s + e s (graphCoord c e s y) + cutRest σ c e ρ r (graphCoord c e s y) s
    rw [cutRest_of_norm_le hcut hv.le, graphRest, graphLift_eq ⟨δ, hb, hd, hm⟩ rfl]
    abel

end IsSaddleChart

end TangleGeneral.Higher
