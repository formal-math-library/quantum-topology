/-
Tests for Ricci flows and maximal Ricci flows.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Warped
import Canon.Lemmas.RicciFlow.Setting
import Canon.Riemannian.RicciFlow
import Canon.Riemannian.Witnesses

/-!
# Tests for Ricci flows

* Metrics of constant curvature move by homotheties: the round two-sphere shrinks as `1 - 2 t`
  and its flow is maximal at `t = 1/2`; the flat metric stands still for all times; for
  `κ ≤ 0` the flow exists for all `t ≥ 0`.
* A round sphere standing still is not a flow, nor is a flat metric that jumps; a single time and
  two separate intervals are not intervals of a flow; only the values on the interval matter.
* The flows are the smooth families with `HasDerivWithinAt` time derivative `-2 Ric`.
* Parabolic rescaling `c g(t / c)` takes flows to flows.
* A flow that can be continued is not maximal.
-/

namespace Riemannian.RicciFlowSanity

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The flat metric has constant curvature zero. -/
theorem flat_curvature (n : ℕ) :
    HasConstantCurvature (flatMetric (EuclideanSpace ℝ (Fin n))) 0 :=
  fun _e he _y hy _u _v huv => SpaceForm.sectionalCurvature_innerSL he hy huv

/-- The flat metric stands still for all times. -/
theorem flat_static (n : ℕ) :
    IsRicciFlowOn (fun _ => flatMetric (EuclideanSpace ℝ (Fin n))) univ where
  ordConnected := ordConnected_univ
  nontrivial := ⟨0, trivial, 1, trivial, zero_ne_one⟩
  contDiffOn_chartMetric e he :=
    (contDiffOn_chartMetric (flatMetric (EuclideanSpace ℝ (Fin n))) he).comp
      contDiff_snd.contDiffOn fun p hp => hp.2
  derivWithin_inner t _ x v w := by
    refine HasDerivWithinAt.derivWithin ?_ uniqueDiffWithinAt_univ
    rw [(flat_curvature n).ricciTensor_eq]
    simpa using hasDerivWithinAt_const t univ ((flatMetric (EuclideanSpace ℝ (Fin n))).inner x v w)

/-- The unit two-sphere shrinks by the factor `1 - 2 t` until the time `1/2`. -/
theorem exists_shrinking_sphere :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => TangentSpace (𝓡 2) x),
      IsRicciFlowOn g (Ico 0 (1 / 2)) ∧ g 0 = sphereRoundMetric 2 ∧
        ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ x v w,
          (g t).inner x v w = (1 - 2 * t) * (sphereRoundMetric 2).inner x v w := by
  have h := hasConstantCurvature_sphereRoundMetric 2
  have hpos : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (0 : ℝ) < 1 - 2 * ((2 : ℕ) - 1) * 1 * t := fun t ht => by
    have := ht.2
    push_cast
    linarith
  refine ⟨homotheticFlow (sphereRoundMetric 2) 1,
    isRicciFlowOn_homotheticFlow h ordConnected_Ico ?_ hpos, ?_, fun t ht x v w => ?_⟩
  · exact ⟨0, ⟨le_rfl, by norm_num⟩, 1 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · simp [homotheticFlow, scaleMetric]
  · rw [homotheticFlow, scaleMetric_inner (hpos t ht)]
    push_cast
    ring

/-- The flow of the unit two-sphere is maximal at `1/2`. -/
theorem exists_maximal_sphere :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => TangentSpace (𝓡 2) x),
      IsMaximalRicciFlow g (1 / 2) ∧ g 0 = sphereRoundMetric 2 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine ⟨homotheticFlow (sphereRoundMetric 2) 1, ?_, by simp [homotheticFlow, scaleMetric]⟩
  convert isMaximalRicciFlow_homotheticFlow (hasConstantCurvature_sphereRoundMetric 2) le_rfl one_pos
    using 2
  norm_num

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g g' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A metric of constant curvature at most zero flows for all times `t ≥ 0`. -/
theorem exists_immortal (hn : 1 ≤ n)
    {g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ} (hκ : κ ≤ 0) (h : HasConstantCurvature g₀ κ) :
    ∃ g, IsRicciFlowOn g (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x v w,
      (g t).inner x v w = (1 - 2 * ((n : ℝ) - 1) * κ * t) * g₀.inner x v w := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < 1 - 2 * ((n : ℝ) - 1) * κ * t := fun t ht => by
    have : 2 * ((n : ℝ) - 1) * κ * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hκ) ht
    linarith
  exact ⟨homotheticFlow g₀ κ, isRicciFlowOn_homotheticFlow h ordConnected_Ici
    ⟨0, self_mem_Ici, 1, zero_le_one (α := ℝ), zero_ne_one⟩ hpos,
    fun t ht x v w => scaleMetric_inner (hpos t ht) x v w⟩

/-- A round two-sphere standing still is not a Ricci flow on any set of times. -/
theorem not_static_sphere (I : Set ℝ) :
    ¬ IsRicciFlowOn (fun _ => sphereRoundMetric 2) I := fun h => by
  obtain ⟨a, ha, b, hb, hab⟩ := h.nontrivial.exists_lt
  have hI := h.ordConnected.out ha hb
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let v : TangentSpace (𝓡 2) x := (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h1 := (h.hasDerivWithinAt_inner a ha x v v).mono hI
  have h2 := (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)).eq_deriv _ h1
    (hasDerivWithinAt_const a _ _)
  rw [(hasConstantCurvature_sphereRoundMetric 2).ricciTensor_eq] at h2
  have hv : v ≠ 0 := fun hv0 => by
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := hv0
    simpa using congrArg norm h0
  have := (sphereRoundMetric 2).pos x v hv
  norm_num at h2
  linarith

/-- One time is not an interval of a Ricci flow. -/
theorem not_single_time (n : ℕ) :
    ¬ IsRicciFlowOn (fun _ => flatMetric (EuclideanSpace ℝ (Fin n))) {0} :=
  fun h => not_nontrivial_singleton h.nontrivial

/-- Two separate intervals are not an interval of a Ricci flow. -/
theorem not_two_intervals (n : ℕ) :
    ¬ IsRicciFlowOn (fun _ => flatMetric (EuclideanSpace ℝ (Fin n))) (Icc 0 1 ∪ Icc 2 3) :=
  fun h => by
    have := h.ordConnected.out (Or.inl (left_mem_Icc.2 zero_le_one))
      (Or.inr (right_mem_Icc.2 (by norm_num : (2 : ℝ) ≤ 3)))
      (show (3 / 2 : ℝ) ∈ Icc (0 : ℝ) 3 by constructor <;> norm_num)
    rcases this with h' | h' <;> norm_num at h'

/-- A flat metric that jumps to another flat metric is no Ricci flow, though its coefficients
are constant before and after the jump. -/
theorem not_jumping_flat :
    ¬ IsRicciFlowOn (fun t : ℝ => if t < 1 then flatMetric (EuclideanSpace ℝ (Fin 1))
      else scaleMetric (flatMetric (EuclideanSpace ℝ (Fin 1))) 2) univ := fun h => by
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let v : TangentSpace (𝓡 1) x := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv : v ≠ 0 := fun hv0 => by
    have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := hv0
    simpa using congrArg norm h1
  have hc := (h.hasDerivWithinAt_inner 1 trivial x v v).continuousWithinAt
  rw [continuousWithinAt_univ] at hc
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hl' : Filter.Tendsto (fun s : ℝ => (if s < 1 then flatMetric (EuclideanSpace ℝ (Fin 1))
      else scaleMetric (flatMetric (EuclideanSpace ℝ (Fin 1))) 2).inner x v v)
      (nhdsWithin 1 (Iio 1)) (nhds ((flatMetric (EuclideanSpace ℝ (Fin 1))).inner x v v)) :=
    tendsto_const_nhds.congr' <| Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
      simp only [if_pos (mem_Iio.1 hs)]
  have he := tendsto_nhds_unique hl hl'
  rw [if_neg (lt_irrefl _), scaleMetric_inner two_pos] at he
  have := (flatMetric (EuclideanSpace ℝ (Fin 1))).pos x v hv
  linarith

/-- The flows are the smooth families in which every `g_t(v, w)` is differentiable in time with
derivative `-2 Ric_{g_t}(v, w)`, on an interval with more than one point. -/
theorem iff_hasDerivWithinAt {I : Set ℝ} :
    IsRicciFlowOn g I ↔ I.OrdConnected ∧ I.Nontrivial ∧
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2)
        (I ×ˢ e.target)) ∧
      ∀ t ∈ I, ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
        HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) I t :=
  ⟨fun h => ⟨h.ordConnected, h.nontrivial, h.contDiffOn_chartMetric, h.hasDerivWithinAt_inner⟩,
    fun h => .of_hasDerivWithinAt h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- Only the metrics at the times of the interval matter. -/
theorem congr_on {I : Set ℝ} (h : IsRicciFlowOn g I) (he : ∀ t ∈ I, g' t = g t) :
    IsRicciFlowOn g' I where
  ordConnected := h.ordConnected
  nontrivial := h.nontrivial
  contDiffOn_chartMetric e hc :=
    (h.contDiffOn_chartMetric e hc).congr fun p hp => by rw [he p.1 hp.1]
  derivWithin_inner t ht x v w := by
    refine HasDerivWithinAt.derivWithin ?_
      (uniqueDiffWithinAt_of_ordConnected h.ordConnected h.nontrivial ht)
    rw [he t ht]
    exact (h.hasDerivWithinAt_inner t ht x v w).congr (fun s hs => by rw [he s hs]) (by rw [he t ht])

/-- A flow restricts to every subinterval with more than one point. -/
theorem restrict {I J : Set ℝ} (h : IsRicciFlowOn g I) (hJ : J ⊆ I) (hc : J.OrdConnected)
    (hn : J.Nontrivial) : IsRicciFlowOn g J :=
  h.mono hJ hc hn

/-- A flow can be moved in time. -/
theorem translate {a b c : ℝ} (h : IsRicciFlowOn g (Ico a b)) :
    IsRicciFlowOn (fun t => g (t - c)) (Ico (a + c) (b + c)) := by
  simpa using h.comp_sub c

/-- Multiplying a metric by a positive number leaves the Ricci tensor as it is. -/
theorem ricciTensor_scaleMetric
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {c : ℝ} (hc : 0 < c) (x : M)
    (v w : TangentSpace (𝓡 n) x) : ricciTensor (scaleMetric g₀ c) x v w = ricciTensor g₀ x v w := by
  rw [ricciTensor, ricciTensor, show chartMetric (scaleMetric g₀ c).inner _ = fun z => c •
    chartMetric g₀.inner (chartAt (EuclideanSpace ℝ (Fin n)) x) z from
      funext (chartMetric_scaleMetric hc _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i)
    (LeviCivita.curvature_const_smul hc.ne' (chartMetric g₀.inner _) _ _ _ _)

/-- Parabolic rescaling: with `g t` also `c g (t / c)` is a Ricci flow, for `c > 0`. -/
theorem rescale {a b c : ℝ} (h : IsRicciFlowOn g (Ico a b)) (hc : 0 < c) :
    IsRicciFlowOn (fun t => scaleMetric (g (t / c)) c) (Ico (c * a) (c * b)) := by
  have hmaps : MapsTo (fun t => t / c) (Ico (c * a) (c * b)) (Ico a b) := fun t ht =>
    ⟨(le_div_iff₀ hc).2 (by linarith [ht.1]), (div_lt_iff₀ hc).2 (by linarith [ht.2])⟩
  obtain ⟨p, hp⟩ := h.nontrivial.nonempty
  have hab : c * a < c * b := mul_lt_mul_of_pos_left (hp.1.trans_lt hp.2) hc
  refine .of_hasDerivWithinAt ordConnected_Ico ⟨c * a, ⟨le_rfl, hab⟩, (c * a + c * b) / 2,
    ⟨by linarith, by linarith⟩, by linarith⟩ (fun e he => ?_) (fun t ht x v w => ?_)
  · have h0 := ((h.contDiffOn_chartMetric e he).comp
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1 / c, p.2))
      ((contDiff_fst.div_const c).prodMk contDiff_snd).contDiffOn
      (s := Ico (c * a) (c * b) ×ˢ e.target) (fun q hq => ⟨hmaps hq.1, hq.2⟩)).const_smul c
    exact h0.congr fun q _ => chartMetric_scaleMetric hc e q.2
  · have h1 : HasDerivWithinAt (fun s => s / c) (1 / c) (Ico (c * a) (c * b)) t :=
      ((hasDerivAt_id t).div_const c).hasDerivWithinAt
    have h2 := ((h.hasDerivWithinAt_inner (t / c) (hmaps ht) x v w).scomp t h1 hmaps).const_mul c
    rw [ricciTensor_scaleMetric _ hc]
    refine (h2.congr (fun s _ => scaleMetric_inner hc x v w)
      (scaleMetric_inner hc x v w)).congr_deriv ?_
    simp only [smul_eq_mul]
    field_simp

/-- The flat plane is not a maximal flow on `[0, 1)`, whatever its values after that time. -/
theorem not_maximal_flat
    (g₁ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) => TangentSpace (𝓡 2) x)) :
    ¬ IsMaximalRicciFlow
      (fun t => if t < 1 then flatMetric (EuclideanSpace ℝ (Fin 2)) else g₁) 1 := fun h => by
  obtain ⟨t, ht, hne⟩ := h.2 2 one_lt_two _
    ((flat_static 2).mono (subset_univ _) ordConnected_Ico
      ⟨0, ⟨le_rfl, two_pos⟩, 1, ⟨zero_le_one, one_lt_two⟩, zero_ne_one⟩)
  exact hne (if_pos ht.2).symm

/-- The flow of the sphere stopped at half its life is not maximal. -/
theorem not_maximal_stopped :
    ∀ g, IsMaximalRicciFlow g (1 / 2) → g 0 = sphereRoundMetric 2 → ¬ IsMaximalRicciFlow g (1 / 4) :=
  fun g h _ h' => by
    obtain ⟨t, _, hne⟩ := h'.2 (1 / 2) (by norm_num) g h.1
    exact hne rfl

/-- A sphere standing still is not maximal, not being a flow. -/
theorem not_maximal_static_sphere : ¬ IsMaximalRicciFlow (fun _ => sphereRoundMetric 2) 1 :=
  fun h => not_static_sphere _ h.1

/-- A maximal flow has positive end time. -/
theorem maximal_end_pos {T : ℝ} (h : IsMaximalRicciFlow g T) : 0 < T := by
  obtain ⟨a, ha⟩ := h.1.nontrivial.nonempty
  exact ha.1.trans_lt ha.2

end Riemannian.RicciFlowSanity
