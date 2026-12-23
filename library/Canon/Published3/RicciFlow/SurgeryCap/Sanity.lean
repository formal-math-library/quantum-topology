/-
Tests for the caps of a surgery.
-/
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.MetricCloseness
import Canon.Lemmas.Links3.Riemannian.SelfCloseness
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Published3.RicciFlow.StandardSolution.Sanity
import Canon.Published3.RicciFlow.SurgeryCap

/-!
# Tests for the caps of a surgery

* A standard initial metric is an almost standard cap of every quality. Multiples of a metric have
  the same caps, and a cap of some quality contains one of every worse quality.
* An almost standard cap is open in the manifold, and its core is compact. Its lengths and its Ricci
  curvature are close to those of the standard initial metric, so no flat manifold has good caps.
* The surgered metric is a metric. It is that of the neck where nothing is cut or bent, the bent
  neck before the gluing, and the bent cap after it. A bent round cylinder is what surgery on the
  round cylinder gives.
-/

namespace Published3.RicciFlow.SurgeryCapSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Bundle Set
open _root_.Riemannian (ball HasConstantCurvature ricciTensor scaleMetric)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Cap

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x)}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
  {δ δ' : ℝ} {U V : Set M} {p : M}

/-- A ball of a standard initial metric about the tip is an almost standard cap. -/
theorem isAlmostStandardCap_self (h : IsStandardInitialMetric g₀) (hδ : 0 < δ) :
    IsAlmostStandardCap g₀ g₀ δ (ball g₀ 0 (5 + 1 / δ)) (closure (ball g₀ 0 5)) 0 := by
  refine ⟨h, hδ, 1, id, one_pos,
    ⟨(Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _, injOn_id _, 0,
      ⟨le_rfl, hδ⟩, fun x _ => ?_⟩, image_id _, image_id _, rfl⟩
  have h0 : capDifference g₀ g₀ 1 id = fun _ _ => 0 := by
    funext I y
    have h1 (u v : E3) :
        Riemannian.pullbackMetric (F := E3) g₀ id y u v = g₀.inner y u v := by
      change g₀.inner y (mfderiv (𝓡 3) (𝓡 3) (id : E3 → E3) y u)
        (mfderiv (𝓡 3) (𝓡 3) (id : E3 → E3) y v) = _
      rw [mfderiv_id]
      rfl
    exact sub_eq_zero.2 ((one_mul _).trans (h1 _ _))
  refine (Finset.sum_eq_zero fun j _ => ?_).trans_le (sq_nonneg 0)
  rw [h0, Riemannian.iteratedCovariantDerivative_zero (m := 2) g₀.inner j]
  simp [Riemannian.tensorNormSq, Riemannian.tensorInner]

/-- An almost standard cap contains one of every worse quality, with the same core and tip. -/
theorem exists_isAlmostStandardCap_of_le (h : IsAlmostStandardCap g₀ g δ U V p) (hδ : δ ≤ δ') :
    ∃ U' ⊆ U, IsAlmostStandardCap g₀ g δ' U' V p := by
  obtain ⟨h0, hδ0, Q, ψ, hQ, ⟨hψ, hi, ε, hε, hc⟩, rfl, hV, hp⟩ := h
  have hinv : 1 / δ' ≤ 1 / δ := one_div_le_one_div_of_le hδ0 hδ
  have hb : ball g₀ 0 (5 + 1 / δ') ⊆ ball g₀ 0 (5 + 1 / δ) :=
    _root_.Riemannian.ball_subset_ball g₀ 0 (by linarith)
  refine ⟨_, image_mono hb, h0, hδ0.trans_le hδ, Q, ψ, hQ, ⟨fun x => hψ ⟨x, hb x.2⟩, hi.mono hb,
    ε, ⟨hε.1, hε.2.trans_le hδ⟩, fun x hx => (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by gcongr)) fun j _ _ => ?_).trans (hc x (hb hx))⟩, rfl, hV, hp⟩
  exact Riemannian.CovariantTensor.tensorNormSq_nonneg (fun u v => g₀.symm x u v)
    (fun u hu => g₀.pos x u hu) _

/-- The multiples of a metric have the same almost standard caps. -/
theorem isAlmostStandardCap_scaleMetric (h : IsAlmostStandardCap g₀ g δ U V p) {c : ℝ}
    (hc : 0 < c) : IsAlmostStandardCap g₀ (scaleMetric g c) δ U V p := by
  obtain ⟨h0, hδ0, Q, ψ, hQ, h⟩ := h
  have hg (p : M) (v w : TangentSpace (𝓡 3) p) :
      Q / c * (scaleMetric g c).inner p v w = Q * g.inner p v w := by
    rw [_root_.Riemannian.scaleMetric_inner hc, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  have hf : capDifference g₀ (scaleMetric g c) (Q / c) ψ = capDifference g₀ g Q ψ := by
    funext I z
    exact congrArg (· - _) (hg _ _ _)
  exact ⟨h0, hδ0, Q / c, ψ, div_pos hQ hc, by rwa [IsCapMap, hf]⟩

/-- The closure of a ball of a complete metric is compact and lies in the larger balls. -/
private theorem isCompact_closure_ball [T2Space M] [PreconnectedSpace M]
    (hg : _root_.Riemannian.IsComplete g) {r s : ℝ} (hrs : r < s) :
    IsCompact (closure (ball g p r)) ∧ closure (ball g p r) ⊆ ball g p s := by
  obtain ⟨d, hd', hd⟩ := _root_.Riemannian.exists_metricSpace g
  let _ : MetricSpace M := d.replaceTopology hd'.symm
  have : ProperSpace M := _root_.Riemannian.properSpace_of_isComplete g hg hd
  rw [_root_.Riemannian.ball_eq_metricBall hd p r, _root_.Riemannian.ball_eq_metricBall hd p s]
  exact ⟨(isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall,
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hrs)⟩

/-- An almost standard cap is open in the manifold. Its core is compact, and the tip lies in it. -/
theorem isOpen_of_isAlmostStandardCap (h : IsAlmostStandardCap g₀ g δ U V p) :
    IsOpen U ∧ IsCompact V ∧ V ⊆ U ∧ p ∈ V := by
  obtain ⟨h0, hδ0, Q, ψ, hQ, ⟨hψ, -, -⟩, rfl, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := isCompact_closure_ball (p := 0)
    (StandardSolutionSanity.isComplete_of_isStandardInitialMetric h0) (r := 5) (s := 5 + 1 / δ)
    (by simpa using hδ0)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, h1.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono h2),
    image_mono h2,
    mem_image_of_mem _ (subset_closure (_root_.Riemannian.mem_ball_self g₀ 0 (by norm_num)))⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hψ.isLocalHomeomorphOn.map_nhds_eq hx]
  exact Filter.image_mem_map ((_root_.Riemannian.isOpen_ball g₀ 0 _).mem_nhds hx)

/-- Up to scale, the parametrisation of an almost standard cap nearly preserves the lengths. -/
theorem abs_inner_sub_le_of_isCapMap {Q : ℝ} {ψ : E3 → M} {B : Set E3} {x : E3}
    (h : IsCapMap g₀ g δ Q ψ B) (hx : x ∈ B) (v : E3) :
    |Q * g.inner (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v) (mfderiv (𝓡 3) (𝓡 3) ψ x v) - g₀.inner x v v| ≤
      δ * g₀.inner x v v := by
  obtain ⟨-, -, ε, hε, hc⟩ := h
  let B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := g₀.inner x
  have hs : ∀ u w, B₀ u w = B₀ w u := fun u w => g₀.symm x u w
  have hp : ∀ u, u ≠ 0 → 0 < B₀ u u := fun u hu => g₀.pos x u hu
  have h1 : Riemannian.tensorNormSq g₀.inner (capDifference g₀ g Q ψ) x ≤ ε ^ 2 :=
    (Finset.single_le_sum (f := fun j => Riemannian.tensorNormSq g₀.inner
      (Riemannian.iteratedCovariantDerivative g₀.inner (capDifference g₀ g Q ψ) j) x)
      (fun i _ => Riemannian.CovariantTensor.tensorNormSq_nonneg hs hp _)
      (Finset.mem_range.2 (Nat.succ_pos _))).trans (hc x hx)
  have h2 := Riemannian.abs_toForm_le (h := g₀.inner) (y := x) hs hp
    (capDifference g₀ g Q ψ) ![v, v]
  have h3 : (capDifference g₀ g Q ψ).toForm x ![v, v] =
      (Q • Riemannian.pullbackMetric (F := E3) g ψ x - B₀) v v := by
    rw [Riemannian.CovariantTensor.toForm_apply, Riemannian.CovariantTensor.form_eq_sum,
      ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun I => ?_
    rw [Fin.prod_univ_two, mul_comm]
    rfl
  rw [h3] at h2
  have h4 : 0 ≤ B₀ v v := by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    · exact (hp v hv).le
  refine h2.trans ?_
  rw [Fin.prod_univ_two]
  change √(Riemannian.tensorNormSq g₀.inner (capDifference g₀ g Q ψ) x) * (√(B₀ v v) * √(B₀ v v)) ≤
    δ * B₀ v v
  rw [Real.mul_self_sqrt h4]
  exact mul_le_mul_of_nonneg_right
    (((Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq hε.1).le).trans hε.2.le) h4

/-- On an almost standard cap the Ricci curvature is close to that of the standard initial
metric. -/
theorem exists_abs_ricciTensor_sub_le (h : IsAlmostStandardCap g₀ g δ U V p) (hδ : δ ≤ 1 / 2) :
    ∃ ψ : E3 → M, ψ '' ball g₀ 0 (5 + 1 / δ) = U ∧ ψ '' closure (ball g₀ 0 5) = V ∧ ψ 0 = p ∧
      ∀ x ∈ ball g₀ 0 (5 + 1 / δ), ∀ v : E3, |ricciTensor g (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v)
        (mfderiv (𝓡 3) (𝓡 3) ψ x v) - ricciTensor g₀ x v v| ≤ 300 * δ * g₀.inner x v v := by
  obtain ⟨h0, hδ0, Q, ψ, hQ, ⟨hψ, hi, ε, hε, hc⟩, rfl, rfl, rfl⟩ := h
  refine ⟨ψ, rfl, rfl, rfl, fun x hx v => ?_⟩
  set B := ball g₀ 0 (5 + 1 / δ)
  have hB : IsOpen B := _root_.Riemannian.isOpen_ball g₀ 0 _
  have hinj (y : E3) (hy : y ∈ B) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) :=
    ((hψ ⟨y, hy⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  have hm := _root_.Riemannian.Surgery.isMetricOn_pullback_of_injective_mfderiv g hB
    hψ.contMDiffOn hinj
  have hr (y : E3) : _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g₀.inner
      (chartAt E3 y) = g₀.inner :=
    _root_.Riemannian.Coord.chartMetric_of_inner_eq (fun _ => rfl) (chart_mem_atlas _ _)
  have hm₀ : _root_.Riemannian.IsMetricOn (E := E3) g₀.inner B := by
    have h := _root_.Riemannian.isMetricOn_chartMetric g₀ (chart_mem_atlas E3 (0 : E3))
    rw [hr, chartAt_self_eq] at h
    exact ⟨hB, h.contDiffOn.mono (subset_univ B), h.symm, fun y _ => h.pos y (mem_univ y)⟩
  have hs (j : ℕ) (hj : j ≤ 2) : Riemannian.tensorNormSq g₀.inner
      (Riemannian.iteratedCovariantDerivative g₀.inner (capDifference g₀ g Q ψ) j) x ≤ δ ^ 2 := by
    refine (Finset.single_le_sum (f := fun j => Riemannian.tensorNormSq g₀.inner
      (Riemannian.iteratedCovariantDerivative g₀.inner (capDifference g₀ g Q ψ) j) x)
      (fun i _ => Riemannian.CovariantTensor.tensorNormSq_nonneg (hm₀.symm x) (hm₀.pos x hx) _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hj.trans (Nat.le_floor ?_))))).trans
      ((hc x hx).trans (pow_le_pow_left₀ hε.1 hε.2.le 2))
    rw [le_div_iff₀ hδ0]
    push_cast
    linarith
  have h1 := Riemannian.abs_ricci_sub_le (hm.smul hQ) hm₀ hx (S := capDifference g₀ g Q ψ)
    (fun I z => rfl) hδ0.le hδ (hs 0 (by norm_num)) (hs 1 (by norm_num)) (hs 2 le_rfl) v
  have he := chart_mem_atlas E3 (ψ x)
  have hx' := mem_chart_source E3 (ψ x)
  obtain ⟨hτ, hp⟩ := _root_.Riemannian.Surgery.pullsBackNear_pullback_of_contMDiffOn g hB
    hψ.contMDiffOn hx he hx'
  have h2 := _root_.Riemannian.ricci_pullback hm (_root_.Riemannian.isMetricOn_chartMetric g he) hx
    (show (chartAt E3 (ψ x) ∘ ψ) x ∈ _ from (chartAt E3 (ψ x)).map_source hx')
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp v v
  have hd : fderiv ℝ (chartAt E3 (ψ x) ∘ ψ) x v =
      mfderiv (𝓡 3) (𝓡 3) (chartAt E3 (ψ x)) (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (mdifferentiableAt_atlas he hx')
      ((hψ ⟨x, hx⟩).mdifferentiableAt (by simp))]
    rfl
  have h3 : ricciTensor g (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v) (mfderiv (𝓡 3) (𝓡 3) ψ x v) =
      _root_.Riemannian.ricci (fun z => Q • _root_.Riemannian.Surgery.pullback g ψ z) x v v := by
    rw [_root_.Riemannian.ricciTensor_eq_ricci g he hx', ← hd]
    exact h2.trans (hm.ricci_const_smul hx hQ v v).symm
  have h4 : ricciTensor g₀ x v v = _root_.Riemannian.ricci g₀.inner x v v :=
    congrArg (fun m => _root_.Riemannian.ricci m x v v) (hr x)
  rw [show 100 * (3 : ℕ) * δ = 300 * δ by norm_num] at h1
  rw [h3, h4]
  exact h1

/-- No flat three-manifold contains an almost standard cap of good quality. -/
theorem exists_forall_not_isAlmostStandardCap_flat (h₀ : IsStandardInitialMetric g₀) :
    ∃ δ₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
      {δ : ℝ} {U V : Set M} {p : M}, HasConstantCurvature g 0 → δ ≤ δ₀ →
        ¬ IsAlmostStandardCap g₀ g δ U V p := by
  obtain ⟨r, hr⟩ := StandardSolutionSanity.exists_scalarCurvatureAt_eq_one h₀
  let x : E3 := EuclideanSpace.single 0 (|r| + 1)
  have hx : r < ‖x‖ := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self r]
  obtain ⟨R, hR, hxR⟩ : ∃ R > 0, x ∈ ball g₀ 0 R := by
    obtain ⟨d, -, hd⟩ := _root_.Riemannian.exists_metricSpace g₀
    have h0 := @dist_nonneg _ d.toPseudoMetricSpace 0 x
    refine ⟨@dist _ d.toDist 0 x + 1, by linarith, (hd 0 x).trans_lt ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_one _)
  refine ⟨min (1 / 1000) (1 / R), by positivity, fun {M} _ _ _ g δ U V p hg hδ h => ?_⟩
  have hδ0 := h.2.1
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδR : R ≤ 1 / δ := (le_one_div hR hδ0).2 (hδ.trans (min_le_right _ _))
  obtain ⟨ψ, -, -, -, hψ⟩ := exists_abs_ricciTensor_sub_le h (by linarith)
  have h1 (v : E3) : |ricciTensor g₀ x v v| ≤ 300 * δ * g₀.inner x v v := by
    have h2 := hψ x (_root_.Riemannian.ball_subset_ball g₀ 0 (by linarith) hxR) v
    rwa [hg.ricciTensor_eq, mul_zero, zero_mul, zero_sub, abs_neg] at h2
  have hm := _root_.Riemannian.isMetricOn_chartMetric g₀ (chart_mem_atlas E3 x)
  have hy := (chartAt E3 x).map_source (mem_chart_source E3 x)
  obtain ⟨b, hb⟩ := Riemannian.CovariantTensor.exists_orthonormal (hm.symm _) (hm.pos _ hy)
  have h2 := hm.scal_eq_sum hy b fun i j hij => (hb i j).trans (if_neg hij)
  have h3 := (scal_eq_scalarCurvatureAt g₀ x).trans (hr x hx)
  have h4 (i : Fin 3) : _root_.Riemannian.ricci
      (_root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g₀.inner (chartAt E3 x))
      (chartAt E3 x x) (b i) (b i) ≤ 300 * δ := by
    have h5 : g₀.inner x (b i) (b i) = 1 := by
      refine Eq.trans ?_ ((hb i i).trans (if_pos rfl))
      rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g₀.inner x]
      rfl
    have h6 := (abs_le.1 (h1 (b i))).2
    rwa [h5, mul_one] at h6
  have h5 := h2.symm.trans h3
  simp only [hb, if_true, div_one, Fin.sum_univ_three] at h5
  linarith [h4 0, h4 1, h4 2]

end Cap

section Surgered

variable {g₀ m : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {f α s : E3 → ℝ} {x : E3}

/-- Where the neck is neither cut nor bent, its metric does not change. -/
theorem surgeredMetric_eq_neck (hf : f x = 0) (hα : α x = 1) : surgeredMetric g₀ f α m x = m x := by
  simp [surgeredMetric, hf, hα]

/-- Near the tip the surgered metric is a multiple of the standard initial metric. -/
theorem surgeredMetric_eq_cap (hα : α x = 0) :
    surgeredMetric g₀ f α m x = Real.exp (-2 * f x) • g₀ x := by
  simp [surgeredMetric, hα]

/-- Surgery on the round cylinder gives the bent round cylinder, for every cut-off function. -/
theorem surgeredMetric_roundCylinder :
    surgeredMetric roundCylinder f α roundCylinder x = Real.exp (-2 * f x) • roundCylinder x := by
  rw [surgeredMetric, ← add_smul, add_sub_cancel, one_smul]

/-- The surgered metric is positive definite. -/
theorem surgeredMetric_pos (h₀ : 0 ≤ α x) (h₁ : α x ≤ 1) (hg : ∀ v, v ≠ 0 → 0 < g₀ x v v)
    (hm : ∀ v, v ≠ 0 → 0 < m x v v) {v : E3} (hv : v ≠ 0) :
    0 < surgeredMetric g₀ f α m x v v := by
  refine mul_pos (Real.exp_pos _) ?_
  change 0 < α x * m x v v + (1 - α x) * g₀ x v v
  obtain h | h := h₀.eq_or_lt
  · simpa [← h] using hg v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hm v hv))
      (mul_nonneg (sub_nonneg.2 h₁) (hg v hv).le)

/-- The usual bending function is `C e^{-q/s}` at the distance `s > 0` from the start of the
surgery. If the metrics are glued between the distances one and two, the neck is bent first, and the
standard initial metric follows. -/
theorem surgeredMetric_expNegInvGlue {a : ℝ → ℝ} {C q : ℝ} (hq : 0 < q) (ha : ∀ t ≤ 1, a t = 1)
    (ha' : ∀ t, 2 ≤ t → a t = 0) :
    let G := surgeredMetric g₀ (fun x => C * expNegInvGlue (s x / q)) (fun x => a (s x)) m
    (s x ≤ 0 → G x = m x) ∧
    (0 < s x → s x ≤ 1 → G x = Real.exp (-2 * (C * Real.exp (-q / s x))) • m x) ∧
    (2 ≤ s x → G x = Real.exp (-2 * (C * Real.exp (-q / s x))) • g₀ x) := by
  have h (hs : 0 < s x) : expNegInvGlue (s x / q) = Real.exp (-q / s x) := by
    rw [expNegInvGlue, if_neg (div_pos hs hq).not_ge, inv_div, neg_div]
  refine ⟨fun hs => ?_, fun hs hs' => ?_, fun hs => ?_⟩
  · refine surgeredMetric_eq_neck ?_ (ha _ (hs.trans one_pos.le))
    rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hq.le), mul_zero]
  · simp [surgeredMetric, h hs, ha _ hs']
  · rw [surgeredMetric_eq_cap (ha' _ hs), h (two_pos.trans_le hs)]

end Surgered

end Published3.RicciFlow.SurgeryCapSanity
