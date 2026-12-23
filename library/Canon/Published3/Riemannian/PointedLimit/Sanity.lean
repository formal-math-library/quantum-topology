/-
Tests for smooth limits of pointed Riemannian manifolds.
-/
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Links3.Riemannian.PointedLimit
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Models.SmoothConvergenceModel
import Canon.Published3.Riemannian.PointedLimit

/-!
# Tests for limits of pointed Riemannian manifolds

* A complete connected manifold is the limit of the constant sequence, and limits pass to
  subsequences.
* Near a compact set the maps are eventually open embeddings.  Images of compact sets cover the
  balls about the base points.  So a compact limit is eventually homeomorphic to the members of the
  sequence, and metrics on `ℝⁿ` have no compact limit for `n > 0`.
* Enlarged more and more, a metric on Euclidean space converges to the flat metric.
* Base points that leave every compact set do not converge.
-/

namespace Published3.Riemannian.PointedLimitSanity

open scoped Manifold ContDiff Topology
open Bundle Set Filter

section General

variable {ι : Type*} {l : Filter ι} {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M i => TangentSpace (𝓡 n) y)} {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : N => TangentSpace (𝓡 n) y)} {p : N} {φ : ∀ i, N → M i}

/-- Example. A complete connected manifold is the limit of the constant sequence. -/
theorem isPointedLimit_const [ConnectedSpace N] (hc : _root_.Riemannian.IsComplete h) :
    IsPointedLimit l (fun _ => h) (fun _ => p) h p := by
  refine ⟨inferInstance, hc, fun _ => id, .of_forall fun _ => rfl, fun K _ => .of_forall fun _ =>
    ⟨univ, isOpen_univ, subset_univ K, injOn_id _,
      (Diffeomorph.refl (𝓡 n) N ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _⟩, fun y => ?_⟩
  have hs := _root_.Riemannian.contDiffOn_chartMetric h
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) y)
  exact (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).2 ⟨hs, fun z hz =>
    SmoothConvergence.tendstoNear_const (chartAt _ y).open_target hz hs⟩

/-- Limits pass to subsequences. -/
theorem isPointedLimit_comp {κ : Type*} {l' : Filter κ} {σ : κ → ι} (hσ : Tendsto σ l' l)
    (hl : IsPointedLimit l g x h p) :
    IsPointedLimit l' (fun k => g (σ k)) (fun k => x (σ k)) h p := by
  obtain ⟨hN, hc, φ, hφ⟩ := hl
  refine ⟨hN, hc, fun k => φ (σ k), hσ.eventually hφ.apply_base,
    fun K hK => hσ.eventually (hφ.exists_isOpen K hK), fun y => ?_⟩
  obtain ⟨hs, hd⟩ := (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).1 (hφ.tendsto y)
  exact (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).2 ⟨hs, fun z hz =>
    (hd z hz).comp_tendsto hσ (.of_forall fun _ => rfl)⟩

/-- Near a compact set the maps are eventually open embeddings with bijective differentials, so
diffeomorphisms of an open neighbourhood onto an open set. -/
theorem exists_openPartialHomeomorph (hφ : IsPointedConvergence l g x h p φ) {K : Set N}
    (hK : IsCompact K) : ∀ᶠ i in l, ∃ Φ : OpenPartialHomeomorph N (M i), K ⊆ Φ.source ∧ ⇑Φ = φ i ∧
      ∀ y ∈ Φ.source, ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ y ∧
        Function.Bijective (mfderiv (𝓡 n) (𝓡 n) Φ y) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  filter_upwards [hφ.eventually_exists_openPartialHomeomorph hL,
    hφ.eventually_bijective_mfderiv hL] with i ⟨Φ, hΦ, he, hs⟩ hb
  exact ⟨Φ, hΦ ▸ hKL, he, fun y hy => ⟨hs.contMDiffAt (Φ.open_source.mem_nhds hy),
    he ▸ hb y (interior_subset (hΦ ▸ hy))⟩⟩

/-- Images of compact sets cover the balls about the base points. -/
theorem exists_ball_subset [T2Space N] [∀ i, T2Space (M i)] (hl : IsPointedLimit l g x h p)
    (R : ℝ) : ∃ (φ : ∀ i, N → M i) (K : Set N), IsPointedConvergence l g x h p φ ∧ IsCompact K ∧
      ∀ᶠ i in l, _root_.Riemannian.ball (g i) (x i) R ⊆ φ i '' K := by
  obtain ⟨-, hc, φ, hφ⟩ := hl
  obtain ⟨K, hK, hR⟩ := hφ.exists_ball_subset hc R
  exact ⟨φ, K, hφ, hK, hR⟩

/-- A compact limit of connected manifolds is eventually homeomorphic to them. -/
theorem nonempty_homeomorph [CompactSpace N] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    (hl : IsPointedLimit l g x h p) : ∀ᶠ i in l, Nonempty (N ≃ₜ M i) := by
  obtain ⟨-, -, φ, hφ⟩ := hl
  filter_upwards [exists_openPartialHomeomorph hφ isCompact_univ] with i ⟨Φ, hΦ, _, _⟩
  have hs : Φ.source = univ := univ_subset_iff.1 hΦ
  have ht : Φ.target = univ := by
    refine IsClopen.eq_univ ⟨?_, Φ.open_target⟩ ⟨Φ p, Φ.map_source (hs ▸ mem_univ p)⟩
    rw [← Φ.image_source_eq_target]
    exact ((hs ▸ isCompact_univ).image_of_continuousOn Φ.continuousOn).isClosed
  exact ⟨Φ.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht⟩

end General

/-- Metrics on `ℝⁿ` have no compact limit, for `n > 0`. -/
theorem not_isPointedLimit_of_compactSpace {n : ℕ} (hn : 0 < n) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [CompactSpace N]
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) y)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N => TangentSpace (𝓡 n) y)) (p : N) : ¬ IsPointedLimit atTop g x h p := fun hl => by
  obtain ⟨k, ⟨e⟩⟩ := (nonempty_homeomorph hl).exists
  have hc := e.compactSpace
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact not_compactSpace_iff.2 (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))) hc

/-- The flat metric of Euclidean space is complete. -/
theorem isComplete_flatMetric (n : ℕ) :
    _root_.Riemannian.IsComplete (_root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin n))) := by
  have h : IsRiemannianManifold (𝓡 n) (EuclideanSpace ℝ (Fin n)) := inferInstance
  intro u hu
  let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
    ⟨(_root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin n))).toRiemannianMetric⟩
  have hd (a b : EuclideanSpace ℝ (Fin n)) : Manifold.riemannianEDist (𝓡 n) a b = edist a b :=
    (h.out a b).symm
  have hlt {a b : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) :
      Manifold.riemannianEDist (𝓡 n) a b < ENNReal.ofReal ε ↔ dist a b < ε := by
    rw [hd, edist_dist, ENNReal.ofReal_lt_ofReal_iff hε]
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (hu ε hε).imp fun _ hN m hm k hk => (hlt hε).1 (hN m hm k hk))
  exact ⟨q, fun ε hε => (Metric.tendsto_atTop.1 hq ε hε).imp fun _ hN m hm => (hlt hε).2 (hN m hm)⟩

/-- Example. Enlarged more and more about a point, a metric on Euclidean space converges to the flat
metric, if it is the inner product at this point. -/
theorem isPointedLimit_scaleMetric {n : ℕ} (g : ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun y : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) y))
    (q : EuclideanSpace ℝ (Fin n)) (hq : ∀ u v : EuclideanSpace ℝ (Fin n),
      g.inner q u v = inner ℝ u v) :
    IsPointedLimit atTop (fun k : ℕ => _root_.Riemannian.scaleMetric g ((k + 1) ^ 2)) (fun _ => q)
      (_root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin n))) 0 := by
  let φ (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := q + s • y
  have hφ (s : ℝ) : ContDiff ℝ ∞ (φ s) := by unfold φ; fun_prop
  have hd (s : ℝ) (z v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (φ s) z v = s • v := by
    have h : HasFDerivAt (φ s) (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      ((hasFDerivAt_id z).const_smul s).const_add q
    rw [h.fderiv]
    rfl
  refine ⟨inferInstance, isComplete_flatMetric n, fun k => φ (k + 1 : ℝ)⁻¹,
    .of_forall fun k => by simp [φ], fun K _ => .of_forall fun k =>
      ⟨univ, isOpen_univ, subset_univ K, fun a _ b _ h => ?_, fun z => ?_⟩, fun y => ?_⟩
  · exact smul_right_injective _ (inv_ne_zero (by positivity : (k + 1 : ℝ) ≠ 0)) (add_left_cancel h)
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun w => (hφ _).contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact (funext (hd _ z) : ⇑(fderiv ℝ (φ _) z) = _) ▸ MulAction.bijective₀
      (inv_ne_zero (by positivity : (k + 1 : ℝ) ≠ 0))
  · let G : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner
    have hG : ContDiff ℝ ∞ G := by
      have hs := _root_.Riemannian.contDiffOn_chartMetric g
        (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) y)
      refine contDiffOn_univ.1 (hs.congr fun z _ => ?_)
      exact (congrFun (IdentityChart.chartMetric_chartAt G y) z).symm
    have key := Manifold.tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × _ => G (φ x.1 x.2))
      isOpen_univ (hG.comp (by unfold φ; fun_prop)).contDiffOn
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)) uniqueDiffOn_univ fun z _ => mem_univ _
    rw [chartAt_self_eq]
    refine Manifold.tendstoSmoothlyOn_congr_eventually key (.of_forall fun k z _ => ?_)
      fun z _ => ?_
    · ext u v
      change (_root_.Riemannian.scaleMetric g ((k + 1) ^ 2)).inner (φ (k + 1 : ℝ)⁻¹ z)
        (mfderiv (𝓡 n) (𝓡 n) (φ (k + 1 : ℝ)⁻¹) z u)
        (mfderiv (𝓡 n) (𝓡 n) (φ (k + 1 : ℝ)⁻¹) z v) = _
      rw [_root_.Riemannian.scaleMetric_inner (by positivity), mfderiv_eq_fderiv]
      change (k + 1 : ℝ) ^ 2 * G (φ (k + 1 : ℝ)⁻¹ z) (fderiv ℝ (φ (k + 1 : ℝ)⁻¹) z u)
        (fderiv ℝ (φ (k + 1 : ℝ)⁻¹) z v) = G (φ (k + 1 : ℝ)⁻¹ z) u v
      rw [hd, hd, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
      field_simp
    · ext u v
      change inner ℝ (mfderiv (𝓡 n) (𝓡 n) id z u : EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) id z v : EuclideanSpace ℝ (Fin n)) = G (q + (0 : ℝ) • z) u v
      rw [mfderiv_id, zero_smul, add_zero]
      exact (hq u v).symm

/-- Base points that leave every compact set do not converge, by the identity maps. -/
theorem not_isPointedConvergence_single : ¬ IsPointedConvergence atTop
    (fun _ : ℕ => _root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin 1)))
    (fun k => EuclideanSpace.single 0 (k : ℝ))
    (_root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin 1))) 0 fun _ => id := fun h => by
  obtain ⟨k, hk, hk'⟩ := (h.apply_base.and (eventually_gt_atTop 0)).exists
  have h0 : (0 : ℝ) = k := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hk
  exact hk'.ne (by exact_mod_cast h0)

end Published3.Riemannian.PointedLimitSanity
