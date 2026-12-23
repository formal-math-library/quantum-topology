/-
Tests of surgery on Riemannian three-manifolds.
-/
import Canon.Lemmas.Published5.ScalarCurvatureMap
import Canon.Lemmas.Published5.SurgeryExists
import Canon.Published5.RicciSurgery.Neck.Sanity
import Canon.Published5.RicciSurgery.Removable.Sanity
import Canon.Published5.RicciSurgery.ScalarCurvature.Sanity
import Canon.Published5.RicciSurgery.Surgery

/-!
# Tests for `Published5.RicciSurgery.IsSurgery`
-/

namespace Published5.RicciSurgery.IsSurgery

open scoped Topology ContDiff Manifold
open Filter Set Metric Riemannian TopologicalSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- An example on every closed connected three-manifold with some metric `g₀`: the metric can be
changed in a ball such that surgery in one neck is possible, with a neck and a cap of any precision
and with numbers `r` and `Θ` as large as one likes. Something of low curvature is left. -/
theorem exists_isSurgery {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g₀ : RiemannianMetric 3 M) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (C : ℝ) :
    ∃ (r Θ : ℝ) (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (g g' : RiemannianMetric 3 M)
      (K : Opens M) (e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))), C < r ∧ C < Θ ∧
      IsSurgery r δ δ' 1 Θ k g g' (fun _ : Unit => e) (Subtype.val : K → M) (fun _ => c) ∧
        ∃ p, scalarCurvature g' p ≤ (r ^ 2)⁻¹ := by
  obtain ⟨r, Θ, k, g, g', K, e, c, ⟨hr, hΘ, hr', hΘ', hk⟩, ⟨h1, h2⟩, hn, hc, hK, hp, hg, hgk⟩ :=
    exists_surgery g₀ hδ (max C (max δ⁻¹ 20))
  simp only [max_lt_iff] at hr' hΘ'
  refine ⟨r, Θ, k, g, g', K, e, c, hr'.1, hΘ'.1, ⟨⟨hr, hδ', one_pos, hΘ⟩,
    ⟨(inv_lt_iff_one_lt_mul₀' hδ).1 hr'.2.1, ?_⟩, h1, inferInstance, fun _ => ?_, hc, hK,
    isRemovable_of_isCapped hc, fun p v w => ?_, hk,
    fun _ => isCloseOn_of_eqOn hδ' c.open_target fun y hy => ?_, h2⟩, hp⟩
  · rw [one_pow, inv_one, mul_one]
    exact hΘ'.2.2
  · rwa [one_pow, inv_one]
  · exact DFunLike.congr_fun (DFunLike.congr_fun (hg p p.2) _) _
  · rw [one_pow, inv_one, one_smul, hgk y hy]

variable {M N ι : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {r δ δ' h Θ : ℝ} {k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
  {g : RiemannianMetric 3 M} {g' : RiemannianMetric 3 N}
  {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {K : Opens M} {φ : K → N}
  {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

/-- The scalar curvature does not change on the part that is kept. -/
theorem scalarCurvature_apply (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (p : K) :
    scalarCurvature g' (φ p) = scalarCurvature g p :=
  (sum_inv_gram_mul_ricciTensor g' _).trans ((scal_eq_of_isLocalDiffeomorph
    (Manifold.isLocalDiffeomorph_subtype_val K) hs.isCapped.isLocalDiffeomorph hs.inner_eq p).trans
      (sum_inv_gram_mul_ricciTensor g _).symm)

/-- The points at which the scalar curvature is more than half the threshold are thrown away. -/
theorem notMem_of_lt_scalarCurvature (hs : IsSurgery r δ δ' h Θ k g g' e φ c) {p : M}
    (hp : Θ / 2 < scalarCurvature g p) : p ∉ K := fun hpK =>
  ((hs.scalarCurvature_le (φ ⟨p, hpK⟩)).trans_lt hp).ne (hs.scalarCurvature_apply ⟨p, hpK⟩)

/-- Something is thrown away: the points at which the scalar curvature is greatest. -/
theorem ne_top (hs : IsSurgery r δ δ' h Θ k g g' e φ c) : K ≠ ⊤ := by
  rintro rfl
  obtain ⟨p, hp⟩ := hs.isGreatest.1
  exact hs.notMem_of_lt_scalarCurvature ((half_lt_self hs.pos.2.2.2).trans_eq hp.symm) trivial

/-- If `M` is connected and not everything is thrown away, then `M` is cut in at least one neck. -/
theorem nonempty_index [ConnectedSpace M] [Nonempty N] (hs : IsSurgery r δ δ' h Θ k g g' e φ c) :
    Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  have hf := hs.isCapped.frontier_eq
  rw [iUnion_of_empty, ← isClopen_iff_frontier_eq_empty] at hf
  rcases isClopen_iff.1 hf with hK | hK
  · have hN := hs.isCapped.compl_range
    have : IsEmpty K := isEmpty_coe_sort.2 hK
    rw [iUnion_of_empty, range_eq_empty, compl_empty] at hN
    exact univ_nonempty.ne_empty hN
  · exact hs.ne_top (Opens.ext hK)

/-- If no neck is cut, then the components with a point of low curvature are kept. -/
theorem mem_of_isEmpty [IsEmpty ι] (hs : IsSurgery r δ δ' h Θ k g g' e φ c) {x p : M}
    (hp : p ∈ connectedComponent x) (hpr : scalarCurvature g p ≤ (r ^ 2)⁻¹) : x ∈ K := by
  have hK := hs.isCapped.frontier_eq
  rw [iUnion_of_empty, ← isClopen_iff_frontier_eq_empty] at hK
  by_contra hx
  refine (hs.lt_scalarCurvature p fun hp' => ?_).not_ge hpr
  exact hK.compl.connectedComponent_subset hx hp (hK.1.closure_eq.subset hp')

/-- If everything is thrown away, then the components of `M` are standard pieces. -/
theorem isRemovable_top (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (hK : K = ⊥) :
    IsRemovable (⊤ : Opens M) := by
  have h1 : Opens.interior (K : Set M)ᶜ = ⊤ := Opens.ext (by simp [hK])
  exact h1 ▸ hs.isRemovable

/-- A three-torus is not thrown away as a whole, whatever its metric is, … -/
theorem ne_bot (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (f : Manifold.FlatTorus 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    K ≠ ⊥ := fun hK =>
  IsRemovable.not_top f (hs.isRemovable_top hK)

/-- … and neither is a connected three-manifold that is not compact. -/
theorem compactSpace [ConnectedSpace M] (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (hK : K = ⊥) :
    CompactSpace M :=
  (hs.isRemovable_top hK).compactSpace

/-- The threshold is much more than `r⁻²`. -/
theorem lt_threshold (hs : IsSurgery r δ δ' h Θ k g g' e φ c) : 20 * ((δ * r) ^ 2)⁻¹ < Θ := by
  refine lt_of_le_of_lt ?_ hs.cutoff.2
  have := hs.pos.2.2.1
  gcongr
  exact hs.cutoff.1.le

/-- The scale of the surgery is the scale of the necks. -/
theorem exists_isNeck_scale_eq (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (i : ι) :
    ∃ x, IsNeck δ g x (e i) ∧ h = (√(scalarCurvature g x))⁻¹ := by
  obtain ⟨x, hx, hR⟩ := hs.isNeck i
  exact ⟨x, hx, by rw [hR, Real.sqrt_inv, Real.sqrt_sq hs.pos.2.2.1.le, inv_inv]⟩

/-- The scale of the necks is at most `r`. -/
theorem scale_le [Nonempty ι] (hs : IsSurgery r δ δ' h Θ k g g' e φ c) : h ≤ r := by
  refine le_of_sq_le_sq ?_ hs.pos.1.le
  rw [← inv_le_inv₀ (pow_pos hs.pos.1 2) (pow_pos hs.pos.2.2.1 2)]
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, hx, hR⟩ := hs.isNeck i
  have hxs := hx.mem_source
  have h1 : Tendsto (fun t : ℝ => t • e i x) (𝓝[<] 1) (𝓝 (e i x)) :=
    ((continuous_id.smul continuous_const).tendsto' _ _ (one_smul _ _)).mono_left nhdsWithin_le_nhds
  have hc := (e i).tendsto_symm hxs
  rw [← hR]
  refine ge_of_tendsto (((scalarCurvature.smooth g).continuous.tendsto x).comp (hc.comp h1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ),
    h1.eventually ((e i).open_target.mem_nhds ((e i).map_source hxs))] with t ht htt
  have hp := (e i).map_target htt
  have hp1 : ‖e i ((e i).symm (t • e i x))‖ < 1 := by
    rw [(e i).right_inv htt, norm_smul, hx.norm_eq_one, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  refine (hs.lt_scalarCurvature _ fun hpK => ?_).le
  have hpf : (e i).symm (t • e i x) ∈ frontier (K : Set M) :=
    ⟨hpK, fun h => hp1.not_gt ((hs.isCapped.neck_inter i _ hp).1 (interior_subset h))⟩
  rw [hs.isCapped.frontier_eq, mem_iUnion] at hpf
  obtain ⟨j, hj, hj1⟩ := hpf
  obtain rfl : j = i := by
    by_contra hji
    exact (hs.isCapped.neck_disjoint hji).le_bot ⟨hj, hp⟩
  exact hp1.ne (mem_sphere_zero_iff_norm.1 hj1)

/-- The metric of the new balls is `h²` times that of the standard cap, up to the factors `1 - δ'`
and `1 + δ'`. -/
theorem abs_sub_le (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (i : ι) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (c i).target) (v : EuclideanSpace ℝ (Fin 3)) :
    |(h ^ 2)⁻¹ * chartMetric g'.inner (c i) y v v - k.inner y v v| ≤ δ' * k.inner y v v := by
  have hm : IsMetricOn k.inner (c i).target := by
    have := isMetricOn_chartMetric k (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y)
    rw [show chartMetric k.inner _ = k.inner from funext (chartMetric_of_symm_eq_id k.inner rfl)]
      at this
    exact ⟨(c i).open_target, this.contDiffOn.mono (subset_univ _), this.symm,
      fun z _ => this.pos z trivial⟩
  have h0 : 0 ≤ k.inner y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (map_zero (k.inner y 0)).ge
    · exact (hm.pos y hy v hv).le
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hs.pos.2.1.le h0)
  rw [mul_pow, pow_two (k.inner y v v)]
  exact sq_sub_le_of_isCloseOn hm (hs.isCloseOn i) hy v v

/-- The new balls are round: turning one about its centre changes its metric by at most `2 δ'` times
that of the standard cap. -/
theorem abs_sub_map_le (hs : IsSurgery r δ δ' h Θ k g g' e φ c) (i : ι)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (c i).target) (v : EuclideanSpace ℝ (Fin 3)) :
    |(h ^ 2)⁻¹ * chartMetric g'.inner (c i) (A y) (A v) (A v) -
      (h ^ 2)⁻¹ * chartMetric g'.inner (c i) y v v| ≤ 2 * δ' * k.inner y v v := by
  have hA : A y ∈ (c i).target := by
    rw [hs.isCapped.cap_target, mem_ball_zero_iff] at hy ⊢
    rwa [A.norm_map]
  have h1 := hs.abs_sub_le i hA (A v)
  have h2 := hs.abs_sub_le i hy v
  rw [hs.isStandardCap.inner_map] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Non-example: flat balls may not be glued in. -/
theorem not_isSurgery_of_flat
    (hk : ∀ y u v : EuclideanSpace ℝ (Fin 3), k.inner y u v = inner ℝ u v) :
    ¬ IsSurgery r δ δ' h Θ k g g' e φ c := fun hs => by
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
  have h1 : cylinder y y y = 2 := by
    change 2 / ‖y‖ ^ 2 * inner ℝ y y = 2
    rw [real_inner_self_eq_norm_sq, hy]
    norm_num
  have h2 := hk y y y
  rw [hs.isStandardCap.eq_cylinder y hy.ge, real_inner_self_eq_norm_sq, hy] at h2
  exact absurd (h1.symm.trans h2) (by norm_num)

/-- If all lengths are multiplied by `a`, then the same surgery is a surgery for the multiples of
the radii `r` and `h` and the threshold `Θ / a²`. -/
theorem scaled (hs : IsSurgery r δ δ' h Θ k g g' e φ c) {a : ℝ} (ha : 0 < a) :
    IsSurgery (a * r) δ δ' (a * h) (Θ / a ^ 2) k (scaleMetric g (a ^ 2))
      (scaleMetric g' (a ^ 2)) e φ
      c := by
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hR (x : M) := scalarCurvature.scaled g ha2 x
  have hR' (x : N) := scalarCurvature.scaled g' ha2 x
  have hinv (b : ℝ) : ((a * b) ^ 2)⁻¹ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by rw [mul_pow, mul_inv]
  obtain ⟨hr, hδ', hh, hΘ⟩ := hs.pos
  refine ⟨⟨mul_pos ha hr, hδ', mul_pos ha hh, div_pos hΘ ha2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hs.finite,
    fun i => ?_, hs.isCapped, fun x hx => ?_, hs.isRemovable, fun p v w => ?_, hs.isStandardCap,
    fun i => ?_, fun q => ?_⟩
  · rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hs.cutoff.1 ha
  · rw [hinv, mul_left_comm, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hs.cutoff.2 ha2
  · obtain ⟨p, hp⟩ := hs.isGreatest.1
    exact ⟨p, by rw [hR, hp, inv_mul_eq_div]⟩
  · rintro _ ⟨x, rfl⟩
    rw [hR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hs.isGreatest.2 ⟨x, rfl⟩) ha2.le
  · obtain ⟨x, hx, hx'⟩ := hs.isNeck i
    exact ⟨x, (IsNeck.scaleMetric_iff ha2).2 hx, by rw [hR, hx', hinv]⟩
  · rw [hR, hinv]
    exact mul_lt_mul_of_pos_left (hs.lt_scalarCurvature x hx) (inv_pos.2 ha2)
  · rw [scaleMetric_inner ha2, scaleMetric_inner ha2, hs.inner_eq]
  · have : (fun y => ((a * h) ^ 2)⁻¹ • chartMetric (scaleMetric g' (a ^ 2)).inner (c i) y) =
        fun y => (h ^ 2)⁻¹ • chartMetric g'.inner (c i) y := funext fun y => by
      rw [chartMetric_scaleMetric ha2, smul_smul, hinv, mul_right_comm, inv_mul_cancel₀ ha2.ne',
        one_mul]
    exact this ▸ hs.isCloseOn i
  · rw [hR', inv_mul_eq_div, div_right_comm]
    exact div_le_div_of_nonneg_right (hs.scalarCurvature_le q) ha2.le

end Published5.RicciSurgery.IsSurgery
