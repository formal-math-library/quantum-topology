import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Published5.SmoothFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous families of closed submanifolds

A family `M p` of closed subsets of a finite-dimensional real vector space `V`, with a parameter
in a topological space, is a continuous family of submanifolds when near each of its points it is
the graph of a family of smooth maps that depends continuously on the parameter. Such a family is
a continuous map into the space of closed submanifolds of `V`: near a compact set every nearby
member is the image of an embedding of the given member that is close to the inclusion.
-/

open Filter Set Metric
open scoped ContDiff Topology NNReal

namespace Published5

variable {P : Type*} [TopologicalSpace P] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Near the parameter `p₀` and the point `x₀` the sets `M p` are the graphs of maps `g p` over the
image of a projection `π`, into its kernel, and the family `g` is smooth at `p₀`. -/
def IsGraphFamilyAt (M : P → Set V) (p₀ : P) (x₀ : V) : Prop :=
  ∃ (π : V →L[ℝ] V) (g : P → V → V), (∀ x, π (π x) = π x) ∧ (∀ p x, π (g p x) = 0) ∧
    IsSmoothFamilyAt g p₀ ∧ ∀ᶠ q : P × V in 𝓝 (p₀, x₀), q.2 ∈ M q.1 ↔ π q.2 + g q.1 (π q.2) = q.2

variable {M : P → Set V} {p₀ : P} {x₀ : V}

/-- The images of projections with one kernel form a graph family when the projections depend
continuously on the parameter. -/
theorem isGraphFamilyAt_of_projection {Λ : P → V →L[ℝ] V} (hΛ : ContinuousAt Λ p₀)
    (h : ∀ᶠ p in 𝓝 p₀, ∀ x, Λ p (Λ p₀ x) = Λ p x ∧ Λ p₀ (Λ p x) = Λ p₀ x)
    (hM : ∀ᶠ p in 𝓝 p₀, ∀ x, x ∈ M p ↔ Λ p x = x) (x₀ : V) : IsGraphFamilyAt M p₀ x₀ := by
  have hπ : ∀ x, Λ p₀ (Λ p₀ x) = Λ p₀ x := fun x => (h.self_of_nhds x).1
  refine ⟨Λ p₀, fun p x => Λ p x - Λ p₀ (Λ p x), hπ, fun p x => by rw [map_sub, hπ, sub_self],
    ?_, ?_⟩
  · simpa using IsSmoothFamilyAt.clm (hΛ.sub (continuousAt_const.clm_comp hΛ))
  · filter_upwards [continuous_fst.continuousAt.eventually (h.and hM)] with q ⟨h1, h2⟩
    rw [h2, (h1 q.2).1, (h1 q.2).2, add_sub_cancel]

variable [FiniteDimensional ℝ V]

/-- The maps of a graph family may be chosen with compact support at the given parameter. -/
theorem IsGraphFamilyAt.exists_hasCompactSupport (h : IsGraphFamilyAt M p₀ x₀) :
    ∃ (π : V →L[ℝ] V) (g : P → V → V), (∀ x, π (π x) = π x) ∧ (∀ p x, π (g p x) = 0) ∧
      IsSmoothFamilyAt g p₀ ∧ HasCompactSupport (g p₀) ∧
      ∀ᶠ q : P × V in 𝓝 (p₀, x₀), q.2 ∈ M q.1 ↔ π q.2 + g q.1 (π q.2) = q.2 := by
  obtain ⟨π, g, hπ, hπg, hg, h⟩ := h
  let χ : ContDiffBump (π x₀) := default
  have hsmul : ContDiff ℝ ∞ fun y : V × V => χ y.1 • y.2 :=
    (χ.contDiff.comp contDiff_fst).smul contDiff_snd
  have hpair : IsSmoothFamilyAt (fun p x => (ContinuousLinearMap.inl ℝ V V x) +
      ContinuousLinearMap.inr ℝ V V (g p x)) p₀ :=
    (IsSmoothFamilyAt.const (ContinuousLinearMap.contDiff _) p₀).add
      ((IsSmoothFamilyAt.const (ContinuousLinearMap.contDiff _) p₀).comp hg)
  refine ⟨π, fun p x => χ x • g p x, hπ, fun p x => by rw [map_smul, hπg, smul_zero], ?_,
    χ.hasCompactSupport.smul_right, ?_⟩
  · simpa using (IsSmoothFamilyAt.const hsmul p₀).comp hpair
  · have hev : ∀ᶠ q : P × V in 𝓝 (p₀, x₀), π q.2 ∈ closedBall (π x₀) χ.rIn :=
      (π.continuous.comp continuous_snd).continuousAt.eventually
        (closedBall_mem_nhds _ χ.rIn_pos)
    filter_upwards [h, hev] with q hq hq'
    rw [hq, χ.one_of_mem_closedBall hq', one_smul]

/-- The maps `φ p` push the set `A` onto the sets `M p` for `p` near `p₀`: they form a smooth
family, are the identity on `M p` and far away, and carry `A` into `M p`. -/
structure IsPushAt (M : P → Set V) (p₀ : P) (A : Set V) (φ : P → V → V) : Prop where
  /-- The maps form a smooth family. -/
  isSmoothFamilyAt : IsSmoothFamilyAt φ p₀
  /-- The maps are the identity far away. -/
  exists_eq_self : ∃ R, ∀ p, ∀ y ∉ closedBall 0 R, φ p y = y
  /-- The maps fix the points of the members of the family. -/
  eventually_eq_self : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ M p, φ p y = y
  /-- The maps carry `A` into the members of the family. -/
  eventually_mem : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ A, φ p y ∈ M p

/-- **Pushing onto the members of a family, near one point.** A ball of some radius `2 * r` around
a point `x₀` of `M p₀` is pushed onto the members of the family. A small displacement `D p` that
carries the part of `M p₀` in the ball of radius `r` into `M p` reaches all points of `M p` in the
ball of radius `r / 2`. -/
theorem IsGraphFamilyAt.exists_push (h : IsGraphFamilyAt M p₀ x₀) (hx₀ : x₀ ∈ M p₀) :
    ∃ (r : ℝ) (φ : P → V → V), 0 < r ∧ IsPushAt M p₀ (closedBall x₀ (2 * r)) φ ∧
      ∀ D : P → V → V,
        (∀ η : ℝ≥0, 0 < η → ∀ᶠ p in 𝓝 p₀, (∀ x, ‖D p x‖ ≤ η) ∧ LipschitzWith η (D p)) →
        (∀ᶠ p in 𝓝 p₀, ∀ x ∈ M p₀, x ∈ closedBall x₀ r → x + D p x ∈ M p) →
        ∀ᶠ p in 𝓝 p₀, ∀ y ∈ M p, y ∈ closedBall x₀ (r / 2) → ∃ x ∈ M p₀, x + D p x = y := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨π, g, hπ, hπg, hg, hgc, h⟩ := h.exists_hasCompactSupport
  -- a ball on which the members are the graphs
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  obtain ⟨R, hR, hRB⟩ := nhds_basis_closedBall.mem_iff.1 hB
  have hgraph : ∀ p, A p → ∀ y ∈ closedBall x₀ R, (y ∈ M p ↔ π y + g p (π y) = y) :=
    fun p hp y hy => hAB hp (hRB hy)
  have hA₀ : A p₀ := hA.self_of_nhds
  -- the point of the graph over the same point of the image of `π`
  let ret : P → V → V := fun p y => π y + g p (π y)
  have hret : ∀ p y, π (ret p y) = π y := fun p y => by
    simp only [ret, map_add, hπ, hπg, add_zero]
  have hcpair : IsSmoothFamilyAt (fun p y => (ContinuousLinearMap.inl ℝ V V y) +
      ContinuousLinearMap.inr ℝ V V (g p (π y))) p₀ :=
    (IsSmoothFamilyAt.const (ContinuousLinearMap.contDiff _) p₀).add
      ((IsSmoothFamilyAt.const (ContinuousLinearMap.contDiff _) p₀).comp
        (hg.comp (IsSmoothFamilyAt.const π.contDiff p₀)))
  have hcret : IsSmoothFamilyAt ret p₀ :=
    (IsSmoothFamilyAt.const π.contDiff p₀).add (hg.comp (IsSmoothFamilyAt.const π.contDiff p₀))
  have hret₀ : ret p₀ x₀ = x₀ := (hgraph p₀ hA₀ x₀ (mem_closedBall_self hR.le)).1 hx₀
  have hev := hcret.tendsto_apply x₀ (by rw [hret₀]; exact closedBall_mem_nhds x₀ hR :
    closedBall x₀ R ∈ 𝓝 (ret p₀ x₀))
  rw [mem_map, nhds_prod_eq, mem_prod_iff] at hev
  obtain ⟨A', hA', B', hB', hAB'⟩ := hev
  obtain ⟨R', hR', hRB'⟩ := nhds_basis_closedBall.mem_iff.1 hB'
  -- the radius and the cut-off
  let r : ℝ := min (R' / 2) (R / 4)
  have hr : 0 < r := lt_min (half_pos hR') (by positivity)
  have hrR' : 2 * r ≤ R' := by linarith [min_le_left (R' / 2) (R / 4)]
  have hrR : 4 * r ≤ R := by linarith [min_le_right (R' / 2) (R / 4)]
  let χ : ContDiffBump x₀ := ⟨2 * r, 4 * r, by positivity, by linarith⟩
  have hχ : ∀ y ∉ closedBall x₀ (4 * r), χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (not_le.1 hy).le
  refine ⟨r, fun p y => y + χ y • (ret p y - y), hr,
    ⟨?_, ⟨4 * r + ‖x₀‖, fun p y hy => ?_⟩, ?_, ?_⟩, ?_⟩
  · have hh : ContDiff ℝ ∞ fun y : V × V => y.1 + χ y.1 • (π y.1 + y.2 - y.1) :=
      contDiff_fst.add ((χ.contDiff.comp contDiff_fst).smul
        (((π.contDiff.comp contDiff_fst).add contDiff_snd).sub contDiff_fst))
    simpa [ret] using (IsSmoothFamilyAt.const hh p₀).comp hcpair
  · rw [hχ y fun h => hy ?_, zero_smul, add_zero]
    exact closedBall_subset_closedBall' (by simp [dist_zero_right]) h
  · filter_upwards [hA] with p hp y hy
    by_cases hyR : y ∈ closedBall x₀ R
    · rw [show ret p y = y from (hgraph p hp y hyR).1 hy, sub_self, smul_zero, add_zero]
    · rw [hχ y fun h => hyR (closedBall_subset_closedBall hrR h), zero_smul, add_zero]
  · filter_upwards [hA, hA'] with p hp hp' y hy
    rw [χ.one_of_mem_closedBall hy, one_smul, add_sub_cancel]
    have hmem : ret p y ∈ closedBall x₀ R :=
      hAB' (mk_mem_prod hp' (hRB' (closedBall_subset_closedBall hrR' hy)))
    rw [hgraph p hp _ hmem, hret]
  · intro D hD hDM
    obtain ⟨C, hC⟩ := hg.contDiff.self_of_nhds.lipschitzWith_of_hasCompactSupport hgc (by simp)
    -- near `p₀` the graphs over a compact set are close to the one at `p₀`
    have hclose : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ closedBall x₀ (r / 2), ‖g p (π y) - g p₀ (π y)‖ < r / 8 :=
      (hg.comp (IsSmoothFamilyAt.const π.contDiff p₀)).eventually_norm_sub_lt
        (isCompact_closedBall _ _) (by positivity)
    -- the size of the displacement
    obtain ⟨η, hη, hη2, hηr, hηc⟩ : ∃ η : ℝ≥0, 0 < η ∧ ‖π‖₊ * (η * (1 + C)) ≤ 1 / 2 ∧
        (η : ℝ) ≤ r / 8 ∧ (1 + C) * (‖π‖ * η) ≤ r / 8 := by
      have h0 : Tendsto (fun η : ℝ≥0 => (η : ℝ)) (𝓝 0) (𝓝 0) := NNReal.continuous_coe.tendsto 0
      have h1 : Tendsto (fun η : ℝ≥0 => ‖π‖₊ * (η * (1 + C))) (𝓝 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ≥0))).mul_const (1 + C)).const_mul ‖π‖₊
      have h2 : Tendsto (fun η : ℝ≥0 => (1 + C) * (‖π‖ * η)) (𝓝 0) (𝓝 0) := by
        simpa using (h0.const_mul ‖π‖).const_mul (1 + C : ℝ)
      have hr8 : 0 < r / 8 := by positivity
      have h3 := (h1.eventually_le_const (by norm_num : (0 : ℝ≥0) < 1 / 2)).and
        ((h0.eventually_le_const hr8).and (h2.eventually_le_const hr8))
      exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))).and
        (h3.filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [hD η hη, hDM, hclose, hA] with p ⟨hDp, hDl⟩ hDMp hcl hp y hy hyr
    -- the point over which the moved manifold passes through `y`
    have hT : ContractingWith (1 / 2) fun u => π y - π (D p (u + g p₀ u)) :=
      ⟨by norm_num, ((LipschitzWith.const (π y)).sub
        (π.lipschitz.comp (hDl.comp (LipschitzWith.id.add hC)))).weaken (by rwa [zero_add])⟩
    let u := ContractingWith.fixedPoint _ hT
    have hu : π y - π (D p (u + g p₀ u)) = u := ContractingWith.fixedPoint_isFixedPt hT
    have hπu : π u = u := by rw [← hu, map_sub, hπ, hπ]
    have hyx : ‖y - (u + g p₀ u)‖ ≤ r / 4 := by
      have h1 : ‖π y - u‖ ≤ ‖π‖ * η := by
        rw [show π y - u = π (D p (u + g p₀ u)) by
          rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', hu]]
        exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDp _) (norm_nonneg _))
      have h2 : ‖g p₀ (π y) - g p₀ u‖ ≤ C * ‖π y - u‖ := hC.norm_sub_le _ _
      have h3 := hcl y hyr
      have h4 := (hgraph p hp y (closedBall_subset_closedBall (by linarith) hyr)).1 hy
      calc ‖y - (u + g p₀ u)‖
          = ‖π y - u + (g p₀ (π y) - g p₀ u) + (g p (π y) - g p₀ (π y))‖ := by
            conv_lhs => rw [← h4]
            congr 1; abel
        _ ≤ ‖π y - u‖ + ‖g p₀ (π y) - g p₀ u‖ + ‖g p (π y) - g p₀ (π y)‖ := norm_add₃_le
        _ ≤ r / 4 := by nlinarith [C.coe_nonneg]
    have hxr : u + g p₀ u ∈ closedBall x₀ r := by
      rw [mem_closedBall_iff_norm] at hyr ⊢
      calc ‖u + g p₀ u - x₀‖ = ‖(y - x₀) - (y - (u + g p₀ u))‖ := by congr 1; abel
        _ ≤ r / 2 + r / 4 := (norm_sub_le _ _).trans (add_le_add hyr hyx)
        _ ≤ r := by linarith
    have hx : u + g p₀ u ∈ M p₀ := by
      rw [hgraph p₀ hA₀ _ (closedBall_subset_closedBall (by linarith) hxr), map_add, hπu, hπg,
        add_zero]
    refine ⟨u + g p₀ u, hx, ?_⟩
    have hzR : u + g p₀ u + D p (u + g p₀ u) ∈ closedBall x₀ R := by
      have := hDp (u + g p₀ u)
      rw [mem_closedBall_iff_norm] at hxr ⊢
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    rw [← (hgraph p hp _ hzR).1 (hDMp _ hx hxr), map_add, map_add, hπu, hπg, add_zero,
      eq_sub_iff_add_eq.1 hu.symm]
    exact (hgraph p hp y (closedBall_subset_closedBall (by linarith) hyr)).1 hy

/-- **Pushing onto the members of a family, near finitely many points.** -/
theorem IsPushAt.exists_biUnion {r : V → ℝ} {φ : V → P → V → V} (s : Finset V)
    (hr : ∀ x ∈ s, 0 < r x) (hφ : ∀ x ∈ s, IsPushAt M p₀ (closedBall x (2 * r x)) (φ x)) :
    ∃ J : P → V → V, IsPushAt M p₀ (M p₀ ∩ ⋃ x ∈ s, closedBall x (r x)) J := by
  classical
  have : ProperSpace V := FiniteDimensional.proper_real V
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ y => y, .const contDiff_id p₀, ⟨0, fun _ _ _ => rfl⟩, by simp, by simp⟩
  | insert x s _ ih =>
    simp only [Finset.forall_mem_insert] at hr hφ
    obtain ⟨J, hJ⟩ := ih hr.2 hφ.2
    obtain ⟨R, hR⟩ := hJ.exists_eq_self
    obtain ⟨R', hR'⟩ := hφ.1.exists_eq_self
    refine ⟨fun p y => φ x p (J p y), hφ.1.isSmoothFamilyAt.comp hJ.isSmoothFamilyAt,
      ⟨max R R', fun p y hy => ?_⟩, ?_, ?_⟩
    · rw [hR p y fun h => hy (closedBall_subset_closedBall (le_max_left _ _) h),
        hR' p y fun h => hy (closedBall_subset_closedBall (le_max_right _ _) h)]
    · filter_upwards [hJ.eventually_eq_self, hφ.1.eventually_eq_self] with p h1 h2 y hy
      rw [h1 y hy, h2 y hy]
    · filter_upwards [hJ.eventually_mem, hφ.1.eventually_eq_self, hφ.1.eventually_mem,
        hJ.isSmoothFamilyAt.eventually_norm_sub_lt (isCompact_closedBall x (r x)) hr.1]
        with p h1 h2 h3 h4 y ⟨hy, hys⟩
      rw [Finset.set_biUnion_insert] at hys
      rcases hys with hyx | hys
      · refine h3 _ ?_
        have h5 := h4 y hyx
        rw [hJ.eventually_eq_self.self_of_nhds y hy] at h5
        rw [mem_closedBall_iff_norm] at hyx ⊢
        calc ‖J p y - x‖ = ‖J p y - y + (y - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ 2 * r x := (norm_add_le _ _).trans (by linarith)
      · rw [h2 _ (h1 y ⟨hy, hys⟩)]
        exact h1 y ⟨hy, hys⟩

omit [FiniteDimensional ℝ V] in
/-- Far away all derivatives of the displacements of a push vanish. -/
theorem IsPushAt.exists_iteratedFDeriv_eq_zero {A : Set V} {J : P → V → V}
    (hJ : IsPushAt M p₀ A J) : ∃ R, ∀ p (k : ℕ), ∀ x ∉ closedBall 0 R,
      iteratedFDeriv ℝ k (fun x => J p x - J p₀ x) x = 0 := by
  obtain ⟨R, hR⟩ := hJ.exists_eq_self
  refine ⟨R, fun p k x hx => Function.notMem_support.1 fun h => hx ?_⟩
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall (support_iteratedFDeriv_subset k h)
  exact by_contra fun h => hy (by simp [hR _ y h])

/-- The displacements of a push are small together with their derivatives. -/
theorem IsPushAt.eventually_norm_iteratedFDeriv_lt {A : Set V} {J : P → V → V}
    (hJ : IsPushAt M p₀ A J) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ x, ‖iteratedFDeriv ℝ k (fun x => J p x - J p₀ x) x‖ < ε := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨R, hR⟩ := hJ.exists_iteratedFDeriv_eq_zero
  filter_upwards [hJ.isSmoothFamilyAt.eventually_norm_iteratedFDeriv_sub_lt k
    (isCompact_closedBall 0 R) hε] with p hp x
  by_cases hx : x ∈ closedBall 0 R
  · exact hp x hx
  · rwa [hR p k x hx, norm_zero]

section Space

variable {d : ℕ} {f : P → HigherBord.SubmanifoldSpace (univ : Set V) d}

/-- A family of closed submanifolds that is continuous near one parameter is, at this parameter, a
continuous map into their space. -/
theorem continuousAt_of_isGraphFamilyAt
    (h : ∀ x₀ ∈ (f p₀).1, IsGraphFamilyAt (fun p => (f p).1) p₀ x₀)
    (h' : ∀ x₀ ∉ (f p₀).1, ∀ᶠ q : P × V in 𝓝 (p₀, x₀), q.2 ∉ (f q.1).1) : ContinuousAt f p₀ := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  let M : P → Set V := fun p => (f p).1
  have hM : IsClosed (M p₀) :=
    isClosed_of_closure_subset (by simpa using (f p₀).2.2.1)
  refine fun s hs => ?_
  obtain ⟨O, hOs, hO, hfO⟩ := mem_nhds_iff.1 hs
  obtain ⟨K, k, ε, hK, -, hε, hεpos, hsub⟩ := hO (f p₀) hfO
  suffices ∀ᶠ p in 𝓝 p₀, ∃ j : M p₀ → V, HigherBord.IsEmbeddingInto (M p₀) univ j ∧
      HigherBord.IsNearInclusion (M p₀) k ε j ∧ M p ∩ K = range j ∩ K from
    this.mono fun p hp => hOs (hsub hp)
  -- a push that covers a neighbourhood of the compact set
  choose! r φ hr hφ hD using fun x (hx : x ∈ M p₀) => (h x hx).exists_push hx
  have hK' : IsCompact (M p₀ ∩ cthickening 1 K) := hK.cthickening.inter_left hM
  obtain ⟨t, htM, htK⟩ := hK'.elim_nhds_subcover (fun x => ball x (r x / 2)) fun x hx =>
    ball_mem_nhds x (half_pos (hr x hx.1))
  obtain ⟨J, hJ⟩ := IsPushAt.exists_biUnion t (fun x hx => hr x (htM x hx).1)
    fun x hx => hφ x (htM x hx).1
  -- its displacements
  let D : P → V → V := fun p x => J p x - J p₀ x
  have hDJ : ∀ p, ∀ x ∈ M p₀, x + D p x = J p x := fun p x hx => by
    simp only [D, hJ.eventually_eq_self.self_of_nhds x hx, add_sub_cancel]
  have hDη : ∀ η : ℝ≥0, 0 < η → ∀ᶠ p in 𝓝 p₀, (∀ x, ‖D p x‖ ≤ η) ∧ LipschitzWith η (D p) := by
    intro η hη
    filter_upwards [hJ.eventually_norm_iteratedFDeriv_lt 0 hη,
      hJ.eventually_norm_iteratedFDeriv_lt 1 hη, hJ.isSmoothFamilyAt.contDiff] with p h0 h1 hp
    refine ⟨fun x => by simpa using (h0 x).le, lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      ((hp.sub hJ.isSmoothFamilyAt.contDiff.self_of_nhds).differentiable (by simp)) fun x => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_iteratedFDeriv_one]
    exact (h1 x).le
  -- the points of the nearby members in the compact set are reached
  have hreach : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ M p, y ∈ K → ∃ x ∈ M p₀, x + D p x = y := by
    have h1 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K \ ⋃ x ∈ t, ball x (r x / 2), y ∉ M p := by
      have hc := hK.diff (isOpen_biUnion fun (x) (_ : x ∈ t) => isOpen_ball (x := x) (ε := r x / 2))
      exact hc.eventually_forall_of_forall_eventually
        fun y hy => h' y fun hyM => hy.2 (htK ⟨hyM, self_subset_cthickening K hy.1⟩)
    have h2 : ∀ x ∈ t, ∀ᶠ p in 𝓝 p₀, ∀ y ∈ M p, y ∈ closedBall x (r x / 2) →
        ∃ x ∈ M p₀, x + D p x = y := fun x hx =>
      hD x (htM x hx).1 D hDη (hJ.eventually_mem.mono fun p hp z hz hzx => by
        rw [hDJ p z hz]
        exact hp _ ⟨hz, mem_biUnion hx hzx⟩)
    filter_upwards [h1, (Finset.eventually_all t).2 h2] with p h1 h2 y hy hyK
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (by_contra fun hyt => h1 y ⟨hyK, hyt⟩ hy)
    exact h2 x hx y hy (ball_subset_closedBall hyx)
  -- the displacements are small on the given member
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x : M p₀, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (D p) x‖ < ε x := by
    obtain ⟨R, hR⟩ := hJ.exists_iteratedFDeriv_eq_zero
    obtain ⟨δ, hδ, hεδ⟩ := (hM.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0 : V) R)).exists_forall_le' hε.continuousOn fun x _ => hεpos x
    filter_upwards [(finite_Iic k).eventually_all.2 fun i _ =>
      hJ.eventually_norm_iteratedFDeriv_lt i hδ] with p hp x i hi
    by_cases hx : (x : V) ∈ closedBall 0 R
    · exact (hp i hi x).trans_le (hεδ x hx)
    · rw [hR p i x hx, norm_zero]
      exact hεpos x
  filter_upwards [hreach, hnear, hDη (1 / 2) (by norm_num), hJ.eventually_mem,
    hJ.isSmoothFamilyAt.contDiff] with p h1 h2 ⟨h3, h3'⟩ h4 h5
  have hDp : ContDiff ℝ ∞ (D p) := h5.sub hJ.isSmoothFamilyAt.contDiff.self_of_nhds
  refine ⟨fun x => x + D p x, ⟨?_, subset_univ _, fun x => ⟨fun y => y + D p y,
    contDiff_id.add hDp, Eventually.of_forall fun _ => rfl, fun v _ hv => ?_⟩⟩,
    fun x => ⟨D p, hDp, Eventually.of_forall fun _ => (add_sub_cancel_left _ _).symm, h2 x⟩, ?_⟩
  · have hanti := AntilipschitzWith.id.add_lipschitzWith h3' (by norm_num)
    exact (hanti.isUniformEmbedding (LipschitzWith.id.add h3').uniformContinuous).isEmbedding.comp
      .subtypeVal
  · have hd : HasFDerivAt (fun y => y + D p y) (.id ℝ V + fderiv ℝ (D p) x) (x : V) :=
      (hasFDerivAt_id _).add (hDp.differentiable (by simp) _).hasFDerivAt
    have hv' : -v = fderiv ℝ (D p) x v := neg_eq_of_add_eq_zero_right (by rwa [hd.fderiv] at hv)
    have h6 := (fderiv ℝ (D p) x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ h3') v
    rw [← hv', norm_neg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h6
    exact norm_le_zero_iff.1 (by linarith)
  · ext y
    refine and_congr_left fun hyK => ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h1 y hy hyK
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (htK ⟨x.2, mem_cthickening_of_dist_le _ _ _ _ hyK <| by
        simpa using (h3 x).trans (by norm_num)⟩)
      change (x : V) + D p x ∈ M p
      rw [hDJ p x x.2]
      have hri := hr i (htM i hi).1
      exact h4 x ⟨x.2, mem_biUnion hi (closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall hxi))⟩

/-- Closed submanifolds that are the images of projections with one kernel depend continuously on
the projection. -/
theorem continuousAt_of_projection {Λ : P → V →L[ℝ] V} (hΛ : ContinuousAt Λ p₀)
    (h : ∀ᶠ p in 𝓝 p₀, ∀ x, Λ p (Λ p₀ x) = Λ p x ∧ Λ p₀ (Λ p x) = Λ p₀ x)
    (hf : ∀ᶠ p in 𝓝 p₀, ∀ x, x ∈ (f p).1 ↔ Λ p x = x) : ContinuousAt f p₀ := by
  refine continuousAt_of_isGraphFamilyAt (fun x _ => isGraphFamilyAt_of_projection hΛ h hf x)
    fun x hx => ?_
  have hc : ContinuousAt (fun q : P × V => Λ q.1 q.2 - q.2) (p₀, x) :=
    ((ContinuousAt.comp (f := Prod.fst) (x := (p₀, x)) hΛ continuousAt_fst).clm_apply
      continuousAt_snd).sub continuousAt_snd
  have hne := hc.eventually_ne (sub_ne_zero.2 fun h0 => hx ((hf.self_of_nhds x).2 h0))
  filter_upwards [hne, continuousAt_fst.eventually hf] with q h1 h2 hq
  exact h1 (sub_eq_zero.2 ((h2 q.2).1 hq))

/-- **Continuous families of closed submanifolds are continuous maps into their space.** -/
theorem continuous_of_isGraphFamilyAt
    (h : ∀ p₀, ∀ x₀ ∈ (f p₀).1, IsGraphFamilyAt (fun p => (f p).1) p₀ x₀)
    (h' : ∀ p₀, ∀ x₀ ∉ (f p₀).1, ∀ᶠ q : P × V in 𝓝 (p₀, x₀), q.2 ∉ (f q.1).1) : Continuous f :=
  continuous_iff_continuousAt.2 fun p₀ => continuousAt_of_isGraphFamilyAt (h p₀) (h' p₀)

end Space

end Published5
