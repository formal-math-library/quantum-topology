import Canon.Lemmas.Links2.ManifoldSpace.Proper
import Canon.Published2.ManifoldSpace.Proper
import Canon.Published2.ManifoldSpace.Space

/-!
# Tests for the continuous families of submanifolds that are proper over a vector space

* Over a point of parameters they are the closed submanifolds with a proper projection.
* The manifolds in `ℝ^k × (-1, 1)^(N - k)` are proper over `ℝ^k`, and so are their families.
* Every continuous family is proper over the whole space; one that is proper over a point has
  compact members.
* In the plane with the projection to the first coordinate, the horizontal lines are a proper family
  and the vertical lines are none.  A horizontal line may not run off to infinity, although all the
  members of the family are then proper.
-/

namespace Published2.ManifoldSpace.ProperSanity

open Set Filter HigherBord
open scoped ContDiff Topology

section General

variable {P V B Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace Y] {n : ℕ∞} {d : ℕ}

/-- One manifold, as a family over a point: the condition is that its projection is proper. -/
theorem isProperFamily_unit_iff {q : V →L[ℝ] B} {M : Set V} :
    IsProperFamily n d q (fun _ : Unit => M) ↔
      IsContinuousFamily n d univ (fun _ : Unit => M) ∧ IsProperMap fun x : M => q x := by
  let e : M ≃ₜ {z : Unit × V // z.2 ∈ M} :=
    { toFun := fun x => ⟨((), x), x.2⟩
      invFun := fun z => ⟨z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun h => ⟨h.toIsContinuousFamily, ?_⟩, fun ⟨h, hq⟩ => ⟨h, ?_⟩⟩
  · exact ((Homeomorph.punitProd B).isProperMap.comp h.isProperMap).comp e.isProperMap
  · exact ((Homeomorph.punitProd B).symm.isProperMap.comp hq).comp e.symm.isProperMap

/-- The parts of the members over a bounded set are bounded, locally uniformly in the parameter. -/
theorem isProperFamily_iff_bounded [FiniteDimensional ℝ V] [FiniteDimensional ℝ B]
    {q : V →L[ℝ] B} {M : P → Set V} : IsProperFamily n d q M ↔ IsContinuousFamily n d univ M ∧
      ∀ p₀ R, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ M p, ‖q x‖ ≤ R → ‖x‖ ≤ C :=
  isProperFamily_iff

/-- Every continuous family of closed submanifolds is proper over the whole space. -/
theorem isProperFamily_id_iff [FiniteDimensional ℝ V] {M : P → Set V} :
    IsProperFamily n d (ContinuousLinearMap.id ℝ V) M ↔ IsContinuousFamily n d univ M :=
  ⟨fun h => h.toIsContinuousFamily, fun h => isProperFamily_iff.2
    ⟨h, fun _ R => ⟨R, Eventually.of_forall fun _ _ _ hx => hx⟩⟩⟩

/-- The members of a family that is proper over a point are compact. -/
theorem isCompact_of_isProperFamily_zero {M : P → Set V}
    (h : IsProperFamily n d (0 : V →L[ℝ] B) M) (p : P) : IsCompact (M p) := by
  have hc := h.isProperMap.isCompact_preimage (isCompact_singleton (x := (p, (0 : B))))
  refine (hc.image (continuous_snd.comp continuous_subtype_val)).of_isClosed_subset ?_ ?_
  · refine isClosed_of_closure_subset fun x hx => h.mem_of_mem_closure (p, x) ?_ trivial
    exact map_mem_closure (f := fun y : V => (p, y)) (by fun_prop) hx fun _ hy => hy
  · exact fun x hx => ⟨⟨(p, x), hx⟩, rfl, rfl⟩

/-- The projection of `ℝ^N` to the first `k` coordinates. -/
noncomputable def firstCoordinates {N k : ℕ} (hk : k ≤ N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] Fin k → ℝ :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castLE hk i)

/-- A family of manifolds with structure in `ℝ^k × (-1, 1)^(N - k)` is proper over `ℝ^k`. -/
theorem isProperFamily_of_confined {N k : ℕ} (hk : k ≤ N)
    {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))} {P : TopCat.{0}ᵒᵖ}
    (W : (confined n d k ξ).toFunctor.obj P) :
    IsProperFamily n d (firstCoordinates hk) fun p => Prod.fst '' W.1.member p := by
  refine isProperFamily_iff.2 ⟨W.1.isStructuredFamily.isContinuousFamily, fun _ R =>
    ⟨√(∑ _i : Fin N, (max R 1) ^ 2), Eventually.of_forall ?_⟩⟩
  rintro p _ ⟨z, hz, rfl⟩ hR
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_cases hi : k ≤ i
  · exact ((W.2 p z hz i hi).le).trans (le_max_right R 1)
  · have := (norm_le_pi_norm (firstCoordinates hk z.1) ⟨i, not_le.1 hi⟩).trans hR
    exact this.trans (le_max_left R 1)

end General

variable {n : ℕ∞}

/-- The zeros of a smooth function of a parameter and a point of the plane, without critical zeros
for any value of the parameter, are a continuous family of curves. -/
theorem isContinuousFamily_zeros {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ t x, g (t, x) = 0 → fderiv ℝ (fun y => g (t, y)) x ≠ 0) :
    IsContinuousFamily n 1 univ fun t => {x : ℝ × ℝ | g (t, x) = 0} := by
  have hc : IsClosed {z : ℝ × ℝ × ℝ | g z = 0} := isClosed_eq hg.continuous continuous_const
  refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _)
    (fun z hz _ => hc.closure_subset hz) fun t x hx => ?_
  refine ⟨1, fun q y _ => g (q, y), by simp, isFamilyEquation_of_contDiff
    (F := fun z _ => g z) (contDiff_pi.2 fun _ => hg) ?_ (Eventually.of_forall fun z => ?_)⟩
  · have hd : DifferentiableAt ℝ (fun y => g (t, y)) x :=
      ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun y => g (t, y)) x v ≠ 0 := by
      by_contra h
      exact hs t x hx (ContinuousLinearMap.ext fun v => not_not.1 fun hv => h ⟨v, hv⟩)
    intro r
    refine ⟨(r 0 / fderiv ℝ (fun y => g (t, y)) x v) • v, funext fun i => ?_⟩
    rw [fderiv_pi fun _ => hd]
    simp [hv, Subsingleton.elim i 0]
  · exact ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩

/-- Example: the horizontal lines are a proper family over the first coordinate. -/
theorem isProperFamily_horizontal : IsProperFamily n 1 (.fst ℝ ℝ ℝ) fun t => {x | x.2 - t = 0} := by
  refine isProperFamily_iff.2 ⟨isContinuousFamily_zeros (g := fun z => z.2.2 - z.1)
    (by fun_prop) fun t x _ h => ?_, fun t₀ R => ⟨max R (|t₀| + 1), ?_⟩⟩
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
    simp [fderiv_sub_const, fderiv_snd] at this
  · filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const (lt_add_one |t₀|)]
      with t ht x hx hR
    have hx' : x.2 = t := sub_eq_zero.1 hx
    exact max_le_max hR (hx' ▸ ht.le)

/-- Not an example: the vertical lines are not proper over the first coordinate. -/
theorem not_isProperFamily_vertical :
    ¬ IsProperFamily n 1 (.fst ℝ ℝ ℝ) fun t => {x | x.1 - t = 0} := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_bound 0 0
  have h1 := hC.self_of_nhds (0, |C| + 1) (by simp) (by simp)
  have h2 : |C| + 1 ≤ ‖((0 : ℝ), |C| + 1)‖ := (le_abs_self _).trans (le_max_right _ _)
  linarith [le_abs_self C]

/-- The horizontal lines at height `1 / t`, none for `t = 0`, are a continuous family. -/
theorem isContinuousFamily_escaping :
    IsContinuousFamily n 1 univ fun t => {x : ℝ × ℝ | t * x.2 - 1 = 0} := by
  refine isContinuousFamily_zeros (g := fun z => z.1 * z.2.2 - 1) (by fun_prop) fun t x hx h => ?_
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
  have ht : t = 0 := by
    simpa [fderiv_sub_const, fderiv_const_mul, fderiv_snd, differentiableAt_snd] using this
  simp [ht] at hx

/-- Not an example: a horizontal line runs off to infinity and vanishes, while every member of the
family is proper over the first coordinate. -/
theorem not_isProperFamily_escaping :
    (∀ t : ℝ, IsProperFamily n 1 (.fst ℝ ℝ ℝ) fun _ : Unit => {x | t * x.2 - 1 = 0}) ∧
      ¬ IsProperFamily n 1 (.fst ℝ ℝ ℝ) fun t : ℝ => {x | t * x.2 - 1 = 0} := by
  constructor
  · intro t
    refine isProperFamily_iff.2 ⟨isContinuousFamily_escaping.comp continuous_const, fun _ R =>
      ⟨max R |t⁻¹|, Eventually.of_forall fun _ x hx hR => max_le_max hR ?_⟩⟩
    have hx' : x.2 = t⁻¹ := eq_inv_of_mul_eq_one_right (sub_eq_zero.1 hx)
    exact (congrArg abs hx').le
  · intro h
    obtain ⟨C, hC⟩ := h.exists_bound 0 0
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, C < t⁻¹ := tendsto_inv_nhdsGT_zero.eventually_gt_atTop C
    obtain ⟨t, ⟨ht, htC⟩, ht0⟩ := ((hC.filter_mono nhdsWithin_le_nhds).and h1).and
      self_mem_nhdsWithin |>.exists
    have h2 := ht (0, t⁻¹) (by simp [ht0.ne']) (by simp)
    have h3 : t⁻¹ ≤ ‖((0 : ℝ), t⁻¹)‖ := (le_abs_self _).trans (le_max_right _ _)
    linarith

end Published2.ManifoldSpace.ProperSanity
