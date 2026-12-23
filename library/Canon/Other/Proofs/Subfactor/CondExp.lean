import Canon.Other.Proofs.Subfactor.Basic
import Canon.Other.Proofs.Subfactor.L2
import Canon.Other.Proofs.Lemmas.Subfactor.BoundedVectors

/-!
# The trace-preserving conditional expectation onto a subfactor

For a subfactor `N` of a II₁ factor `M`, the conditional expectation `E_N : M → N` sends `x` to the
only element `a` of `N` with `tr(y a) = tr(y x)` for all `y` in `N`. Such an element exists because
the orthogonal projection of `x̂` on the closure of `N` in `L²(M)` is a bounded vector.

## Main definitions

* `Canon.Subfactor.l2Subspace N`: the closure `L²(N)` of `N` in `L²(M)`.
* `Canon.Subfactor.condExp N`: the conditional expectation `E_N`.
-/

open scoped ComplexOrder InnerProductSpace
open Filter Topology

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M] (N : Subfactor M)

/-- The canonical map `N → L²(M)`. -/
noncomputable def toL2Sub : N →ₗ[ℂ] L2 M :=
  toL2.comp N.toStarSubalgebra.toSubalgebra.val.toLinearMap

@[simp]
theorem toL2Sub_apply (a : N) : N.toL2Sub a = toL2 (a : M) := rfl

/-- The subspace `L²(N)` of `L²(M)`: the closure of the image of `N`.
-/
noncomputable def l2Subspace : Submodule ℂ (L2 M) :=
  (LinearMap.range N.toL2Sub).topologicalClosure

instance : CompleteSpace N.l2Subspace :=
  (LinearMap.range N.toL2Sub).isClosed_topologicalClosure.completeSpace_coe

theorem toL2_mem_l2Subspace (a : N) : toL2 (a : M) ∈ N.l2Subspace :=
  Submodule.le_topologicalClosure _ ⟨a, rfl⟩

theorem l2Subspace_eq_closure : (N.l2Subspace : Set (L2 M)) = closure (Set.range N.toL2Sub) := by
  rw [l2Subspace, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- A vector of `L²(N)` that is bounded relative to `N` is the image of an element of `N`. -/
theorem exists_toL2_eq {ξ : L2 M} {C : ℝ} (hC : 0 ≤ C) (hξ : ξ ∈ N.l2Subspace)
    (h : ∀ a b : N, ‖⟪toL2 ((a * b : N) : M), ξ⟫_ℂ‖ ≤ C * ‖toL2 (a : M)‖ * ‖toL2 (b : M)‖) :
    ∃ a : N, ‖a‖ ≤ C ∧ toL2 (a : M) = ξ := by
  rcases hC.eq_or_lt with rfl | hC
  · refine ⟨0, by simp, ?_⟩
    simp only [ZeroMemClass.coe_zero, map_zero]
    have hrange : Set.range N.toL2Sub ⊆ {η | ⟪η, ξ⟫_ℂ = 0} := by
      rintro _ ⟨a, rfl⟩
      have := h a 1
      simpa using this
    have hz : (N.l2Subspace : Set (L2 M)) ⊆ {η | ⟪η, ξ⟫_ℂ = 0} :=
      N.l2Subspace_eq_closure ▸
        closure_minimal hrange (isClosed_eq (by fun_prop) continuous_const)
    exact (inner_self_eq_zero.1 (hz hξ)).symm
  let _ := CStarAlgebra.spectralOrder N
  have := CStarAlgebra.spectralOrderedRing N
  have hmem := BoundedVector.mem_closure_image_closedBall (tracePos N) N.toL2Sub
    (fun a b => inner_toL2 (a : M) (b : M)) hC.le (N.l2Subspace_eq_closure ▸ hξ) h
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose x hx hvx using hv
  set c : ℂ := ((C⁻¹ : ℝ) : ℂ) with hc
  have hnorm : ∀ a : M, (tr (star a * a)).re = ‖toL2 a‖ ^ 2 := fun a => (norm_toL2_sq a).symm
  have hball : ∀ n, c • (x n : M) ∈ N.toStarSubalgebra ∧ ‖c • (x n : M)‖ ≤ 1 := fun n => by
    refine ⟨N.toStarSubalgebra.smul_mem (x n).2 c, ?_⟩
    rw [norm_smul, hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hC.le),
      inv_mul_le_one₀ hC]
    exact mem_closedBall_zero_iff.1 (hx n)
  have htend : Tendsto (fun n => toL2 (c • (x n : M))) atTop (𝓝 (c • ξ)) := by
    simp only [map_smul, ← toL2Sub_apply, hvx]
    exact hlim.const_smul c
  obtain ⟨a, ha, ha1, halim⟩ := N.isVonNeumannSubalgebra _ hball fun ε hε => by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 htend.cauchySeq _ (Real.sqrt_pos.2 hε)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [hnorm, map_sub, ← dist_eq_norm]
    calc _ < Real.sqrt ε ^ 2 := by gcongr; exact hK m hm n hn
      _ = ε := Real.sq_sqrt hε.le
  have hlim' : Tendsto (fun n => toL2 (c • (x n : M))) atTop (𝓝 (toL2 a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := halim.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    rw [hnorm, Real.sqrt_sq (norm_nonneg _), map_sub]
  refine ⟨(C : ℂ) • ⟨a, ha⟩, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC.le]
    exact mul_le_of_le_one_right hC.le ha1
  · have := tendsto_nhds_unique hlim' htend
    change toL2 ((C : ℂ) • a) = ξ
    rw [map_smul, this, smul_smul, hc, ← Complex.ofReal_mul, mul_inv_cancel₀ hC.ne',
      Complex.ofReal_one, one_smul]

theorem exists_toL2_eq_starProjection (x : M) :
    ∃ a : N, ‖a‖ ≤ ‖x‖ ∧ toL2 (a : M) = N.l2Subspace.starProjection (toL2 x) := by
  refine N.exists_toL2_eq (norm_nonneg x) (Submodule.starProjection_apply_mem _ _) fun a b => ?_
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (N.toL2_mem_l2Subspace _), inner_toL2]
  have : tr (star ((a * b : N) : M) * x) = ⟪toL2 (a : M), toL2 (x * star (b : M))⟫_ℂ := by
    rw [inner_toL2, MulMemClass.coe_mul, star_mul, mul_assoc, tr_mul_comm, mul_assoc]
  rw [this]
  refine (norm_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖toL2 (a : M)‖ * (‖x‖ * ‖toL2 (star (b : M))‖) := by
        gcongr; exact norm_toL2_mul_le x _
    _ = _ := by rw [norm_toL2_star]; ring

/-- For every `x` in `M` there is exactly one `a` in `N` with `tr(y a) = tr(y x)` for all `y` in
`N`. -/
theorem existsUnique_trace_mul_eq (x : M) :
    ∃! a : N, ∀ y : N, tr ((y : M) * (a : M)) = tr ((y : M) * x) := by
  obtain ⟨a, -, ha⟩ := N.exists_toL2_eq_starProjection x
  have key : ∀ y : N, tr ((y : M) * (a : M)) = tr ((y : M) * x) := fun y => by
    have h : ⟪toL2 ((star y : N) : M), toL2 (a : M)⟫_ℂ = ⟪toL2 ((star y : N) : M), toL2 x⟫_ℂ := by
      rw [ha, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (N.toL2_mem_l2Subspace _)]
    simpa [inner_toL2] using h
  refine ⟨a, key, fun b hb => ?_⟩
  have h0 : tr (star (b - a : N) * (b - a)) = 0 := by
    change tr (star ((b - a : N) : M) * ((b - a : N) : M)) = 0
    rw [AddSubgroupClass.coe_sub, mul_sub, map_sub, sub_eq_zero]
    exact (hb (star (b - a))).trans (key (star (b - a))).symm
  exact sub_eq_zero.1 (eq_zero_of_trace_star_mul_self_re_le_zero (by rw [h0]; simp))

/-- The trace-preserving conditional expectation `E_N : M → N` of a subfactor: `E_N x` is the only
element `a` of `N` with `tr(y a) = tr(y x)` for all `y` in `N`.
-/
noncomputable def condExp : M →ₗ[ℂ] N where
  toFun x := (N.existsUnique_trace_mul_eq x).choose
  map_add' x y := ((N.existsUnique_trace_mul_eq (x + y)).choose_spec.2
    ((N.existsUnique_trace_mul_eq x).choose + (N.existsUnique_trace_mul_eq y).choose) fun z => by
      rw [AddMemClass.coe_add, mul_add, mul_add, map_add, map_add,
        (N.existsUnique_trace_mul_eq x).choose_spec.1,
        (N.existsUnique_trace_mul_eq y).choose_spec.1]).symm
  map_smul' c x := ((N.existsUnique_trace_mul_eq (c • x)).choose_spec.2
    (c • (N.existsUnique_trace_mul_eq x).choose) fun z => by
      rw [SetLike.val_smul, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
        (N.existsUnique_trace_mul_eq x).choose_spec.1]).symm

theorem trace_mul_condExp (y : N) (x : M) :
    tr ((y : M) * (N.condExp x : M)) = tr ((y : M) * x) :=
  (N.existsUnique_trace_mul_eq x).choose_spec.1 y

theorem condExp_eq_of_trace_mul {x : M} {a : N}
    (h : ∀ y : N, tr ((y : M) * (a : M)) = tr ((y : M) * x)) : N.condExp x = a :=
  ((N.existsUnique_trace_mul_eq x).choose_spec.2 a h).symm

@[simp]
theorem condExp_coe (a : N) : N.condExp (a : M) = a :=
  N.condExp_eq_of_trace_mul fun _ => rfl

theorem trace_condExp (x : M) : tr (N.condExp x : M) = tr x := by
  simpa using N.trace_mul_condExp 1 x

theorem condExp_mul_left (a : N) (x : M) : N.condExp ((a : M) * x) = a * N.condExp x :=
  N.condExp_eq_of_trace_mul fun y => by
    rw [MulMemClass.coe_mul, ← mul_assoc, ← mul_assoc]
    exact N.trace_mul_condExp (y * a) x

theorem condExp_mul_right (x : M) (a : N) : N.condExp (x * (a : M)) = N.condExp x * a :=
  N.condExp_eq_of_trace_mul fun y => by
    rw [MulMemClass.coe_mul, ← mul_assoc, tr_mul_comm, ← mul_assoc, ← mul_assoc,
      tr_mul_comm _ (a : M), ← mul_assoc]
    exact N.trace_mul_condExp (a * y) x

theorem toL2_condExp (x : M) :
    toL2 (N.condExp x : M) = N.l2Subspace.starProjection (toL2 x) := by
  obtain ⟨a, -, ha⟩ := N.exists_toL2_eq_starProjection x
  suffices N.condExp x = a by rw [this, ha]
  refine N.condExp_eq_of_trace_mul fun y => ?_
  have h : ⟪toL2 ((star y : N) : M), toL2 (a : M)⟫_ℂ = ⟪toL2 ((star y : N) : M), toL2 x⟫_ℂ := by
    rw [ha, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (N.toL2_mem_l2Subspace _)]
  simpa [inner_toL2] using h

theorem norm_condExp_le (x : M) : ‖N.condExp x‖ ≤ ‖x‖ := by
  obtain ⟨a, hle, ha⟩ := N.exists_toL2_eq_starProjection x
  rwa [show N.condExp x = a from Subtype.ext (toL2_injective (by rw [toL2_condExp, ha]))]

theorem condExp_star (x : M) : N.condExp (star x) = star (N.condExp x) :=
  N.condExp_eq_of_trace_mul fun y => by
    rw [tr_mul_comm, tr_mul_comm (y : M),
      show (y : M) = star ((star y : N) : M) from (star_star _).symm]
    change tr (star (N.condExp x : M) * star ((star y : N) : M)) = _
    rw [← star_mul, ← star_mul, tr_star, tr_star, N.trace_mul_condExp]

end Canon.Subfactor
