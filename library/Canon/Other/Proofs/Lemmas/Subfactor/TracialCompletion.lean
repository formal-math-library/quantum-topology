import Canon.Other.Proofs.Subfactor.TracialVector
import Canon.Other.Proofs.Lemmas.Subfactor.TracialGNS

/-!
# The finite von Neumann algebra of a bounded tracial state

The commutant of the right multiplications on the Hilbert space of a bounded tracial state is a
von Neumann algebra containing the left multiplications, and the vector of `1` is tracial for it.

## Main results

* `Canon.BoundedTracialState.factor`: the von Neumann algebra.
* `Canon.BoundedTracialState.isTracialVector`: its tracial vector.
-/

open Filter
open scoped ComplexOrder InnerProductSpace

namespace Canon.BoundedTracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (φ : BoundedTracialState A)

theorem eq_zero_of_forall_inner_vec {ξ : φ.Space} (h : ∀ a, ⟪φ.vec a, ξ⟫_ℂ = 0) : ξ = 0 :=
  inner_self_eq_zero.1 <| congrFun
    (φ.denseRange_vec.equalizer (g := fun η => ⟪η, ξ⟫_ℂ) (h := fun _ => (0 : ℂ))
      (by fun_prop) continuous_const (funext h)) ξ

/-- The von Neumann algebra of the completion: the commutant of the right
multiplications. -/
noncomputable def factor : VonNeumannAlgebra (φ.Space) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range φ.rmul)
  centralizer_centralizer' := by
    have hstar : star (Set.range φ.rmul) ⊆ Set.range φ.rmul := by
      rintro T ⟨a, ha⟩
      exact ⟨star a, by rw [← φ.star_rmul, ha, star_star]⟩
    have h : (StarSubalgebra.centralizer ℂ (Set.range φ.rmul) :
        Set (φ.Space →L[ℂ] φ.Space)) =
        Set.centralizer (Set.range φ.rmul) := by
      rw [StarSubalgebra.coe_centralizer, Set.union_eq_self_of_subset_right hstar]
    refine (congrArg (fun t => Set.centralizer (Set.centralizer t)) h).trans ?_
    exact (Set.centralizer_centralizer_centralizer _).trans h.symm

theorem commute_rmul {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor)
    (a : A) : T * φ.rmul a = φ.rmul a * T :=
  (((StarSubalgebra.mem_centralizer_iff ℂ).1 hT) _ ⟨a, rfl⟩).1.symm

theorem mem_factor_of_commute {T : φ.Space →L[ℂ] φ.Space}
    (h : ∀ a, T * φ.rmul a = φ.rmul a * T) : T ∈ φ.factor := by
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨(h a).symm, ?_⟩
  rw [φ.star_rmul]
  exact (h (star a)).symm

theorem lmul_mem_factor (a : A) : φ.lmul a ∈ φ.factor :=
  φ.mem_factor_of_commute fun b => φ.commute_lmul_rmul a b

theorem apply_vec {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor)
    (a : A) :
    T (φ.vec a) = φ.rmul a (T (φ.vec 1)) := by
  have := congrArg (fun S : φ.Space →L[ℂ] φ.Space => S (φ.vec 1))
    (φ.commute_rmul hT a)
  simpa [φ.rmul_vec] using this

theorem inner_vec_star_apply {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor)
    (b : A) :
    ⟪φ.vec b, star T (φ.vec 1)⟫_ℂ =
      ⟪T (φ.vec 1), φ.vec (star b)⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    φ.apply_vec hT b, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, φ.star_rmul,
    φ.rmul_vec, one_mul]

/-- The adjoint is isometric on the orbit of the vector of `1`. -/
theorem inner_star_apply {S T : φ.Space →L[ℂ] φ.Space} (hS : S ∈ φ.factor)
    (hT : T ∈ φ.factor) :
    ⟪star S (φ.vec 1), star T (φ.vec 1)⟫_ℂ =
      ⟪T (φ.vec 1), S (φ.vec 1)⟫_ℂ := by
  set Ω := φ.vec 1 with hΩ
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.1 (φ.denseRange_vec (star S Ω))
  choose a ha using hb
  have hsq : ∀ x : A,
      ‖φ.vec (star x)‖ = ‖φ.vec x‖ := fun x => by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      φ.inner_vec, φ.inner_vec,
      φ.tracial_star]
  have hc : CauchySeq fun n => φ.vec (star (a n)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have := hK m hm n hn
    rwa [← ha m, ← ha n, dist_eq_norm, ← map_sub, ← hsq, star_sub, map_sub, ← dist_eq_norm] at this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have hv' : v = S Ω := by
    refine sub_eq_zero.1 (φ.eq_zero_of_forall_inner_vec fun c => ?_)
    rw [inner_sub_right, sub_eq_zero]
    have h1 : Tendsto (fun n => ⟪φ.vec c, φ.vec (star (a n))⟫_ℂ)
        atTop (nhds ⟪φ.vec c, v⟫_ℂ) :=
      tendsto_const_nhds.inner hv
    have h2 : Tendsto (fun n => ⟪b n, φ.vec (star c)⟫_ℂ)
        atTop (nhds ⟪star S Ω, φ.vec (star c)⟫_ℂ) :=
      hlim.inner tendsto_const_nhds
    have h3 := φ.inner_vec_star_apply (star_mem (s := φ.factor) hS) c
    rw [star_star] at h3
    refine (tendsto_nhds_unique h1 (h2.congr fun n => ?_)).trans h3.symm
    rw [← ha n, φ.inner_vec, φ.inner_vec]
    exact φ.tracial _ _
  have h1 : Tendsto (fun n => ⟪b n, star T Ω⟫_ℂ) atTop (nhds ⟪star S Ω, star T Ω⟫_ℂ) :=
    hlim.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪T Ω, φ.vec (star (a n))⟫_ℂ) atTop
      (nhds ⟪T Ω, v⟫_ℂ) :=
    tendsto_const_nhds.inner hv
  rw [← hv']
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [← ha n]
  exact (φ.inner_vec_star_apply hT (a n)).symm

theorem norm_vec_one : ‖φ.vec 1‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), φ.inner_vec_one,
    φ.map_one']
  simp

/-- The vector of `1` is tracial for the von Neumann algebra of the Jones projections. -/
theorem isTracialVector : IsSeparatingTracialVector (φ.factor) (φ.vec 1) where
  norm_eq_one := φ.norm_vec_one
  inner_mul_comm S hS T hT := by
    have h := φ.inner_star_apply hS (star_mem (s := φ.factor) hT)
    rw [star_star] at h
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, h, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  cyclic_commutant := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    refine φ.denseRange_vec.mono ?_
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨φ.rmul a, ?_, ?_⟩
    · exact VonNeumannAlgebra.mem_commutant_iff.2 fun T hT => φ.commute_rmul hT a
    · show φ.rmul a (φ.vec 1) = _
      rw [φ.rmul_vec, one_mul]

/-- The functional of the vector of `1`. -/
noncomputable def vectorState :
    (φ.Space →L[ℂ] φ.Space) →ₗ[ℂ] ℂ where
  toFun T := ⟪φ.vec 1, T (φ.vec 1)⟫_ℂ
  map_add' S T := by simp [inner_add_right]
  map_smul' c T := by simp

theorem vectorState_apply (T : φ.Space →L[ℂ] φ.Space) :
    φ.vectorState T = ⟪φ.vec 1, T (φ.vec 1)⟫_ℂ := rfl

theorem vectorState_mul_comm {S T : φ.Space →L[ℂ] φ.Space} (hS : S ∈ φ.factor)
    (hT : T ∈ φ.factor) : φ.vectorState (S * T) = φ.vectorState (T * S) :=
  (φ.isTracialVector).inner_mul_comm S hS T hT

theorem inner_apply_apply (S T : φ.Space →L[ℂ] φ.Space) :
    ⟪S (φ.vec 1), T (φ.vec 1)⟫_ℂ = φ.vectorState (star S * T) := by
  rw [φ.vectorState_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem vectorState_one : φ.vectorState 1 = 1 := by
  simp [φ.vectorState_apply, inner_self_eq_norm_sq_to_K, φ.norm_vec_one]

end Canon.BoundedTracialState
