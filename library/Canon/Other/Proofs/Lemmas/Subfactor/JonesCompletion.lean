import Canon.Other.Proofs.Lemmas.Subfactor.TracialCompletion
import Canon.Other.Proofs.Lemmas.Subfactor.MarkovUniqueness

/-!
# The completion of a Markov state on the algebra of Jones projections is a II₁ factor

Let a ⋆-algebra with a bounded tracial state be generated, as far as its representation goes, by
self-adjoint idempotents with the relations of Temperley, Lieb and Jones and the Markov property.
Then the von Neumann algebra of the state is a factor of infinite dimension.

## Main results

* `Canon.BoundedTracialState.IsJonesGenerated.exists_eq_smul_one`: the centre is scalar.
* `Canon.BoundedTracialState.IsJonesGenerated.not_finiteDimensional`: infinite dimension.
-/

open Filter
open scoped ComplexOrder InnerProductSpace

namespace Canon.BoundedTracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The state `φ` is a Markov state with parameter `τ` on the Jones projections `e k`, which
generate the algebra in the representation. -/
structure IsJonesGenerated (φ : BoundedTracialState A) (e : ℕ → A) (τ : ℝ) : Prop where
  pos : 0 < τ
  star_eq : ∀ k, star (φ.lmul (e k)) = φ.lmul (e k)
  family : MarkovUniqueness.IsJonesFamily (fun k => φ.lmul (e k)) (τ : ℂ)
  markov : ∀ n, ∀ a ∈ Algebra.adjoin ℂ (e '' Set.Iio n),
    φ.vectorState (φ.lmul a * φ.lmul (e n)) = (τ : ℂ) * φ.vectorState (φ.lmul a)
  generates : ∀ a, φ.lmul a ∈ Algebra.adjoin ℂ (Set.range fun k => φ.lmul (e k))

/-- If the `e k` generate the algebra, their images generate its image. -/
theorem lmul_mem_adjoin_of_generates {φ : BoundedTracialState A} {e : ℕ → A} {a : A}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range e)) :
    φ.lmul a ∈ Algebra.adjoin ℂ (Set.range fun k => φ.lmul (e k)) := by
  have h : φ.lmul.toAlgHom a ∈ (Algebra.adjoin ℂ (Set.range e)).map φ.lmul.toAlgHom :=
    ⟨a, ha, rfl⟩
  rwa [AlgHom.map_adjoin, ← Set.range_comp] at h

namespace IsJonesGenerated

variable {φ : BoundedTracialState A} {e : ℕ → A} {τ : ℝ} (h : IsJonesGenerated φ e τ)
include h

theorem markov_op (n : ℕ) (T : φ.Space →L[ℂ] φ.Space)
    (hT : T ∈ MarkovUniqueness.initialAlgebra (fun k => φ.lmul (e k)) n) :
    φ.vectorState (T * φ.lmul (e n)) = (τ : ℂ) * φ.vectorState T := by
  have hT' : T ∈ (Algebra.adjoin ℂ (e '' Set.Iio n)).map φ.lmul.toAlgHom := by
    rw [AlgHom.map_adjoin, ← Set.image_comp]
    exact hT
  obtain ⟨a, ha, rfl⟩ := hT'
  exact h.markov n a ha

theorem vectorState_proj (k : ℕ) : φ.vectorState (φ.lmul (e k)) = (τ : ℂ) := by
  rw [← one_mul (φ.lmul (e k)), h.markov_op k 1 (one_mem _), φ.vectorState_one, mul_one]

theorem vectorState_proj_mul_proj {i j : ℕ} (hij : i < j) :
    φ.vectorState (φ.lmul (e i) * φ.lmul (e j)) = (τ : ℂ) * τ := by
  rw [h.markov_op j _ (MarkovUniqueness.mem_initialAlgebra (fun k => φ.lmul (e k)) hij),
    h.vectorState_proj]

theorem inner_sub_mean {i j : ℕ} (hij : i < j) :
    ⟪(φ.lmul (e i) - (τ : ℂ) • 1) (φ.vec 1), (φ.lmul (e j) - (τ : ℂ) • 1) (φ.vec 1)⟫_ℂ = 0 := by
  rw [φ.inner_apply_apply]
  simp only [star_sub, h.star_eq, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul,
    smul_eq_mul, h.vectorState_proj_mul_proj hij, h.vectorState_proj, φ.vectorState_one]
  ring

theorem norm_sq_sum_sub_mean (N n : ℕ) :
    ‖∑ j ∈ Finset.range N, (φ.lmul (e (n + j)) - (τ : ℂ) • 1) (φ.vec 1)‖ ^ 2 ≤ N * τ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have horth : (⟪∑ j ∈ Finset.range N, (φ.lmul (e (n + j)) - (τ : ℂ) • 1) (φ.vec 1),
        (φ.lmul (e (n + N)) - (τ : ℂ) • 1) (φ.vec 1)⟫_ℂ) = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun j hj => h.inner_sub_mean
        (by simp only [Finset.mem_range] at hj; omega)
    have hone : ‖(φ.lmul (e (n + N)) - (τ : ℂ) • 1) (φ.vec 1)‖ ^ 2 ≤ τ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), φ.inner_apply_apply]
      have hsq : φ.lmul (e (n + N)) * φ.lmul (e (n + N)) = φ.lmul (e (n + N)) :=
        h.family.sq_eq (n + N)
      simp only [star_sub, h.star_eq, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul,
        smul_eq_mul, hsq, h.vectorState_proj, φ.vectorState_one, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg τ]
    rw [Finset.sum_range_succ, norm_add_sq (𝕜 := ℂ), horth]
    simp only [map_zero, mul_zero, add_zero, Nat.cast_succ]
    linarith

/-- A functional `x ↦ ⟪Ω, z x Ω⟫` which is constant on `w e k` for distant `k` takes there `τ`
times its value on `w`. -/
theorem eq_tau_mul_of_forall (z w : φ.Space →L[ℂ] φ.Space) (c : ℂ) (n : ℕ)
    (hc : ∀ k, n + 1 ≤ k → φ.vectorState (z * (w * φ.lmul (e k))) = c) :
    c = (τ : ℂ) * φ.vectorState (z * w) := by
  set u := c - (τ : ℂ) * φ.vectorState (z * w) with hu
  set K := ‖z * w‖ with hK
  have hsum : ∀ N : ℕ, (N : ℂ) * u =
      φ.vectorState (z * (w * ∑ j ∈ Finset.range N, (φ.lmul (e (n + 1 + j)) - (τ : ℂ) • 1))) := by
    intro N
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun j _ => show
      φ.vectorState (z * (w * (φ.lmul (e (n + 1 + j)) - (τ : ℂ) • 1))) = u by
        rw [mul_sub, mul_sub, map_sub, hc _ (by omega), mul_smul_comm, mul_one,
          mul_smul_comm, map_smul, smul_eq_mul, hu],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbd : ∀ N : ℕ, ((N : ℝ) * ‖u‖) ^ 2 ≤ K ^ 2 * (N * τ) := by
    intro N
    rw [show (N : ℝ) * ‖u‖ = ‖(N : ℂ) * u‖ by rw [norm_mul, Complex.norm_natCast], hsum N,
      φ.vectorState_apply, ← mul_assoc,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sum_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul φ.norm_vec_one.le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        zero_le_one)) 2).trans ?_
    rw [one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (h.norm_sq_sum_sub_mean N (n + 1)) (sq_nonneg _)
  have : ‖u‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2 * τ / ‖u‖ ^ 2)
    rw [div_lt_iff₀ (by positivity)] at hN
    have hN0 : (0 : ℝ) < N := by
      have := h.pos
      have : (0 : ℝ) ≤ K ^ 2 * τ := by positivity
      by_contra hN0
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hN0) (sq_nonneg ‖u‖)]
    nlinarith [hbd N, mul_pos hN0 (sub_pos.2 hN)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

omit h in
theorem mem_factor_of_mem_adjoin {x : φ.Space →L[ℂ] φ.Space}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range fun k => φ.lmul (e k))) : x ∈ φ.factor :=
  Algebra.adjoin_le (S := φ.factor.toStarSubalgebra.toSubalgebra)
    (Set.range_subset_iff.2 fun k => φ.lmul_mem_factor (e k)) hx

/-- The centre of the von Neumann algebra consists of scalars. -/
theorem exists_eq_smul_one {z : φ.Space →L[ℂ] φ.Space} (hz : z ∈ φ.factor)
    (hzc : z ∈ φ.factor.commutant) : ∃ c : ℂ, z = c • 1 := by
  have hzx : ∀ x ∈ φ.factor, x * z = z * x := fun x hx =>
    VonNeumannAlgebra.mem_commutant_iff.1 hzc x hx
  have key : ∀ x ∈ Algebra.adjoin ℂ (Set.range fun k => φ.lmul (e k)),
      φ.vectorState (z * x) = φ.vectorState z * φ.vectorState x := fun x hx => by
    have := MarkovUniqueness.eq_mul_markov (ψ := φ.vectorState.comp (LinearMap.mulLeft ℂ z))
      h.family ?_ ?_ φ.vectorState φ.vectorState_one
      (fun x hx y hy => φ.vectorState_mul_comm (mem_factor_of_mem_adjoin hx)
        (mem_factor_of_mem_adjoin hy))
      h.markov_op hx
    · simpa using this
    · intro x hx y hy
      have hx' := mem_factor_of_mem_adjoin hx
      have hy' := mem_factor_of_mem_adjoin hy
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, φ.vectorState_mul_comm (mul_mem hz hx') hy', ← mul_assoc, hzx y hy',
        mul_assoc]
    · exact fun n w _ c hc => h.eq_tau_mul_of_forall z w c n hc
  refine ⟨φ.vectorState z, φ.isTracialVector.ext hz ?_ ?_⟩
  · exact Submodule.smul_mem φ.factor.toStarSubalgebra.toSubalgebra.toSubmodule _
      (one_mem φ.factor)
  refine sub_eq_zero.1 (φ.eq_zero_of_forall_inner_vec fun a => ?_)
  have hk := key _ (h.generates (star a))
  rw [← hzx _ (φ.lmul_mem_factor _), StarHomClass.map_star φ.lmul,
    ← φ.inner_apply_apply, φ.lmul_vec, mul_one] at hk
  rw [inner_sub_right, smul_apply, one_apply_eq_self, inner_smul_right, sub_eq_zero,
    hk, φ.vectorState_apply (star (φ.lmul a)), ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, φ.lmul_vec, mul_one]

/-- The product `e 0 * e 2 * ⋯` of the first `N` pairwise commuting projections. -/
theorem exists_projection (N : ℕ) :
    ∃ p ∈ MarkovUniqueness.initialAlgebra (fun k => φ.lmul (e k)) (2 * N),
      star p = p ∧ p * p = p ∧ φ.vectorState p = (τ : ℂ) ^ N := by
  induction N with
  | zero => exact ⟨1, one_mem _, star_one _, one_mul 1, by rw [φ.vectorState_one, pow_zero]⟩
  | succ N ih =>
    obtain ⟨p, hp, hps, hpp, hpt⟩ := ih
    have hc : Commute p (φ.lmul (e (2 * N + 1))) := h.family.commute le_rfl hp
    refine ⟨p * φ.lmul (e (2 * N + 1)),
      mul_mem (MarkovUniqueness.initialAlgebra_mono _ (by omega) hp)
        (MarkovUniqueness.mem_initialAlgebra (fun k => φ.lmul (e k)) (by omega)), ?_, ?_, ?_⟩
    · rw [star_mul, hps, h.star_eq, hc.eq]
    · have hsq : φ.lmul (e (2 * N + 1)) * φ.lmul (e (2 * N + 1)) = φ.lmul (e (2 * N + 1)) :=
        h.family.sq_eq _
      rw [mul_assoc, ← mul_assoc (φ.lmul _) p, ← hc.eq, mul_assoc, hsq, ← mul_assoc, hpp]
    · rw [h.markov_op _ p (MarkovUniqueness.initialAlgebra_mono _ (by omega) hp), hpt, pow_succ']

/-- The von Neumann algebra is infinite dimensional. -/
theorem not_finiteDimensional (hτ1 : τ < 1) :
    ¬ FiniteDimensional ℂ φ.factor.toStarSubalgebra := by
  intro hfd
  let L : φ.factor.toStarSubalgebra →ₗ[ℂ] φ.Space :=
    { toFun := fun T => (T : φ.Space →L[ℂ] φ.Space) (φ.vec 1)
      map_add' := fun S T => by simp
      map_smul' := fun c T => by simp }
  have hinj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun T hT =>
    Subtype.ext (φ.isTracialVector.ext T.2 (zero_mem _) (by simpa [L] using hT))
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith hinj
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (K : ℝ) ^ 2) hτ1
  obtain ⟨p, hp, hps, hpp, hpt⟩ := h.exists_projection N
  have hpF : p ∈ φ.factor :=
    mem_factor_of_mem_adjoin (MarkovUniqueness.initialAlgebra_le_range _ _ hp)
  have hnorm : ‖p (φ.vec 1)‖ ^ 2 = τ ^ N := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), φ.inner_apply_apply, hps, hpp, hpt, ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hp1 : 1 ≤ ‖p‖ := by
    have hne : ‖p‖ ≠ 0 := fun h0 => by
      have hp0 : p = 0 := norm_eq_zero.1 h0
      rw [hp0, zero_apply, norm_zero, zero_pow two_ne_zero] at hnorm
      exact (pow_ne_zero N h.pos.ne') hnorm.symm
    have hle := norm_mul_le p p
    rw [hpp] at hle
    nlinarith [lt_of_le_of_ne (norm_nonneg p) (Ne.symm hne)]
  have hle := hK.le_mul_dist (⟨p, hpF⟩ : φ.factor.toStarSubalgebra) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hle
  change ‖p‖ ≤ (K : ℝ) * ‖p (φ.vec 1)‖ at hle
  have h1 : 1 ≤ (K : ℝ) ^ 2 * τ ^ N := by
    rw [← hnorm, ← mul_pow]
    exact one_le_pow₀ (hp1.trans hle)
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  rw [lt_div_iff₀ hK2] at hN
  linarith

end IsJonesGenerated

end Canon.BoundedTracialState
