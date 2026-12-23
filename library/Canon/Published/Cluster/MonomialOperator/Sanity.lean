/-
Tests for the monomial part of the mutation intertwiners.
-/
import Canon.Published.Cluster.MonomialOperator
import Canon.Lemmas.Checks.FockGoncharov.FeedGenerators
import Canon.Lemmas.Cluster.QuantumIntertwiner.Gauge
import Mathlib

/-!
# Tests for the monomial part of a quantum cluster mutation

* The operator carries the generator `x'_k` of the mutated feed to `-x_k`, the generator `x'_i`, for
  `i ≠ k`, to `x_i + [ε_ik]₊ x_k`, and the coordinate `a'_k` to `∑ [-ε_kj]₊ a_j - a_k`. Up to a
  scalar it is the only operator that does so. With other generators of the Heisenberg algebras it
  fails to do so.
* The mutation intertwiner is the operator followed by the dilogarithm factor.
* For a feed with two vertices and `ε_01 = -1` the operator is `h ↦ h(a₁ - a₀, a₁)`, and for
  `ε_01 = 1` and `ε_01 = 0` it is the reflection `h ↦ h(-a₀, a₁)`.
-/

noncomputable section

namespace Published.Cluster

namespace MonomialOperatorSanity

open _root_.Cluster QuantumTeichmuller WeylSystem MeasureTheory Schrodinger

universe u

variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {f : RationalFeed I} {f' : RationalFeed J} {ħ : ℝ} {k : I} {μ : I ≃ J}

omit [DecidableEq J] in
/-- The operator is the pull-back for the identity of the index sets after the relabelling. -/
theorem monomialOperator_apply (f : RationalFeed I) (k : I) (μ : I ≃ J) (h : Schrodinger.L2 J) :
    monomialOperator f k μ h = f.mutationPullback k (Equiv.refl I) (relabelling μ h) := by
  change f.mutationPullback k μ h = _
  simp [RationalFeed.mutationPullback, relabelling_refl]

omit [DecidableEq J] in
/-- Value. The function `h` goes to `a ↦ h(a')`. -/
theorem coeFn_monomialOperator (f : RationalFeed I) (k : I) (μ : I ≃ J) (h : Schrodinger.L2 J) :
    (monomialOperator f k μ h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => h fun j =>
      if μ.symm j = k then ∑ q, max (-(f.ε k q : ℝ)) 0 * a q - a k else a (μ.symm j) := by
  have hL := LinearMap.measurePreserving_volume_of_involutive (f.logMutationPrime_involutive k)
  rw [monomialOperator_apply]
  filter_upwards [f.coeFn_mutationPullback k (relabelling μ h),
    hL.quasiMeasurePreserving.ae (coeFn_relabelling μ h)] with a h1 h2
  rw [h1, h2]
  congr 1
  funext j
  change Function.update a k (f.logMonomialMinus k a - a k) (μ.symm j) = _
  rw [Function.update_apply]
  simp [RationalFeed.logMonomialMinus]

omit [DecidableEq J] in
/-- Value. The mutation intertwiner is the operator followed by the dilogarithm factor
`Φ(x_k) Φ(x̃_k)⁻¹`. -/
theorem mutationIntertwiner_apply (f : RationalFeed I) (ħ : ℝ) (k : I) (μ : I ≃ J)
    (h : Schrodinger.L2 J) :
    f.mutationIntertwiner ħ k μ h = f.dilogFactor ħ k (monomialOperator f k μ h) := rfl

/-- Property. The operator carries the generator `x'_k` of the mutated feed to `-x_k`, and `x'_i` to
`x_i + [ε_ik]₊ x_k` for `i ≠ k`: the phase is that of the exponential of a sum. -/
theorem monomialOperator_xGroup (hμ : f.IsMutation f' k μ) (ħ t : ℝ) (h : Schrodinger.L2 J) :
    monomialOperator f k μ (f'.xGroup ħ (μ k) t h) =
        f.xGroup ħ k (-t) (monomialOperator f k μ h) ∧
      ∀ i, i ≠ k → monomialOperator f k μ (f'.xGroup ħ (μ i) t h) =
        Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
            Complex.I) •
          f.xGroup ħ i t (f.xGroup ħ k ((max (f.ε i k) 0 : ℤ) * t)
            (monomialOperator f k μ h)) := by
  have hσ : (RationalFeed.ClusterTransformation.mutation f k).IsIsomorphism f' μ :=
    ⟨hμ.exchange_eq, hμ.1⟩
  have e : ∀ i, monomialOperator f k μ (f'.xGroup ħ (μ i) t h) =
      f.mutationPullback k (Equiv.refl I) ((RationalFeed.ClusterTransformation.mutation f k).xGroup
        ħ i t (relabelling μ h)) := fun i => by
    rw [monomialOperator_apply, Checks.FeedGenerators.relabelling_xGroup hσ]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [e, monomialOperator_apply, f.xGroup_eq, RationalFeed.xGroup_eq,
      f.intertwines_mutationPullback ħ k, map_smul, doubleMap_doubleX, frameMutation_self,
      smul_neg, ← neg_smul]
  · rw [e, monomialOperator_apply]
    exact DFunLike.congr_fun (f.mutationPullback_comp_xGroup_of_ne ħ hi t) (relabelling μ h)

omit [DecidableEq J] in
/-- Property. The operator carries the multiplication by `exp (i t a'_(μ i))` to that by the image
of this function, where the image of `a'_(μ i)` is `a_i` for `i ≠ k` and `∑ [-ε_kj]₊ a_j - a_k` for
`i = k`. -/
theorem monomialOperator_positionGroup (f : RationalFeed I) (k : I) (μ : I ≃ J) (i : I) (t : ℝ)
    (h : Schrodinger.L2 J) :
    (monomialOperator f k μ (positionGroup (μ i) t h) : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Complex.exp ((t * if i = k then ∑ q, max (-(f.ε k q : ℝ)) 0 * a q - a k else a i : ℝ) *
        Complex.I) * monomialOperator f k μ h a := by
  have hq : Measure.QuasiMeasurePreserving
      (fun (a : I → ℝ) j => f.logMutationPrime k a (μ.symm j)) volume volume :=
    ((volume_preserving_arrowCongr' μ (.refl ℝ) (.id volume)).comp
      (LinearMap.measurePreserving_volume_of_involutive
        (f.logMutationPrime_involutive k))).quasiMeasurePreserving
  have hL : ∀ (a : I → ℝ) j, f.logMutationPrime k a (μ.symm j) =
      if μ.symm j = k then ∑ q, max (-(f.ε k q : ℝ)) 0 * a q - a k else a (μ.symm j) := by
    intro a j
    change Function.update a k (f.logMonomialMinus k a - a k) (μ.symm j) = _
    rw [Function.update_apply]
    simp [RationalFeed.logMonomialMinus]
  filter_upwards [coeFn_monomialOperator f k μ (positionGroup (μ i) t h),
    coeFn_monomialOperator f k μ h,
    hq.ae (coeFn_phase ⟨fun x => t * x (μ i), by fun_prop⟩ h)] with a h1 h2 h3
  simp only [hL, ContinuousMap.coe_mk] at h3
  rw [h1, h2, positionGroup, h3, Equiv.symm_apply_apply]

/-- Property. Up to a scalar the operator is the only one that acts on the generators `x'_p` and on
the coordinates `a'_p` as it does. -/
theorem exists_eq_smul_monomialOperator (f : RationalFeed I) (g : RationalFeed J) (k : I)
    (μ : I ≃ J) (hħ : 0 < ħ) {T : Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I}
    (hx : ∀ p t h, (monomialOperator f k μ).symm (T (g.xGroup ħ p t h)) =
      g.xGroup ħ p t ((monomialOperator f k μ).symm (T h)))
    (ha : ∀ p t h, (monomialOperator f k μ).symm (T (positionGroup p t h)) =
      positionGroup p t ((monomialOperator f k μ).symm (T h))) :
    ∃ c : ℂ, ∀ h, T h = c • monomialOperator f k μ h := by
  obtain ⟨c, hc⟩ := g.exists_eq_smul_one_of_commute_generators hħ
    (S := ((monomialOperator f k μ).symm.toContinuousLinearEquiv :
      Schrodinger.L2 I →L[ℂ] Schrodinger.L2 J) ∘L T)
    (fun p t => ContinuousLinearMap.ext fun h => hx p t h)
    (fun p t => ContinuousLinearMap.ext fun h => ha p t h)
  refine ⟨c, fun h => ?_⟩
  have e : (monomialOperator f k μ).symm (T h) = c • h := DFunLike.congr_fun hc h
  rw [← map_smul, ← e, LinearIsometryEquiv.apply_symm_apply]

/-- Failure. In the realisation (68), which is `x_p = πi ħ_p ∂/∂a_p - 2 ∑ [ε_pr]₊ a_r` in the
coordinates of (78), the operator does not carry `x'_k` to `-x_k` if there is a `q` with
`ε_kq ≠ 0`. -/
theorem exists_monomialOperator_ne (f : RationalFeed I) (ħ : ℝ) {k q : I} (hq : f.ε k q ≠ 0) :
    let x := fun (e : RationalFeed I) (t : ℝ) =>
      phase ⟨fun a => -(2 * t) * ∑ r, max (e.ε k r : ℝ) 0 * a r, by fun_prop⟩ *
        translation (Pi.single k (-t * (Real.pi * (ħ / e.d k))))
    ∃ t h, monomialOperator f k (Equiv.refl I)
        (x (RationalFeed.ClusterTransformation.mutation f k) t h) ≠
      x f (-t) (monomialOperator f k (Equiv.refl I) h) := by
  intro x
  obtain ⟨t, ht⟩ := f.exists_mutationPullback_comp_plus_ne ħ hq
  by_contra! hall
  exact ht (ContinuousLinearMap.ext fun h => hall t h)

/-- The feed with the vertices `0` and `1`, the multipliers `1` and `ε_01 = s`. -/
def pair (s : ℤ) : RationalFeed (Fin 2) where
  ε := !![0, s; -s, 0]
  d _ := 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- Value. For two vertices with `ε_01 = s` the mutation at `0` gives the operator
`h ↦ h([-s]₊ a₁ - a₀, a₁)`. So it is a reflection for `s = 0` and for `s = 1`, and `h(a₁ - a₀, a₁)`
for `s = -1`. -/
theorem coeFn_monomialOperator_pair (s : ℤ) (h : Schrodinger.L2 (Fin 2)) :
    (monomialOperator (pair s) 0 (Equiv.refl _) h : (Fin 2 → ℝ) → ℂ) =ᵐ[volume]
      fun a => h ![max (-(s : ℝ)) 0 * a 1 - a 0, a 1] := by
  filter_upwards [coeFn_monomialOperator (pair s) 0 (Equiv.refl _) h] with a ha
  rw [ha]
  congr 1
  funext j
  fin_cases j <;> simp [pair]

/-- Example. For two vertices with `ε_01 = -1` the mutation at `0` carries the coordinate `a'_0` to
`a_1 - a_0`. -/
theorem monomialOperator_positionGroup_pair (f : RationalFeed (Fin 2)) (hf : f.ε 0 1 = -1) (t : ℝ)
    (h : Schrodinger.L2 (Fin 2)) :
    monomialOperator f 0 (Equiv.refl _) (positionGroup 0 t h) =
      positionGroup 1 t (positionGroup 0 (-t) (monomialOperator f 0 (Equiv.refl _) h)) := by
  refine Lp.ext ?_
  filter_upwards [monomialOperator_positionGroup f 0 (Equiv.refl _) 0 t h,
    coeFn_phase ⟨fun x => t * x 1, by fun_prop⟩
      (positionGroup 0 (-t) (monomialOperator f 0 (Equiv.refl _) h)),
    coeFn_phase ⟨fun x => -t * x 0, by fun_prop⟩
      (monomialOperator f 0 (Equiv.refl _) h)] with a h1 h2 h3
  simp only [positionGroup] at h1 h2 h3 ⊢
  rw [Equiv.refl_apply] at h1
  rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp [Fin.sum_univ_two, hf, f.exchange_self]
  ring

end MonomialOperatorSanity

end Published.Cluster

end
