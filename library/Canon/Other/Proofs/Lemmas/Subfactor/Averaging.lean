import Canon.Other.Proofs.Lemmas.Subfactor.SelfSubfactor
import Canon.Other.Proofs.Subfactor.CondExp
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Averaging over the unitaries of a II₁ factor

For a bounded operator `Q` on `L²(M)` commuting with left multiplication, suitable convex
combinations of its conjugates by right multiplications with unitaries converge strongly to the
scalar `⟪1̂, Q 1̂⟫`.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_seq_tendsto_average`
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace Canon

namespace Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

open FiniteVonNeumannAlgebra

theorem l2Subspace_self : (Subfactor.self M).l2Subspace = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun ξ => ?_
  rw [← SetLike.mem_coe, l2Subspace_eq_closure]
  exact closure_mono (t := Set.range (Subfactor.self M).toL2Sub)
    (Set.range_subset_iff.2 fun x => ⟨⟨x, mem_self x⟩, rfl⟩) (denseRange_toL2 ξ)

end Subfactor

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

theorem adjoint_rightMul (b : M) : adjoint (rightMul b) = rightMul (star b) := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ξ
  refine denseRange_toL2.eq_of_inner_right ℂ fun a => ?_
  simp only [Function.comp_apply]
  rw [adjoint_inner_right, rightMul_toL2, rightMul_toL2, inner_toL2, inner_toL2, star_mul,
    mul_assoc, tr_mul_comm, mul_assoc]

theorem norm_eq_of_adjoint_mul_eq_one {T : L2 M →L[ℂ] L2 M} (h : adjoint T * T = 1) (ξ : L2 M) :
    ‖T ξ‖ = ‖ξ‖ := by
  have h2 : ⟪T ξ, T ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← adjoint_inner_right, show adjoint T (T ξ) = (adjoint T * T) ξ from rfl, h]; rfl
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h2, ← norm_eq_sqrt_re_inner]

theorem rightMul_mul (a b : M) : rightMul (a * b) = rightMul b * rightMul a := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ζ
  simp [mul_assoc]

theorem rightMul_one : rightMul (1 : M) = 1 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ζ
  simp

theorem norm_rightMul_apply_of_unitary {u : M} (hu : u ∈ unitary M) (ξ : L2 M) :
    ‖rightMul u ξ‖ = ‖ξ‖ :=
  norm_eq_of_adjoint_mul_eq_one
    (by rw [adjoint_rightMul, ← rightMul_mul, Unitary.mul_star_self_of_mem hu, rightMul_one]) ξ

theorem norm_leftMul_apply_of_unitary {u : M} (hu : u ∈ unitary M) (ξ : L2 M) :
    ‖leftMul u ξ‖ = ‖ξ‖ :=
  norm_eq_of_adjoint_mul_eq_one (by
    rw [show adjoint (leftMul u) = leftMul (star u) from (map_star leftMul u).symm, ← map_mul,
      Unitary.star_mul_self_of_mem hu, map_one]) ξ

variable [IIOneFactor M]

/-- A vector bounded relative to left multiplication and fixed by all `ξ ↦ u ξ u⋆` is scalar. -/
theorem eq_smul_toL2_one {ξ : L2 M} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a : M, ‖leftMul a ξ‖ ≤ C * ‖toL2 a‖)
    (hfix : ∀ u ∈ unitary M, leftMul u (rightMul (star u) ξ) = ξ) :
    ξ = ⟪toL2 (1 : M), ξ⟫_ℂ • toL2 1 := by
  obtain ⟨⟨b, _⟩, -, rfl⟩ := (Subfactor.self M).exists_toL2_eq hC
    (by rw [Subfactor.l2Subspace_self]; trivial) fun a b => by
      rw [MulMemClass.coe_mul, ← leftMul_toL2, ← adjoint_inner_right,
        show adjoint (leftMul (a : M)) = leftMul (star (a : M)) from (map_star leftMul _).symm]
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖toL2 (b : M)‖ * (C * ‖toL2 (star (a : M))‖) := by gcongr; exact hb _
        _ = _ := by rw [norm_toL2_star]; ring
  have hcomm : ∀ u ∈ unitary M, u * b = b * u := fun u hu => by
    have := hfix u hu
    rw [rightMul_toL2, leftMul_toL2] at this
    have h := congrArg (· * u) (toL2_injective this)
    simpa [mul_assoc, Unitary.star_mul_self_of_mem hu] using h
  have hcent : b ∈ Set.center M := Semigroup.mem_center_iff.2 fun y => by
    obtain ⟨u, c, rfl, -⟩ := CStarAlgebra.exists_sum_four_unitary y
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [hcomm _ (u i).2]
  rw [IIOneFactor.center_eq] at hcent
  obtain ⟨c, rfl⟩ := hcent
  rw [inner_toL2, star_one, one_mul, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, tr_one,
    smul_eq_mul, mul_one]
omit [IIOneFactor M] in
theorem leftMul_apply_toL2_one (a : M) : leftMul a (toL2 1) = toL2 a := by
  simp

/-- The conjugate of an operator by the right multiplication with `u`. -/
noncomputable def rightConj (u : M) : (L2 M →L[ℂ] L2 M) →ₗ[ℝ] (L2 M →L[ℂ] L2 M) :=
  ((LinearMap.mulRight ℂ (rightMul u)).comp
    (LinearMap.mulLeft ℂ (rightMul (star u)))).restrictScalars ℝ

omit [IIOneFactor M] in
theorem rightConj_apply (u : M) (S : L2 M →L[ℂ] L2 M) :
    rightConj u S = rightMul (star u) * S * rightMul u := rfl

/-- The set of averages of `Q`: the convex hull of its conjugates by unitaries. -/
noncomputable def averages (Q : L2 M →L[ℂ] L2 M) : Set (L2 M →L[ℂ] L2 M) :=
  convexHull ℝ ((fun u => rightConj u Q) '' (unitary M : Set M))

variable {Q : L2 M →L[ℂ] L2 M}

omit [IIOneFactor M] in
theorem commute_leftMul_of_mem_averages (hQ : ∀ a, Q * leftMul a = leftMul a * Q) (a : M)
    {R : L2 M →L[ℂ] L2 M} (hR : R ∈ averages Q) : R * leftMul a = leftMul a * R := by
  have hl : ∀ v, Commute (leftMul a) (rightMul v) := fun v => leftMul_comp_rightMul a v
  refine convexHull_min (t := {R | R * leftMul a = leftMul a * R}) ?_ ?_ hR
  · rintro _ ⟨u, -, rfl⟩
    exact (((hl (star u)).mul_right (Commute.symm (hQ a))).mul_right (hl u)).eq.symm
  · intro R hR S hS s t _ _ _
    show (s • R + t • S) * leftMul a = leftMul a * (s • R + t • S)
    simp [add_mul, mul_add, show R * leftMul a = leftMul a * R from hR,
      show S * leftMul a = leftMul a * S from hS]

omit [IIOneFactor M] in
theorem norm_le_of_mem_averages {R : L2 M →L[ℂ] L2 M} (hR : R ∈ averages Q) : ‖R‖ ≤ ‖Q‖ := by
  refine convexHull_min (t := Metric.closedBall 0 ‖Q‖) ?_ (convex_closedBall _ _) hR
    |> mem_closedBall_zero_iff.1
  rintro _ ⟨u, hu, rfl⟩
  refine mem_closedBall_zero_iff.2 (opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_)
  show ‖rightMul (star u) (Q (rightMul u ξ))‖ ≤ _
  rw [norm_rightMul_apply_of_unitary (Unitary.star_mem hu)]
  exact (Q.le_opNorm _).trans_eq (by rw [norm_rightMul_apply_of_unitary hu])

omit [IIOneFactor M] in
theorem inner_eq_of_mem_averages (hQ : ∀ a, Q * leftMul a = leftMul a * Q)
    {R : L2 M →L[ℂ] L2 M} (hR : R ∈ averages Q) :
    ⟪toL2 (1 : M), R (toL2 1)⟫_ℂ = ⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ := by
  refine convexHull_min
    (t := {S | ⟪toL2 (1 : M), S (toL2 1)⟫_ℂ = ⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ}) ?_ ?_ hR
  · rintro _ ⟨u, hu, rfl⟩
    show ⟪toL2 (1 : M), rightMul (star u) (Q (rightMul u (toL2 1)))⟫_ℂ = _
    rw [← adjoint_inner_left, adjoint_rightMul, star_star, rightMul_toL2, one_mul,
      ← leftMul_apply_toL2_one u, show Q (leftMul u (toL2 1)) = leftMul u (Q (toL2 1)) from
        congrArg (fun f : L2 M →L[ℂ] L2 M => f (toL2 1)) (hQ u),
      ← adjoint_inner_left,
        show adjoint (leftMul u) = leftMul (star u) from (map_star leftMul u).symm,
      leftMul_apply_toL2_one, leftMul_toL2, Unitary.star_mul_self_of_mem hu]
  · intro S hS T hT a b _ _ hab
    show ⟪toL2 (1 : M), (a • S + b • T) (toL2 1)⟫_ℂ = _
    simp only [← Complex.coe_smul, add_apply, smul_apply, inner_add_right, inner_smul_right]
    rw [show ⟪toL2 (1 : M), S (toL2 1)⟫_ℂ = _ from hS,
      show ⟪toL2 (1 : M), T (toL2 1)⟫_ℂ = _ from hT,
      ← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]

omit [IIOneFactor M] in
theorem rightConj_mem_averages {u : M} (hu : u ∈ unitary M) {S : L2 M →L[ℂ] L2 M}
    (hS : S ∈ averages Q) : rightConj u S ∈ averages Q := by
  have h : rightConj u '' averages Q ⊆ averages Q := by
    rw [averages, LinearMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u * v, mul_mem hu hv, ?_⟩
    simp [rightConj_apply, star_mul, rightMul_mul, mul_assoc]
  exact h ⟨S, hS, rfl⟩

omit [IIOneFactor M] in
/-- The closed convex set of the `R 1̂` contains a point fixed by all `ξ ↦ u ξ u⋆`. -/
theorem exists_fixed_mem_closure (hQ : ∀ a, Q * leftMul a = leftMul a * Q) :
    ∃ ξ ∈ closure ((fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) '' averages Q),
      ∀ u ∈ unitary M, leftMul u (rightMul (star u) ξ) = ξ := by
  let _ : InnerProductSpace ℝ (L2 M) := InnerProductSpace.rclikeToReal ℂ (L2 M)
  set K : Set (L2 M) := closure ((fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) '' averages Q) with hK
  have hne : K.Nonempty :=
    ⟨_, subset_closure ⟨rightConj 1 Q, subset_convexHull ℝ _ ⟨1, one_mem _, rfl⟩, rfl⟩⟩
  have hKconv : Convex ℝ K :=
    ((convex_convexHull ℝ _).is_linear_image
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩).closure
  obtain ⟨ξ, hξK, hξ⟩ := exists_norm_eq_iInf_of_complete_convex hne
    isClosed_closure.isComplete hKconv (0 : L2 M)
  simp only [zero_sub, norm_neg] at hξ
  have hmin : ∀ η ∈ K, ‖ξ‖ ≤ ‖η‖ := fun η hη => by
    rw [hξ]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨η, hη⟩ : K)
  refine ⟨ξ, hξK, fun u hu => ?_⟩
  set η := leftMul u (rightMul (star u) ξ) with hη
  have hmem : η ∈ K := by
    refine map_mem_closure (f := fun ζ : L2 M => leftMul u (rightMul (star u) ζ)) (by fun_prop)
      hξK ?_
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨rightConj u S, rightConj_mem_averages hu hS, ?_⟩
    show rightMul (star u) (S (rightMul u (toL2 1))) = leftMul u (rightMul (star u) (S (toL2 1)))
    rw [rightMul_toL2, one_mul, ← leftMul_apply_toL2_one u,
      show S (leftMul u (toL2 1)) = leftMul u (S (toL2 1)) from
        congrArg (fun f : L2 M →L[ℂ] L2 M => f (toL2 1)) (commute_leftMul_of_mem_averages hQ u hS)]
    exact (congrArg (fun f : L2 M →L[ℂ] L2 M => f (S (toL2 1)))
      (leftMul_comp_rightMul u (star u))).symm
  have heq : ‖η‖ = ‖ξ‖ := by
    rw [hη, norm_leftMul_apply_of_unitary hu, norm_rightMul_apply_of_unitary (Unitary.star_mem hu)]
  by_contra hne'
  have hmid := hmin _ (hKconv hmem hξK (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid
  have hpar := parallelogram_law_with_norm ℂ η ξ
  rw [heq] at hpar
  have hpos : 0 < ‖η - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
  nlinarith [norm_nonneg (η + ξ), norm_nonneg ξ]

/-- Averages of the conjugates of `Q` converge strongly to the scalar `⟪1̂, Q 1̂⟫`, if `Q` commutes
with left multiplication. -/
theorem exists_seq_tendsto_average (hQ : ∀ a, Q * leftMul a = leftMul a * Q) :
    ∃ R : ℕ → L2 M →L[ℂ] L2 M, (∀ n, R n ∈ averages Q) ∧
      ∀ ξ, Tendsto (fun n => R n ξ) atTop (𝓝 (⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ • ξ)) := by
  obtain ⟨ξ, hξK, hfix⟩ := exists_fixed_mem_closure hQ
  obtain ⟨η, hη, hlim⟩ := mem_closure_iff_seq_limit.1 hξK
  choose R hR hRη using hη
  have hlim1 : Tendsto (fun n => R n (toL2 1)) atTop (𝓝 ξ) := by simpa [hRη] using hlim
  have hRa : ∀ n (a : M), R n (toL2 a) = leftMul a (R n (toL2 1)) := fun n a => by
    rw [← leftMul_apply_toL2_one a]
    exact (congrArg (fun f : L2 M →L[ℂ] L2 M => f (toL2 1))
      (commute_leftMul_of_mem_averages hQ a (hR n))).trans (by simp)
  have hRnorm : ∀ n ζ, ‖R n ζ‖ ≤ ‖Q‖ * ‖ζ‖ := fun n ζ =>
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_le_of_mem_averages (hR n))
      (norm_nonneg _))
  have hb : ∀ a : M, ‖leftMul a ξ‖ ≤ ‖Q‖ * ‖toL2 a‖ := fun a => by
    refine le_of_tendsto' (((leftMul a).continuous.tendsto _).comp hlim1).norm fun n => ?_
    simp only [Function.comp_apply, ← hRa]
    exact hRnorm n _
  set t : ℂ := ⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ with ht
  have hξt : ξ = t • toL2 1 := by
    rw [eq_smul_toL2_one (norm_nonneg Q) hb hfix]
    congr 1
    refine tendsto_nhds_unique (((innerSL ℂ (toL2 (1 : M))).continuous.tendsto _).comp hlim1) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (inner_eq_of_mem_averages hQ (hR n)).symm
  refine ⟨R, hR, fun ζ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 denseRange_toL2 ζ (ε / (2 * (‖Q‖ + ‖t‖ + 1)))
    (by positivity)
  have hconv : Tendsto (fun n => R n (toL2 a)) atTop (𝓝 (t • toL2 a)) := by
    have h5 := ((leftMul a).continuous.tendsto _).comp hlim1
    rw [hξt, map_smul, leftMul_apply_toL2_one] at h5
    exact h5.congr fun n => (hRa n a).symm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hconv (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  have h1 := hN₀ n hn
  rw [dist_eq_norm] at h1
  have h2 : ‖R n (ζ - toL2 a) - t • (ζ - toL2 a)‖ ≤ (‖Q‖ + ‖t‖) * ‖ζ - toL2 a‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_mul]
    gcongr
    exact hRnorm n _
  have h3 : R n ζ - t • ζ =
      (R n (toL2 a) - t • toL2 a) + (R n (ζ - toL2 a) - t • (ζ - toL2 a)) := by
    rw [map_sub, smul_sub]; abel
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  have h4 : (‖Q‖ + ‖t‖) * ‖ζ - toL2 a‖ < ε / 2 := by
    calc _ ≤ (‖Q‖ + ‖t‖ + 1) * ‖ζ - toL2 a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖Q‖ + ‖t‖ + 1) * (ε / (2 * (‖Q‖ + ‖t‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  linarith

end FiniteVonNeumannAlgebra

end Canon
