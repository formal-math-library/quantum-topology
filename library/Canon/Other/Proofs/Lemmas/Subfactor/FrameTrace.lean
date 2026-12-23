import Canon.Other.Proofs.Lemmas.Subfactor.RightFrame
import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstruction
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The trace of the basic construction extends that of the factor

The trace of the basic construction given by a right frame agrees with the trace of `M` on left
multiplications, by averaging over unitaries, and takes the value `d⁻¹` at the Jones projection.

## Main results

* `Canon.Subfactor.RightFrame.state_leftMul`
* `Canon.Subfactor.RightFrame.state_jonesProjection`
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate

universe u

namespace Canon

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

theorem jonesProjection_eq_inclL2 (N : Subfactor M) :
    N.jonesProjection = N.inclL2 ∘L adjoint N.inclL2 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  simp [jonesProjection_toL2, adjoint_inclL2_toL2]

theorem adjoint_inclL2_comp (N : Subfactor M) :
    adjoint N.inclL2 ∘L N.inclL2 = ContinuousLinearMap.id ℂ (L2 N) := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun a => ?_)) ζ
  simp [adjoint_inclL2_toL2]

theorem rightMul_comp_inclL2 (N : Subfactor M) (a : N) :
    N.inclL2 ∘L rightMul a = rightMul (a : M) ∘L N.inclL2 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun b => ?_)) ζ
  simp

theorem rightMul_comp_adjoint_inclL2 (N : Subfactor M) (a : N) :
    adjoint N.inclL2 ∘L rightMul (a : M) = rightMul a ∘L adjoint N.inclL2 := by
  have h := congrArg adjoint (N.rightMul_comp_inclL2 (star a))
  simp only [adjoint_comp, adjoint_rightMul, star_star, StarMemClass.coe_star] at h
  exact h.symm

namespace RightFrame

variable (F : N.RightFrame)

theorem adjoint_map_comp_rightMul (i : F.ι) (a : N) :
    adjoint (F.map i) ∘L rightMul (a : M) = rightMul a ∘L adjoint (F.map i) := by
  have h := congrArg adjoint (F.comm i (star a))
  simp only [adjoint_comp, adjoint_rightMul, star_star, StarMemClass.coe_star] at h
  exact h.symm

theorem norm_adjoint_inclL2_vec (i : F.ι) :
    ‖adjoint N.inclL2 (F.vec i)‖ = ‖adjoint (F.map i) (toL2 (1 : M))‖ := by
  obtain ⟨t, ht⟩ := exists_leftMul_eq (M := N) (T := adjoint (F.map i) ∘L N.inclL2) fun a => by
    refine ContinuousLinearMap.ext fun ζ => ?_
    have h1 := congrArg (fun S : L2 N →L[ℂ] L2 M => S ζ) (N.rightMul_comp_inclL2 a)
    have h2 := congrArg (fun S : L2 M →L[ℂ] L2 N => S (N.inclL2 ζ))
      (F.adjoint_map_comp_rightMul i a)
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1, h2]
  have h1 : adjoint (F.map i) (toL2 (1 : M)) = toL2 t := by
    have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (toL2 1)) ht
    simpa using this.symm
  have h2 : adjoint N.inclL2 (F.vec i) = toL2 (star t) := by
    have h := congrArg adjoint ht
    rw [adjoint_comp, adjoint_adjoint, ← star_eq_adjoint (leftMul t), ← map_star] at h
    have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (toL2 1)) h
    simpa [vec] using this.symm
  rw [h1, h2, norm_toL2_star]

/-- The trace of the Jones projection is `d⁻¹`. -/
theorem state_jonesProjection : F.state N.jonesProjection = ((F.dim⁻¹ : ℝ) : ℂ) := by
  have h := N.isStarProjection_jonesProjection
  rw [show N.jonesProjection = star N.jonesProjection * N.jonesProjection by
    rw [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq], F.state_star_mul_self]
  congr 1
  rw [show (∑' i, ‖N.jonesProjection (F.vec i)‖ ^ 2) = 1 from ?_, mul_one]
  have hn : ∀ i, ‖N.jonesProjection (F.vec i)‖ = ‖adjoint (F.map i) (toL2 (1 : M))‖ := fun i => by
    rw [jonesProjection_eq_inclL2, ContinuousLinearMap.comp_apply, norm_inclL2,
      F.norm_adjoint_inclL2_vec]
  simp only [hn]
  rw [(Intertwiner.hasSum_sq_norm_self F.map _ (F.hasSum (toL2 (1 : M)))).tsum_eq, norm_toL2_sq]
  simp [tr_one]

theorem summable_inner_conjL2 (R : L2 M →L[ℂ] L2 M) :
    Summable fun i => ⟪R (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ := by
  refine Summable.of_norm_bounded (g := fun i => ‖R‖ * ‖F.vec i‖ ^ 2)
    (F.summable.mul_left _) fun i => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖R‖ * ‖conjL2 (F.vec i)‖ * ‖conjL2 (F.vec i)‖ := by gcongr; exact le_opNorm _ _
    _ = _ := by rw [norm_conjL2]; ring

/-- The trace of the basic construction agrees with that of `M`. -/
theorem state_leftMul (x : M) : F.state (leftMul x) = tr x := by
  have hflip : ∀ y : M, F.state (leftMul y) =
      (F.dim : ℂ)⁻¹ *
        ∑' i, ⟪rightMul (star y) (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ := fun y => by
    show (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, leftMul y (F.vec i)⟫_ℂ = _
    congr 1
    refine tsum_congr fun i => ?_
    rw [← conjL2_leftMul, inner_conjL2]
  set Q : L2 M →L[ℂ] L2 M := rightMul (star x)
  have hQ : ∀ a, Q * leftMul a = leftMul a * Q := fun a => (leftMul_comp_rightMul a _).symm
  have havg : averages Q ⊆ {R | ∑' i, ⟪R (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ =
      F.dim * F.state (leftMul x)} := by
    refine convexHull_min ?_ fun R hR S hS s t hs ht hst => ?_
    · rintro _ ⟨u, hu, rfl⟩
      show ∑' i, ⟪rightConj u Q (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ = _
      have h1 : rightConj u Q = rightMul (star (u * x * star u)) := by
        simp [rightConj_apply, Q, rightMul_mul, mul_assoc]
      have h2 : F.state (leftMul (u * x * star u)) = F.state (leftMul x) := by
        rw [map_mul, F.state_mul_comm (N.leftMul_mem_basicConstruction _)
          (N.leftMul_mem_basicConstruction _), ← map_mul, ← mul_assoc,
          Unitary.star_mul_self_of_mem hu, one_mul]
      rw [h1, ← h2, hflip, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast F.dim_pos.ne'), one_mul]
    · show ∑' i, ⟪(s • R + t • S) (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ = _
      simp only [← Complex.coe_smul, add_apply, smul_apply, inner_add_left, inner_smul_left,
        Complex.conj_ofReal]
      rw [((F.summable_inner_conjL2 R).mul_left _).tsum_add
        ((F.summable_inner_conjL2 S).mul_left _), tsum_mul_left, tsum_mul_left,
        show ∑' i, ⟪R (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ = _ from hR,
        show ∑' i, ⟪S (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ = _ from hS,
        ← add_mul, ← Complex.ofReal_add, hst, Complex.ofReal_one, one_mul]
  obtain ⟨R, hR, hlim⟩ := exists_seq_tendsto_average hQ
  set t : ℂ := ⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ
  have ht : t = conj (tr x) := by
    simp only [t, Q, rightMul_toL2, inner_toL2, star_one, one_mul, tr_star]
  have hT := tendsto_tsum_of_dominated_convergence
    (F.summable.mul_left ‖Q‖) (f := fun n i => ⟪R n (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ)
    (g := fun i => ⟪t • conjL2 (F.vec i), conjL2 (F.vec i)⟫_ℂ) (𝓕 := atTop)
    (fun i => (hlim _).inner tendsto_const_nhds) (Eventually.of_forall fun n i => by
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖Q‖ * ‖conjL2 (F.vec i)‖ * ‖conjL2 (F.vec i)‖ := by
            gcongr
            exact (R n).le_of_opNorm_le (norm_le_of_mem_averages (hR n)) _
        _ = _ := by rw [norm_conjL2]; simp only [vec]; ring)
  have hconst : Tendsto (fun n => ∑' i, ⟪R n (conjL2 (F.vec i)), conjL2 (F.vec i)⟫_ℂ) atTop
      (𝓝 (F.dim * F.state (leftMul x))) :=
    tendsto_const_nhds.congr fun n => (havg (hR n)).symm
  have h := tendsto_nhds_unique hconst hT
  simp only [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_conjL2, tsum_mul_left,
    Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_tsum, ht,
    RCLike.conj_conj] at h
  rw [show (∑' i, ‖F.vec i‖ ^ 2 : ℝ) = F.dim from rfl] at h
  rw [mul_comm (tr x)] at h
  exact mul_left_cancel₀ (by exact_mod_cast F.dim_pos.ne') h

end RightFrame

end Subfactor

end Canon
