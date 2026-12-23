import Canon.Other.Proofs.Lemmas.Subfactor.Multiplicative

/-!
# The index read off from a projection with scalar expectation

If a projection `e` of `M` has `tr (y e) = τ tr y` for all `y` in `N` and `M e` lies in the closure
of `N e` for the norm of the trace, then `[M : N] = τ⁻¹`.

## Main results

* `Canon.Subfactor.index_eq_inv_of_projection`
-/

open ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexOrder

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
variable {N : Subfactor M} {e : M} {τ : ℝ}

theorem re_tr_projection (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M)) :
    (tr e).re = τ := by
  have h := hexp 1
  rw [OneMemClass.coe_one, one_mul, tr_one, mul_one] at h
  rw [h, Complex.ofReal_re]

theorem norm_sq_toL2_mul_projection (hstar : star e = e) (hsq : e * e = e)
    (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M)) (a : N) :
    ‖toL2 ((a : M) * e)‖ ^ 2 = τ * ‖toL2 a‖ ^ 2 := by
  have h := hexp (star a * a)
  rw [MulMemClass.coe_mul, StarMemClass.coe_star] at h
  have e1 : tr (star ((a : M) * e) * ((a : M) * e)) = tr (star (a : M) * (a : M) * e) := by
    rw [star_mul, hstar, mul_assoc, tr_mul_comm, mul_assoc, mul_assoc, hsq, ← mul_assoc]
  rw [norm_toL2_sq, e1, h, Complex.re_ofReal_mul, ← norm_toL2_sq, norm_toL2_coe]

/-- The isometry `n̂ ↦ τ^{-1/2} (n e)^` of `L²(N)` into `L²(M)`. -/
noncomputable def projectionEmbedding (N : Subfactor M) (e : M) (τ : ℝ) : L2 N →L[ℂ] L2 M :=
  ((Real.sqrt τ⁻¹ : ℝ) : ℂ) • N.vectorMap e

theorem projectionEmbedding_toL2 (a : N) :
    projectionEmbedding N e τ (toL2 a) = ((Real.sqrt τ⁻¹ : ℝ) : ℂ) • toL2 ((a : M) * e) :=
  congrArg (((Real.sqrt τ⁻¹ : ℝ) : ℂ) • ·) (N.vectorMap_toL2 e a)

theorem norm_projectionEmbedding (hτ : 0 < τ) (hstar : star e = e) (hsq : e * e = e)
    (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M)) (ξ : L2 N) :
    ‖projectionEmbedding N e τ ξ‖ = ‖ξ‖ := by
  refine congrFun (denseRange_toL2.equalizer (g := fun ξ => ‖projectionEmbedding N e τ ξ‖)
    (h := fun ξ : L2 N => ‖ξ‖) (by fun_prop) (by fun_prop) (funext fun a => ?_)) ξ
  show ‖projectionEmbedding N e τ (toL2 a)‖ = ‖toL2 a‖
  rw [projectionEmbedding_toL2, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← sq_eq_sq₀ (by positivity) (norm_nonneg _),
    mul_pow, Real.sq_sqrt (inv_pos.2 hτ).le, norm_sq_toL2_mul_projection hstar hsq hexp,
    ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

theorem projectionEmbedding_comp_leftMul (a : N) :
    projectionEmbedding N e τ ∘L leftMul a = N.leftAction a ∘L projectionEmbedding N e τ := by
  rw [projectionEmbedding, smul_comp, comp_smul, vectorMap_comp_leftMul]

theorem norm_adjoint_projectionEmbedding (hτ : 0 < τ) (hstar : star e = e) (hsq : e * e = e)
    (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M))
    (hspan : ∀ x : M, toL2 (x * e) ∈ closure (Set.range fun a : N => toL2 ((a : M) * e)))
    (η : L2 M) :
    ‖adjoint (projectionEmbedding N e τ) η‖ = ‖rightMul e η‖ := by
  have hnorm := norm_projectionEmbedding hτ hstar hsq hexp
  set W := projectionEmbedding N e τ with hW
  have hclosed : IsClosed (Set.range W) :=
    (AddMonoidHomClass.isometry_of_norm W hnorm).isClosedEmbedding.isClosed_range
  have hsub : closure (Set.range fun a : N => toL2 ((a : M) * e)) ⊆ Set.range W := by
    refine closure_minimal ?_ hclosed
    rintro _ ⟨a, rfl⟩
    refine ⟨((Real.sqrt τ⁻¹ : ℝ) : ℂ)⁻¹ • toL2 a, ?_⟩
    rw [map_smul, hW, projectionEmbedding_toL2, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (inv_pos.2 hτ)).ne'), one_smul]
  obtain ⟨ξ, hξ⟩ : rightMul e η ∈ Set.range W := by
    refine closure_minimal ?_ (hclosed.preimage (rightMul e).continuous) (denseRange_toL2 η)
    rintro _ ⟨x, rfl⟩
    show rightMul e (toL2 x) ∈ Set.range W
    rw [rightMul_toL2]
    exact hsub (hspan x)
  have hRW : rightMul e ∘L W = W := by
    refine ContinuousLinearMap.ext fun ζ => ?_
    refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun a => ?_)) ζ
    show rightMul e (W (toL2 a)) = W (toL2 a)
    rw [hW, projectionEmbedding_toL2, map_smul, rightMul_toL2, mul_assoc, hsq]
  have hWW : adjoint W ∘L W = 1 := (norm_map_iff_adjoint_comp_self W).1 hnorm
  have h1 : adjoint W η = adjoint W (rightMul e η) := by
    have h := congrArg adjoint hRW
    rw [adjoint_comp, adjoint_rightMul, hstar] at h
    exact (congrArg (fun T : L2 M →L[ℂ] L2 N => T η) h).symm
  rw [h1, ← hξ, show adjoint W (W ξ) = ξ from congrArg (fun T : L2 N →L[ℂ] L2 N => T ξ) hWW, hnorm]

theorem tsum_sq_norm_adjoint_projectionEmbedding (hτ : 0 < τ) (hstar : star e = e)
    (hsq : e * e = e) (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M))
    {ι : Type*} {L : ι → L2 N →L[ℂ] L2 M} (hL : IsModuleBasis N.leftAction L) :
    ∑' i, ENNReal.ofReal (‖adjoint (projectionEmbedding N e τ) (L i (toL2 1))‖ ^ 2) = 1 := by
  have key : ∀ i, ‖adjoint (projectionEmbedding N e τ) (L i (toL2 1))‖ =
      ‖adjoint (L i) (projectionEmbedding N e τ (toL2 1))‖ := fun i => by
    have hWstar : ∀ a : N, leftMul a ∘L adjoint (projectionEmbedding N e τ) =
        adjoint (projectionEmbedding N e τ) ∘L N.leftAction a := fun a => by
      have h := congrArg adjoint (projectionEmbedding_comp_leftMul (e := e) (τ := τ) (star a))
      rwa [adjoint_comp, adjoint_comp, leftMul_star, adjoint_adjoint,
        show N.leftAction (star a) = adjoint (N.leftAction a) from map_star _ a,
        adjoint_adjoint] at h
    refine (norm_adjoint_apply_one (T := adjoint (projectionEmbedding N e τ) ∘L L i)
      fun a => ?_).symm.trans ?_
    · show (adjoint (projectionEmbedding N e τ) ∘L L i) ∘L leftMul a =
        leftMul a ∘L (adjoint (projectionEmbedding N e τ) ∘L L i)
      rw [comp_assoc, hL.1 i a, ← comp_assoc, ← hWstar, comp_assoc]
    · rw [adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_apply]
  simp only [key]
  rw [Intertwiner.tsum_ofReal_sq_norm _ _ (hL.2 _),
    norm_projectionEmbedding hτ hstar hsq hexp, norm_toL2_sq, star_one, one_mul, tr_one]
  simp

/-- A projection with scalar expectation whose left ideal is exhausted by the subfactor computes
the index. -/
theorem index_eq_inv_of_projection (hτ : 0 < τ) (hstar : star e = e) (hsq : e * e = e)
    (hexp : ∀ y : N, tr ((y : M) * e) = (τ : ℂ) * tr (y : M))
    (hspan : ∀ x : M, toL2 (x * e) ∈ closure (Set.range fun a : N => toL2 ((a : M) * e))) :
    N.index = ENNReal.ofReal τ⁻¹ := by
  obtain ⟨s, hs⟩ := N.exists_isModuleBasis
  have hone := tsum_sq_norm_adjoint_projectionEmbedding hτ hstar hsq hexp hs
  simp only [norm_adjoint_projectionEmbedding hτ hstar hsq hexp hspan] at hone
  have hscale := tsum_sq_norm_comp_basis hs (rightMul e) fun a => by
    rw [adjoint_rightMul, hstar]
    exact (Commute.mul_left (leftMul_comp_rightMul a e).symm (leftMul_comp_rightMul a e).symm).eq
  rw [hone, rightMul_toL2, one_mul, norm_toL2_sq, hstar, hsq, re_tr_projection hexp] at hscale
  rw [ENNReal.ofReal_inv_of_pos hτ]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hscale.symm)

end Canon.Subfactor
