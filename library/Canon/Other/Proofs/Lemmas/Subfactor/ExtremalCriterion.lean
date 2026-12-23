import Canon.Other.Proofs.Lemmas.Subfactor.BasisTransfer
import Canon.Other.Proofs.Lemmas.Subfactor.BasisExistence
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantTraceUniqueness

/-!
# Extremality read off from a basis

The trace of the commutant of `N` at an element `x` of `N′ ∩ M` is `[M : N]⁻¹ ∑ tr (b x b⋆)` for
every basis `B`, as right multiplication by `x` is the element `∑ b x e b⋆` of the basic
construction. So a subfactor with `∑ tr (b x b⋆) = [M : N] tr x` on `N′ ∩ M` is extremal.

## Main results

* `Canon.Subfactor.isExtremal_of_sum_tr_eq`
-/

noncomputable section

open scoped ComplexConjugate ComplexOrder

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {B : Finset M}

/-- The trace of `N′` at an element of `N′ ∩ M` is the normalised weight of a basis. -/
theorem apply_leftMul_eq_sum_tr (hB : N.IsPimsnerPopaBasis B) {τ : N.commutantL2 →ₗ[ℂ] ℂ}
    (h1 : τ 1 = 1) (hcomm : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a, 0 ≤ τ (star a * a))
    {x : M} (hx : x ∈ N.relativeCommutant) :
    τ ⟨leftMul x, leftMul_mem_commutantL2 hx⟩ =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * ∑ b ∈ B, tr (b * x * star b) := by
  obtain ⟨F, hF⟩ := N.exists_rightFrame hB.hasFiniteIndex
  have hd : N.index.toReal = F.dim := by
    rw [← hF]
    exact ENNReal.toReal_ofReal F.dim_pos.le
  have hc : ∀ a : N, (a : M) * star x = star x * (a : M) := fun a => by
    rw [relativeCommutant, StarSubalgebra.mem_centralizer_iff] at hx
    simpa using (congrArg star (hx (star (a : M)) (star_mem a.2)).1).symm
  obtain ⟨z, hz, hze, -, htr, -⟩ := F.isBasicConstruction.exists_transfer F.tr_mul_proj hB hc 1
  have hzR : (z : L2 M →L[ℂ] L2 M) = rightMul (star x) := by
    refine ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun a => ?_)) ξ
    have h1 : (z : L2 M →L[ℂ] L2 M) (toL2 1) = toL2 (star x) := by
      have h := congrArg (fun w : F.Carrier => (w : L2 M →L[ℂ] L2 M) (toL2 1)) hze
      simp only [MulMemClass.coe_mul, mul_apply_eq_comp] at h
      change (z : L2 M →L[ℂ] L2 M) (N.jonesProjection (toL2 1)) =
        leftMul (star x) (N.jonesProjection (toL2 1)) at h
      rw [jonesProjection_toL2_one, leftMul_toL2, mul_one] at h
      exact h
    have h2 := congrArg (fun w : F.Carrier => (w : L2 M →L[ℂ] L2 M) (toL2 1)) (hz a)
    simp only [MulMemClass.coe_mul, mul_apply_eq_comp] at h2
    change leftMul a ((z : L2 M →L[ℂ] L2 M) (toL2 1)) =
      (z : L2 M →L[ℂ] L2 M) (leftMul a (toL2 1)) at h2
    rw [h1, leftMul_toL2, leftMul_toL2, mul_one] at h2
    simp only [Function.comp_apply, rightMul_toL2]
    exact h2.symm
  rw [N.apply_eq_conj_state F h1 hcomm hpos]
  show conj (F.state (conjOp (leftMul x))) = _
  rw [conjOp_leftMul, ← hzR, ← F.tr_eq, htr, map_mul, Complex.conj_ofReal, hd, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [← tr_star, star_mul, star_mul, star_star, star_star, mul_assoc]

/-- A subfactor with `∑ tr (b x b⋆) = [M : N] tr x` on the relative commutant is extremal. -/
theorem isExtremal_of_sum_tr_eq (hB : N.IsPimsnerPopaBasis B)
    (h : ∀ x ∈ N.relativeCommutant,
      ∑ b ∈ B, tr (b * x * star b) = (N.index.toReal : ℂ) * tr x) : N.IsExtremal := by
  obtain ⟨τ, h1, hcomm, hpos⟩ := N.exists_trace_commutantL2 hB.hasFiniteIndex
  refine ⟨τ, h1, hcomm, hpos, fun x hx => ?_⟩
  have hI : N.index.toReal ≠ 0 := (lt_of_lt_of_le one_pos
    (by simpa using ENNReal.toReal_mono hB.hasFiniteIndex N.one_le_index)).ne'
  rw [apply_leftMul_eq_sum_tr hB h1 hcomm hpos hx, h x hx, ← mul_assoc, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hI), one_mul]

end Canon.Subfactor

end
