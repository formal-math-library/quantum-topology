import Canon.Other.Proofs.Lemmas.Subfactor.FrameTrace
import Canon.Other.Proofs.Subfactor.Extremal

/-!
# The trace of the commutant of a subfactor

Conjugating by `J` exchanges the commutant `N′` on `L²(M)` and the basic construction. So for
finite index `N′` has a normalised, positive, tracial functional, and an irreducible subfactor of
finite index is extremal.

## Main results

* `Canon.Subfactor.exists_trace_commutantL2`
* `Canon.Subfactor.isExtremal_of_irreducible`
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The operator `J T J`. -/
noncomputable def conjOp (T : L2 M →L[ℂ] L2 M) : L2 M →L[ℂ] L2 M :=
  conjL2.comp (T.comp conjL2)

@[simp]
theorem conjOp_apply (T : L2 M →L[ℂ] L2 M) (ξ : L2 M) :
    conjOp T ξ = conjL2 (T (conjL2 ξ)) := rfl

theorem conjOp_mul (S T : L2 M →L[ℂ] L2 M) : conjOp (S * T) = conjOp S * conjOp T :=
  ContinuousLinearMap.ext fun ξ => by simp

theorem conjOp_add (S T : L2 M →L[ℂ] L2 M) : conjOp (S + T) = conjOp S + conjOp T :=
  ContinuousLinearMap.ext fun ξ => by simp

theorem conjOp_smul (c : ℂ) (T : L2 M →L[ℂ] L2 M) : conjOp (c • T) = conj c • conjOp T :=
  ContinuousLinearMap.ext fun ξ => by simp

@[simp]
theorem conjOp_one : conjOp (1 : L2 M →L[ℂ] L2 M) = 1 :=
  ContinuousLinearMap.ext fun ξ => by simp

theorem conjOp_star (T : L2 M →L[ℂ] L2 M) : conjOp (star T) = star (conjOp T) := by
  refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun ζ => ?_
  rw [star_eq_adjoint (conjOp T), adjoint_inner_right, conjOp_apply, conjOp_apply]
  conv_lhs => rw [← conjL2_conjL2 ζ, inner_conjL2, star_eq_adjoint, adjoint_inner_left]
  conv_rhs => rw [← conjL2_conjL2 ξ, inner_conjL2]

theorem conjOp_leftMul (a : M) : conjOp (leftMul a) = rightMul (star a) :=
  ContinuousLinearMap.ext fun ξ => by simp [conjL2_leftMul]

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Subfactor M)

theorem commute_leftMul_of_mem_commutantL2 {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.commutantL2)
    (a : N) : T * leftMul (a : M) = leftMul (a : M) * T :=
  (((StarSubalgebra.mem_centralizer_iff ℂ).1 hT _ ⟨(a : M), a.2, rfl⟩).1).symm

theorem mem_commutantL2_of_commute {T : L2 M →L[ℂ] L2 M}
    (h : ∀ a : N, T * leftMul (a : M) = leftMul (a : M) * T) : T ∈ N.commutantL2 := by
  rw [commutantL2, StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(h ⟨a, ha⟩).symm, ?_⟩
  rw [← map_star]
  exact (h ⟨star a, star_mem ha⟩).symm

/-- `J N′ J` is contained in the basic construction. -/
theorem conjOp_mem_basicConstruction {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.commutantL2) :
    conjOp T ∈ N.basicConstruction := by
  refine N.mem_basicConstruction_iff_commute_rightMul.2 fun n => ?_
  have h := congrArg conjOp (N.commute_leftMul_of_mem_commutantL2 hT (star n))
  rw [conjOp_mul, conjOp_mul, conjOp_leftMul, StarMemClass.coe_star, star_star] at h
  exact h

/-- For finite index `N′` has a normalised, positive, tracial functional. -/
theorem exists_trace_commutantL2 (hN : N.HasFiniteIndex) :
    ∃ τ : N.commutantL2 →ₗ[ℂ] ℂ, τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧
      ∀ a, 0 ≤ τ (star a * a) := by
  obtain ⟨F, -⟩ := N.exists_rightFrame hN
  refine ⟨{ toFun := fun T => conj (F.state (conjOp (T : L2 M →L[ℂ] L2 M)))
            map_add' := fun S T => by simp [conjOp_add]
            map_smul' := fun c T => by simp [conjOp_smul] }, ?_, fun S T => ?_, fun S => ?_⟩
  · show conj (F.state (conjOp (1 : L2 M →L[ℂ] L2 M))) = 1
    rw [conjOp_one, F.state_one, map_one]
  · show conj (F.state (conjOp ((S : L2 M →L[ℂ] L2 M) * T))) =
      conj (F.state (conjOp ((T : L2 M →L[ℂ] L2 M) * S)))
    rw [conjOp_mul, conjOp_mul, F.state_mul_comm (N.conjOp_mem_basicConstruction S.2)
      (N.conjOp_mem_basicConstruction T.2)]
  · show 0 ≤ conj (F.state (conjOp (star (S : L2 M →L[ℂ] L2 M) * S)))
    rw [conjOp_mul, conjOp_star, F.state_star_mul_self, Complex.conj_ofReal, Complex.zero_le_real]
    exact mul_nonneg (inv_nonneg.2 F.dim_pos.le) (tsum_nonneg fun _ => sq_nonneg _)

/-- An irreducible subfactor of finite index is extremal. -/
theorem isExtremal_of_irreducible (hN : N.HasFiniteIndex)
    (hirr : ∀ x ∈ N.relativeCommutant, ∃ c : ℂ, c • (1 : M) = x) : N.IsExtremal := by
  obtain ⟨τ, h1, hcomm, hpos⟩ := N.exists_trace_commutantL2 hN
  refine ⟨τ, h1, hcomm, hpos, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := hirr x hx
  rw [map_smul tr, tr_one, show (⟨leftMul (c • (1 : M)), leftMul_mem_commutantL2 hx⟩ :
      N.commutantL2) = c • 1 from Subtype.ext (by simp), map_smul, h1]

end Subfactor

end Canon
