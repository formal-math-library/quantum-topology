import Canon.Other.Proofs.Subfactor.FiniteVonNeumann
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# The Hilbert space of the trace

For a finite von Neumann algebra `M` the Hilbert space `L²(M)` is the completion of `M` for the
inner product `⟪a, b⟫ = tr(a⋆b)`. It is Mathlib's GNS space of the trace, and `M` acts on it by
left and by right multiplication.

## Main definitions

* `Canon.FiniteVonNeumannAlgebra.L2 M`: the space `L²(M)`.
* `Canon.FiniteVonNeumannAlgebra.toL2`: the canonical map `M → L²(M)`.
* `Canon.FiniteVonNeumannAlgebra.leftMul`: the standard representation of `M`.
* `Canon.FiniteVonNeumannAlgebra.rightMul`: right multiplication by elements of `M`.
-/

open scoped ComplexOrder InnerProductSpace ComplexConjugate
open UniformSpace

universe u

namespace Canon.FiniteVonNeumannAlgebra

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

theorem trace_nonneg {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] {a : M}
    (ha : 0 ≤ a) :
    0 ≤ tr a := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨s, rfl⟩ := hy; exact tr_star_mul_self_nonneg s
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_nonneg hy hz

/-- The trace as a positive linear functional, for the spectral order of the C⋆-algebra. -/
noncomputable def tracePos : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ tr fun _ h => trace_nonneg h

@[simp]
theorem tracePos_apply (a : M) : tracePos M a = tr a := rfl

/-- The Hilbert space `L²(M)` of a finite von Neumann algebra: the completion of `M` for the inner
product `⟪a, b⟫ = tr(a⋆b)`, that is, the GNS space of the trace.

-/
def L2 : Type u :=
  (tracePos M).GNS

noncomputable instance : NormedAddCommGroup (L2 M) :=
  inferInstanceAs (NormedAddCommGroup (tracePos M).GNS)

noncomputable instance : InnerProductSpace ℂ (L2 M) :=
  inferInstanceAs (InnerProductSpace ℂ (tracePos M).GNS)

instance : CompleteSpace (L2 M) :=
  inferInstanceAs (CompleteSpace (tracePos M).GNS)

variable {M}

/-- The canonical map `a ↦ â` from a finite von Neumann algebra to `L²(M)`. -/
noncomputable def toL2 : M →ₗ[ℂ] L2 M where
  toFun a := ((tracePos M).toPreGNS a : (tracePos M).GNS)
  map_add' a b := by simp [Completion.coe_add]; rfl
  map_smul' c a := by simp [Completion.coe_smul]; rfl

theorem inner_toL2 (a b : M) : ⟪toL2 a, toL2 b⟫_ℂ = tr (star a * b) :=
  Completion.inner_coe _ _

theorem tr_star (a : M) : tr (star a) = conj (tr a) := by
  have h := inner_conj_symm (𝕜 := ℂ) (toL2 (star a)) (toL2 1)
  simp only [inner_toL2, star_star, star_one, one_mul, mul_one] at h
  rw [← h, RingHomCompTriple.comp_apply]
  simp

theorem denseRange_toL2 : DenseRange (toL2 (M := M)) :=
  Completion.denseRange_coe.comp (tracePos M).toPreGNS.surjective.denseRange
    (Completion.continuous_coe _)

theorem norm_toL2 (a : M) : ‖toL2 a‖ = twoNorm a := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_toL2]
  rfl

theorem norm_toL2_sq (a : M) : ‖toL2 a‖ ^ 2 = (tr (star a * a)).re := by
  rw [norm_toL2, twoNorm, Real.sq_sqrt (tr_star_mul_self_re_nonneg a)]

theorem toL2_injective : Function.Injective (toL2 (M := M)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
  rw [← norm_toL2_sq, ha, norm_zero]
  simp

/-- The standard representation of a finite von Neumann algebra on `L²(M)`, by left
multiplication. -/
noncomputable def leftMul : M →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M) :=
  (tracePos M).gnsStarAlgHom

@[simp]
theorem leftMul_toL2 (a b : M) : leftMul a (toL2 b) = toL2 (a * b) :=
  (tracePos M).gnsNonUnitalStarAlgHom_apply_coe

theorem norm_toL2_mul_le (a b : M) : ‖toL2 (a * b)‖ ≤ ‖a‖ * ‖toL2 b‖ := by
  rw [← leftMul_toL2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le leftMul a) (norm_nonneg _))

theorem norm_toL2_star (a : M) : ‖toL2 (star a)‖ = ‖toL2 a‖ := by
  simp [norm_toL2, twoNorm, tr_mul_comm a]

theorem norm_toL2_mul_le' (a b : M) : ‖toL2 (a * b)‖ ≤ ‖toL2 a‖ * ‖b‖ := by
  rw [← norm_toL2_star, star_mul, ← norm_toL2_star a, ← norm_star b, mul_comm]
  exact norm_toL2_mul_le _ _

/-- Right multiplication by an element of `M` on the pre-Hilbert space of the trace. -/
noncomputable def preRightMul (b : M) : (tracePos M).PreGNS →L[ℂ] (tracePos M).PreGNS :=
  ((tracePos M).toPreGNS.toLinearMap ∘ₗ (LinearMap.mul ℂ M).flip b ∘ₗ
    (tracePos M).ofPreGNS.toLinearMap).mkContinuous ‖b‖ fun x => by
    have := norm_toL2_mul_le' ((tracePos M).ofPreGNS x) b
    rw [mul_comm ‖b‖]
    exact ((Completion.norm_coe _).symm.trans_le this).trans
      (mul_le_mul_of_nonneg_right (Completion.norm_coe _).le (norm_nonneg _))

/-- Right multiplication by an element of `M`, as a bounded operator on `L²(M)`: it is the operator
`J b⋆ J` for the conjugation `J â = (a⋆)^`.

-/
noncomputable def rightMul (b : M) : L2 M →L[ℂ] L2 M :=
  (preRightMul b).completion

@[simp]
theorem rightMul_toL2 (a b : M) : rightMul b (toL2 a) = toL2 (a * b) :=
  (preRightMul b).completion_apply_coe _

theorem leftMul_comp_rightMul (a b : M) :
    leftMul a * rightMul b = rightMul b * leftMul a := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ξ
  simp [mul_assoc]

end Canon.FiniteVonNeumannAlgebra
