import Canon.Other.Proofs.Subfactor.BasicConstruction
import Canon.Other.Proofs.Lemmas.Subfactor.Averaging
import Canon.Other.Proofs.Lemmas.Subfactor.Index

/-!
# The standard form of a II₁ factor and of a subfactor

On `L²(M)` left and right multiplications are each other's commutants, and the conjugation
`x̂ ↦ (x⋆)^` exchanges them. The basic construction of a subfactor is the commutant of the right
multiplications by `N`.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_leftMul_eq`, `exists_rightMul_eq`: the commutation theorem.
* `Canon.Subfactor.mem_basicConstruction_iff_commute_rightMul`.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The conjugation on the vectors of `M`, as a conjugate linear map. -/
noncomputable def starToL2 : M →ₗ⋆[ℂ] L2 M where
  toFun x := toL2 (star x)
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul]

/-- The conjugation `J` of `L²(M)` that extends `x̂ ↦ (x⋆)^`. -/
noncomputable def conjL2 : L2 M →L⋆[ℂ] L2 M :=
  starToL2.extendOfNorm (toL2 (M := M))

@[simp]
theorem conjL2_toL2 (x : M) : conjL2 (toL2 x) = toL2 (star x) :=
  LinearMap.extendOfNorm_eq denseRange_toL2
    ⟨1, fun y => by rw [one_mul]; exact (norm_toL2_star y).le⟩ x

@[simp]
theorem conjL2_conjL2 (ξ : L2 M) : conjL2 (conjL2 ξ) = ξ :=
  congrFun (denseRange_toL2.equalizer (conjL2.continuous.comp conjL2.continuous) continuous_id
    (funext fun x => by simp)) ξ

theorem inner_conjL2 (ξ η : L2 M) : ⟪conjL2 ξ, conjL2 η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  refine denseRange_toL2.induction_on₂ (p := fun ξ η => ⟪conjL2 ξ, conjL2 η⟫_ℂ = ⟪η, ξ⟫_ℂ)
    ?_ ?_ ξ η
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a b
    simp [inner_toL2, tr_mul_comm a]

theorem norm_conjL2 (ξ : L2 M) : ‖conjL2 ξ‖ = ‖ξ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_conjL2, ← norm_eq_sqrt_re_inner]

theorem conjL2_leftMul (a : M) (ξ : L2 M) :
    conjL2 (leftMul a ξ) = rightMul (star a) (conjL2 ξ) :=
  congrFun (denseRange_toL2.equalizer (conjL2.continuous.comp (leftMul a).continuous)
    ((rightMul (star a)).continuous.comp conjL2.continuous) (funext fun x => by simp)) ξ

theorem conjL2_rightMul (a : M) (ξ : L2 M) :
    conjL2 (rightMul a ξ) = leftMul (star a) (conjL2 ξ) :=
  congrFun (denseRange_toL2.equalizer (conjL2.continuous.comp (rightMul a).continuous)
    ((leftMul (star a)).continuous.comp conjL2.continuous) (funext fun x => by simp)) ξ

variable [IIOneFactor M]

theorem exists_toL2_eq_of_bounded {ξ : L2 M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b : M, ‖⟪toL2 (a * b), ξ⟫_ℂ‖ ≤ C * ‖toL2 a‖ * ‖toL2 b‖) :
    ∃ m : M, toL2 m = ξ := by
  obtain ⟨m, -, hm⟩ := (Subfactor.self M).exists_toL2_eq hC
    (by rw [Subfactor.l2Subspace_self]; trivial) fun a b => h (a : M) (b : M)
  exact ⟨m, hm⟩

/-- An operator commuting with all right multiplications is a left multiplication. -/
theorem exists_leftMul_eq {T : L2 M →L[ℂ] L2 M}
    (hT : ∀ a, T * rightMul a = rightMul a * T) : ∃ m, leftMul m = T := by
  have hTa : ∀ a, T (toL2 a) = rightMul a (T (toL2 1)) := fun a => by
    simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (hT a)
  obtain ⟨m, hm⟩ := exists_toL2_eq_of_bounded (norm_nonneg T) (ξ := T (toL2 1)) fun a b => by
    rw [← rightMul_toL2, ← adjoint_inner_right, adjoint_rightMul, ← hTa]
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖toL2 a‖ * (‖T‖ * ‖toL2 (star b)‖) := by gcongr; exact le_opNorm _ _
      _ = _ := by rw [norm_toL2_star]; ring
  refine ⟨m, ContinuousLinearMap.ext fun ξ => ?_⟩
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ξ
  simp [hTa x, ← hm]

/-- An operator commuting with all left multiplications is a right multiplication. -/
theorem exists_rightMul_eq {T : L2 M →L[ℂ] L2 M}
    (hT : ∀ a, T * leftMul a = leftMul a * T) : ∃ m, rightMul m = T := by
  have hTa : ∀ a, T (toL2 a) = leftMul a (T (toL2 1)) := fun a => by
    simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (hT a)
  obtain ⟨m, hm⟩ := exists_toL2_eq_of_bounded (norm_nonneg T) (ξ := T (toL2 1)) fun a b => by
    rw [← leftMul_toL2, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star, ← hTa]
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖toL2 b‖ * (‖T‖ * ‖toL2 (star a)‖) := by gcongr; exact le_opNorm _ _
      _ = _ := by rw [norm_toL2_star]; ring
  refine ⟨m, ContinuousLinearMap.ext fun ξ => ?_⟩
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ξ
  simp [hTa x, ← hm]

omit [IIOneFactor M] in
theorem leftMul_injective : Function.Injective (leftMul (M := M)) := fun a b h =>
  toL2_injective (by simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h)

omit [IIOneFactor M] in
theorem rightMul_injective : Function.Injective (rightMul (M := M)) := fun a b h =>
  toL2_injective (by simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h)

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Subfactor M)

theorem jonesProjection_toL2_one : N.jonesProjection (toL2 1) = toL2 1 :=
  Submodule.starProjection_eq_self_iff.2 (N.toL2_mem_l2Subspace 1)

/-- The commutant of `M` and `e` consists of the right multiplications by `N`. -/
theorem exists_rightMul_eq_of_commute {S : L2 M →L[ℂ] L2 M}
    (hS : ∀ x : M, leftMul x * S = S * leftMul x)
    (hSe : N.jonesProjection * S = S * N.jonesProjection) :
    ∃ n : N, rightMul (n : M) = S := by
  obtain ⟨m, rfl⟩ := exists_rightMul_eq fun a => (hS a).symm
  refine ⟨N.condExp m, ?_⟩
  have := congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) hSe
  simp only [mul_apply_eq_comp, jonesProjection_toL2_one] at this
  rw [rightMul_toL2, one_mul, jonesProjection_toL2] at this
  rw [toL2_injective this]

/-- The basic construction is the commutant of the right multiplications by `N`. -/
theorem mem_basicConstruction_iff_commute_rightMul {T : L2 M →L[ℂ] L2 M} :
    T ∈ N.basicConstruction ↔ ∀ n : N, T * rightMul (n : M) = rightMul (n : M) * T := by
  refine ⟨fun h => N.commute_rightMul_of_mem_basicConstruction h, fun h => ?_⟩
  rw [N.mem_basicConstruction_iff]
  intro S hS hSe
  obtain ⟨n, rfl⟩ := N.exists_rightMul_eq_of_commute hS hSe
  exact h n

/-- The centre of the basic construction consists of scalars. -/
theorem exists_eq_smul_one_of_central {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction)
    (hc : ∀ S ∈ N.basicConstruction, S * T = T * S) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨n, rfl⟩ := N.exists_rightMul_eq_of_commute
    (fun x => hc _ (N.leftMul_mem_basicConstruction x))
    (hc _ N.jonesProjection_mem_basicConstruction)
  have hn : n ∈ Set.center N := by
    rw [Semigroup.mem_center_iff]
    intro g
    have h := N.commute_rightMul_of_mem_basicConstruction hT g
    rw [← rightMul_mul, ← rightMul_mul] at h
    exact Subtype.ext (rightMul_injective h)
  rw [IIOneFactor.center_eq] at hn
  obtain ⟨c, rfl⟩ := hn
  refine ⟨c, ContinuousLinearMap.ext fun ξ => ?_⟩
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ξ
  show rightMul ((algebraMap ℂ N c : N) : M) (toL2 x) = _
  rw [rightMul_toL2, Algebra.algebraMap_eq_smul_one]
  simp

end Subfactor

end Canon
