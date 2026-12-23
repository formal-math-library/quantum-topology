/-
Tests for the Moore–Penrose inverse.
-/
import Canon.Lemmas.Links2.LinearAlgebra.MoorePenrose
import Canon.Published2.LinearAlgebra.MoorePenrose
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Tests for Moore–Penrose inverses

* The value `B y` is the vector of smallest norm among those for which `A x` is as close to `y` as
  possible.
* A map has a Moore–Penrose inverse exactly when its range is closed, and there is only one.
* For an injective map on a finite-dimensional space it is `(A* A)⁻¹ A*`, and for an invertible map
  it is the inverse.
* For linear maps given by matrices, the definition is that of Penrose.
* The Moore–Penrose inverse of the multiplication by a number `a` is the multiplication by `a⁻¹`, or
  `0` if `a = 0`.
* The inclusion of the first axis in the plane and the first coordinate are Moore–Penrose inverses
  of each other. No other left inverse of the inclusion and no other right inverse of the coordinate
  is one.
-/

namespace Published2.LinearAlgebra.MoorePenroseSanity

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {A : E →L[𝕜] F} {B C : F →L[𝕜] E}

/-- The Moore–Penrose inverse of `A` sends `y` to the vector of smallest norm among those for which
`A x` is as close to `y` as possible. -/
theorem isMoorePenroseInverse_iff_norm :
    IsMoorePenroseInverse A B ↔ ∀ y x, ‖y - A (B y)‖ ≤ ‖y - A x‖ ∧
      (‖y - A x‖ = ‖y - A (B y)‖ → ‖B y‖ ≤ ‖x‖) := by
  rw [isMoorePenroseInverse_iff]
  constructor
  · intro h y x
    have h1 : ‖y - A x‖ * ‖y - A x‖ =
        ‖y - A (B y)‖ * ‖y - A (B y)‖ + ‖A (B y - x)‖ * ‖A (B y - x)‖ := by
      rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜), map_sub,
        sub_add_sub_cancel]
      rw [← inner_conj_symm, (h y).2, map_zero]
    refine ⟨?_, fun h2 => ?_⟩
    · nlinarith [norm_nonneg (y - A x), norm_nonneg (y - A (B y)), norm_nonneg (A (B y - x))]
    · rw [h2, left_eq_add, mul_self_eq_zero, norm_eq_zero] at h1
      have h3 : ‖x‖ * ‖x‖ = ‖B y‖ * ‖B y‖ + ‖x - B y‖ * ‖x - B y‖ := by
        rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜), add_sub_cancel]
        rw [← inner_conj_symm, ← neg_sub, inner_neg_left, (h y).1 _ h1, neg_zero, map_zero]
      nlinarith [norm_nonneg x, norm_nonneg (B y), norm_nonneg (x - B y)]
  · intro h y
    constructor
    · intro x hx
      have h1 : ‖B y - 0‖ = ⨅ w : A.ker, ‖B y - w‖ := by
        refine le_antisymm (le_ciInf fun w => ?_) (ciInf_le ⟨0, ?_⟩ (0 : A.ker))
        · rw [sub_zero]
          refine (h y _).2 ?_
          rw [map_sub, show A w = 0 from w.2, sub_zero]
        · rintro _ ⟨w, rfl⟩
          exact norm_nonneg _
      have h2 := (A.ker.norm_eq_iInf_iff_inner_eq_zero A.ker.zero_mem).1 h1 x hx
      rw [sub_zero] at h2
      rw [← inner_conj_symm, h2, map_zero]
    · intro x
      have h1 : ‖y - A (B y)‖ = ⨅ w : A.range, ‖y - w‖ := by
        refine le_antisymm (le_ciInf ?_) (ciInf_le ⟨0, ?_⟩ (⟨A (B y), B y, rfl⟩ : A.range))
        · rintro ⟨_, x, rfl⟩
          exact (h y x).1
        · rintro _ ⟨w, rfl⟩
          exact norm_nonneg _
      have h2 := (A.range.norm_eq_iInf_iff_inner_eq_zero ⟨B y, rfl⟩).1 h1 (A x) ⟨x, rfl⟩
      rw [← inner_conj_symm]
      exact (congrArg (starRingEnd 𝕜) h2).trans (map_zero _)

/-- There is at most one Moore–Penrose inverse. -/
theorem isMoorePenroseInverse_unique (hB : IsMoorePenroseInverse A B)
    (hC : IsMoorePenroseInverse A C) : B = C :=
  hB.unique hC

/-- A continuous linear map has a Moore–Penrose inverse exactly when its range is closed. -/
theorem exists_iff_isClosed_range :
    (∃ B, IsMoorePenroseInverse A B) ↔ IsClosed (A.range : Set F) :=
  exists_isMoorePenroseInverse_iff

/-- The Moore–Penrose inverse of an injective map on a finite-dimensional space is `(A* A)⁻¹ A*`. -/
theorem isMoorePenroseInverse_iff_of_injective [FiniteDimensional 𝕜 E]
    (hA : Function.Injective A) :
    IsMoorePenroseInverse A B ↔ B = (adjoint A ∘L A).inverse ∘L adjoint A := by
  have h := isMoorePenroseInverse_of_injective hA
  exact ⟨fun hB => hB.unique h, fun e => e ▸ h⟩

/-- The Moore–Penrose inverse of an invertible map is its inverse. -/
theorem isMoorePenroseInverse_equiv_iff (e : E ≃L[𝕜] F) :
    IsMoorePenroseInverse (e : E →L[𝕜] F) B ↔ B = e.symm := by
  have h : IsMoorePenroseInverse (e : E →L[𝕜] F) (e.symm : F →L[𝕜] E) := by
    refine isMoorePenroseInverse_iff.2 fun y => ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [show x = 0 from e.map_eq_zero_iff.1 hx, inner_zero_left]
    · simp
  exact ⟨fun hB => hB.unique h, fun e => e ▸ h⟩

/-- For matrices the definition is that of Penrose: `M N M = M`, `N M N = N`, and the products `M N`
and `N M` are their own conjugate transposes. -/
theorem isMoorePenroseInverse_toEuclideanLin_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n 𝕜) (N : Matrix n m 𝕜) :
    IsMoorePenroseInverse M.toEuclideanLin.toContinuousLinearMap
        N.toEuclideanLin.toContinuousLinearMap ↔
      M * N * M = M ∧ N * M * N = N ∧
        (M * N).conjTranspose = M * N ∧ (N * M).conjTranspose = N * M := by
  simp only [IsMoorePenroseInverse, toContinuousLinearMap_comp, adjoint_toContinuousLinearMap,
    EmbeddingLike.apply_eq_iff_eq, Matrix.mul_assoc]

/-- The Moore–Penrose inverse of the multiplication by `a` is the multiplication by `a⁻¹`, where
`0⁻¹` is `0`. -/
theorem isMoorePenroseInverse_smul_iff (a b : ℝ) :
    IsMoorePenroseInverse (a • ContinuousLinearMap.id ℝ ℝ) (b • ContinuousLinearMap.id ℝ ℝ) ↔
      b = a⁻¹ := by
  have h : IsMoorePenroseInverse (a • ContinuousLinearMap.id ℝ ℝ)
      (a⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
    refine isMoorePenroseInverse_iff.2 fun y => ⟨fun x hx => ?_, fun x => ?_⟩
    · rcases mul_eq_zero.1 hx with h | h
      · simp [h]
      · rw [show x = 0 from h, inner_zero_left]
    · rcases eq_or_ne a 0 with h | h <;> simp [h]
  refine ⟨fun hb => ?_, fun e => e ▸ h⟩
  simpa using congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (hb.unique h)

/-- The Moore–Penrose inverse of the inclusion of the first axis in the plane is the first
coordinate. -/
theorem isMoorePenroseInverse_axis_iff (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    IsMoorePenroseInverse (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) B ↔
      B = EuclideanSpace.proj 0 := by
  have h : IsMoorePenroseInverse (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (EuclideanSpace.proj 0) := by
    refine isMoorePenroseInverse_iff.2 fun y => ⟨fun x hx => ?_, fun x => ?_⟩
    · simp at hx
      simp [hx]
    · simp [EuclideanSpace.inner_eq_star_dotProduct]
  exact ⟨fun hB => hB.unique h, fun e => e ▸ h⟩

/-- The Moore–Penrose inverse of the first coordinate in the plane is the inclusion of the first
axis. -/
theorem isMoorePenroseInverse_coordinate_iff (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsMoorePenroseInverse (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) B ↔
      B = toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have h : IsMoorePenroseInverse (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
    refine isMoorePenroseInverse_iff.2 fun y => ⟨fun x hx => ?_, fun x => by simp⟩
    rw [toSpanSingleton_apply, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [show x 0 = 0 from hx]
  exact ⟨fun hB => hB.unique h, fun e => e ▸ h⟩

end Published2.LinearAlgebra.MoorePenroseSanity
