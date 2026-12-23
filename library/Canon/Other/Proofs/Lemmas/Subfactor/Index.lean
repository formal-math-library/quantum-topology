import Canon.Other.Proofs.Subfactor.Index
import Canon.Other.Proofs.Lemmas.Subfactor.ModuleBasis
import Canon.Other.Proofs.Subfactor.PimsnerPopa

/-!
# Intertwiners from `L²(N)` to `L²(M)` and computation of the index

For a subfactor `N ⊆ M`, each `x` in `M` gives the intertwiner `n̂ ↦ (n x)^` whose adjoint sends `ŷ`
to `E_N (y x⋆)^`. We show that families of such intertwiners exist and compute the index.

## Main results

* `Canon.Subfactor.exists_isModuleBasis`: the infimum defining the index is over a non-empty set.
* `Canon.Subfactor.index_eq_tsum_of_frame`: a Parseval frame of `M` over `N` computes the index.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

universe u v w

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {N : Type u} [CStarAlgebra N] [FiniteVonNeumannAlgebra N]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- It suffices to check the resolution of the identity on a dense set. -/
theorem isModuleBasis_of_dense {π : N →⋆ₐ[ℂ] (H →L[ℂ] H)} {ι : Type w} {L : ι → L2 N →L[ℂ] H}
    (hL : ∀ i a, L i ∘L leftMul a = π a ∘L L i) {S : Set H} (hS : Dense S)
    (h : ∀ η ∈ S, HasSum (fun i => L i (adjoint (L i) η)) η) : IsModuleBasis π L := by
  refine ⟨hL, ?_⟩
  have hle : ∀ (t : Finset ι) η, ∑ i ∈ t, ‖adjoint (L i) η‖ ^ 2 ≤ ‖η‖ ^ 2 := fun t =>
    hS.induction (fun η hη => (Intertwiner.sum_sq_norm_le η (h η hη) t).trans
      (le_of_eq (by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])))
      (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨T, -, hT⟩ := Intertwiner.exists_hasSum_mul_adjoint L hle
  have hT1 : ∀ η, T η = η :=
    hS.induction (fun η hη => (hT η).unique (h η hη)) (isClosed_eq (by fun_prop) (by fun_prop))
  exact fun η => by simpa [hT1] using hT η

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

theorem leftAction_apply (N : Subfactor M) (a : N) : N.leftAction a = leftMul (a : M) := rfl

variable (N : Subfactor M)

theorem norm_toL2_coe (a : N) : ‖toL2 (a : M)‖ = ‖toL2 a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq, norm_toL2_sq]
  rfl

/-- The isometry of `L²(N)` onto the closure of `N` in `L²(M)`. -/
noncomputable def inclL2 : L2 N →L[ℂ] L2 M :=
  N.toL2Sub.extendOfNorm (toL2 (M := N))

@[simp]
theorem inclL2_toL2 (a : N) : N.inclL2 (toL2 a) = toL2 (a : M) :=
  LinearMap.extendOfNorm_eq denseRange_toL2
    ⟨1, fun x => by rw [one_mul, toL2Sub_apply, norm_toL2_coe]⟩ a

theorem norm_inclL2 (ξ : L2 N) : ‖N.inclL2 ξ‖ = ‖ξ‖ :=
  congrFun (denseRange_toL2.equalizer (g := fun ξ : L2 N => ‖N.inclL2 ξ‖)
    (h := fun ξ => ‖ξ‖) (by fun_prop) (by fun_prop)
    (funext fun a => by simp [norm_toL2_coe])) ξ

theorem adjoint_inclL2_toL2 (y : M) : adjoint N.inclL2 (toL2 y) = toL2 (N.condExp y) := by
  refine denseRange_toL2.eq_of_inner_right ℂ fun a => ?_
  rw [adjoint_inner_right, inclL2_toL2, inner_toL2, inner_toL2, ← StarMemClass.coe_star,
    ← trace_mul_condExp]
  rfl

/-- The intertwiner `n̂ ↦ (n x)^` of an element `x` of `M`. -/
noncomputable def vectorMap (x : M) : L2 N →L[ℂ] L2 M :=
  rightMul x ∘L N.inclL2

@[simp]
theorem vectorMap_toL2 (x : M) (a : N) : N.vectorMap x (toL2 a) = toL2 ((a : M) * x) := by
  simp [vectorMap]

theorem vectorMap_comp_leftMul (x : M) (a : N) :
    N.vectorMap x ∘L leftMul a = N.leftAction a ∘L N.vectorMap x := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ξ
  simp [leftAction_apply, mul_assoc]

omit [IIOneFactor M] in
theorem adjoint_rightMul_toL2 (x y : M) :
    adjoint (rightMul x) (toL2 y) = toL2 (y * star x) := by
  refine denseRange_toL2.eq_of_inner_right ℂ fun a => ?_
  rw [adjoint_inner_right, rightMul_toL2, inner_toL2, inner_toL2, star_mul, mul_assoc,
    tr_mul_comm, mul_assoc]

theorem adjoint_vectorMap_toL2 (x y : M) :
    adjoint (N.vectorMap x) (toL2 y) = toL2 (N.condExp (y * star x)) := by
  rw [vectorMap, adjoint_comp, ContinuousLinearMap.comp_apply, adjoint_rightMul_toL2,
    adjoint_inclL2_toL2]

/-- Intertwining isometries of `L²(M)` into a multiple of `L²(N)` exist. -/
theorem exists_isModuleBasis :
    ∃ s : Set (ℕ × (L2 N →L[ℂ] L2 M)), IsModuleBasis N.leftAction fun p : s => p.1.2 := by
  refine exists_isModuleBasis_of_total fun η hη => ?_
  refine denseRange_toL2.eq_zero_of_inner_right ℂ fun x => ?_
  have := congrArg (fun ζ => ⟪toL2 (1 : N), ζ⟫_ℂ) (hη _ (N.vectorMap_comp_leftMul x))
  simpa [adjoint_inner_right] using this

/-- A Parseval frame of `M` over `N`, that is a family `x i` with `y = ∑ E_N (y (x i)⋆) x i` in
`L²(M)`, computes the index as the sum of the `tr ((x i)⋆ x i)`. -/
theorem index_eq_tsum_of_frame {ι : Type w} (x : ι → M)
    (h : ∀ y : M,
      HasSum (fun i => toL2 ((N.condExp (y * star (x i)) : M) * x i)) (toL2 y)) :
    N.index = ∑' i, ENNReal.ofReal (tr (star (x i) * x i)).re := by
  have hb : IsModuleBasis N.leftAction fun i => N.vectorMap (x i) := by
    refine isModuleBasis_of_dense (fun i => N.vectorMap_comp_leftMul (x i)) denseRange_toL2 ?_
    rintro - ⟨y, rfl⟩
    simpa [adjoint_vectorMap_toL2] using h y
  rw [index, moduleDim_eq_tsum hb]
  simp [norm_toL2_sq]

theorem sum_mul_jonesProjection_apply (N : Subfactor M) (B : Finset M) (x : M) :
    (∑ b ∈ B, leftMul b * N.jonesProjection * leftMul (star b)) (toL2 x) =
      toL2 (∑ b ∈ B, b * (N.condExp (star b * x) : M)) := by
  simp [map_sum, jonesProjection_toL2]

/-- A finite set is a basis exactly when it expands every element as `x = ∑ b E_N (b⋆ x)`. -/
theorem isPimsnerPopaBasis_iff (N : Subfactor M) (B : Finset M) :
    IsPimsnerPopaBasis N B ↔ ∀ x : M, ∑ b ∈ B, b * (N.condExp (star b * x) : M) = x := by
  constructor
  · intro h x
    refine toL2_injective ?_
    rw [← sum_mul_jonesProjection_apply, h]
    rfl
  · intro h
    refine ContinuousLinearMap.ext fun ξ => ?_
    refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ξ
    rw [Function.comp_apply, Function.comp_apply, sum_mul_jonesProjection_apply, h]
    rfl

/-- A Pimsner–Popa basis gives finite index, equal to the sum of the `tr (b b⋆)`. -/
theorem IsPimsnerPopaBasis.index_eq {B : Finset M} (hB : N.IsPimsnerPopaBasis B) :
    N.index = ∑ b ∈ B, ENNReal.ofReal (tr (b * star b)).re := by
  rw [index_eq_tsum_of_frame N (fun b : B => star (b : M)) fun y => ?_]
  · rw [Finset.tsum_subtype B fun b => ENNReal.ofReal (tr (star (star b) * star b)).re]
    simp
  · have h := (isPimsnerPopaBasis_iff N B).1 hB (star y)
    have h2 : ∑ b ∈ B, (N.condExp (y * b) : M) * star b = y := by
      have := congrArg star h
      simpa [← StarMemClass.coe_star, ← condExp_star] using this
    simp only [star_star]
    have h3 := congrArg (toL2 (M := M)) h2
    rw [map_sum, ← Finset.sum_coe_sort] at h3
    exact h3 ▸ hasSum_fintype _

/-- A subfactor with a Pimsner–Popa basis has finite index. -/
theorem IsPimsnerPopaBasis.hasFiniteIndex {B : Finset M} (hB : N.IsPimsnerPopaBasis B) :
    N.HasFiniteIndex := by
  rw [HasFiniteIndex, hB.index_eq]
  exact (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne

variable {N} in
/-- An element commuting with `N` has a scalar expectation on `N`. -/
theorem condExp_eq_trace_of_commute {q : M} (hc : ∀ a : N, (a : M) * q = q * (a : M)) :
    (N.condExp q : M) = tr q • 1 := by
  have hcen : N.condExp q ∈ Set.center N := Semigroup.mem_center_iff.2 fun a => by
    rw [← N.condExp_mul_left, ← N.condExp_mul_right, hc]
  rw [IIOneFactor.center_eq] at hcen
  obtain ⟨c, hcq⟩ := hcen
  have h : (N.condExp q : M) = c • 1 := by
    rw [← hcq, Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 := N.trace_condExp q
  rw [h, map_smul, tr_one, smul_eq_mul, mul_one] at h1
  rw [h, h1]

end Subfactor

end Canon
