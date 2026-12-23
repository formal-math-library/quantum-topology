import Canon.Lemmas.Links3.Riemannian.ConstantOperator
import Canon.Published3.Analysis.DiracType
import Canon.Published3.Riemannian.DiracType
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module

/-!
# Tests of operators of Dirac type

An operator `∑ c i ∂_i` with constant coefficients on a Euclidean space is of Dirac type exactly if
its coefficients satisfy the Clifford relations. The classical examples are the operator
`i ∂_1 + j ∂_2 + k ∂_3` on functions on three-space with values in the quaternions and the
Cauchy–Riemann operator on the plane. Operators of Dirac type are elliptic.
-/

namespace Published3.Riemannian.DiracTypeTests

open Bundle Manifold ConstantOperator
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped ContDiff InnerProductSpace ComplexConjugate

section ConstantCoefficients

variable {ι E F F' : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

/-- The Clifford relations for linear combinations. -/
private theorem sum_comp_sum [DecidableEq ι] {p : ι → F →L[ℝ] F'} {q : ι → F' →L[ℝ] F}
    (h : ∀ i j s, q i (p j s) + q j (p i s) = (if i = j then 2 else 0 : ℝ) • s) (v w : ι → ℝ) :
    ((∑ i, v i • q i) ∘L (∑ i, w i • p i) + (∑ i, w i • q i) ∘L (∑ i, v i • p i) : F →L[ℝ] F) =
      (2 * ∑ i, v i * w i : ℝ) • .id ℝ F := by
  ext s
  have h1 (v w : ι → ℝ) : (∑ i, v i • q i) ((∑ i, w i • p i) s) =
      ∑ i, ∑ j, (v i * w j) • q i (p j s) := by
    rw [Finset.sum_comm]
    simp [Finset.smul_sum, mul_smul, smul_comm (v _)]
  have h2 : ∑ i, ∑ j, (w i * v j) • q i (p j s) = ∑ i, ∑ j, (v i * w j) • q j (p i s) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  change (∑ i, v i • q i) ((∑ i, w i • p i) s) + (∑ i, w i • q i) ((∑ i, v i • p i) s) = _
  rw [h1, h1, h2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add, h]
  simp [← Finset.sum_smul, Finset.mul_sum, smul_smul, mul_comm]

variable [CompleteSpace F] [CompleteSpace F']

/-- An operator with constant coefficients is of Dirac type exactly if the coefficients satisfy the
Clifford relations. -/
theorem isDiracType_constOperator_iff [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (c : ι → F →L[ℝ] F') :
    IsDiracType (V := Trivial E F) (W := Trivial E F') (flat E) (constOperator b c) ↔ ∀ i j,
      (∀ s, adjoint (c i) (c j s) + adjoint (c j) (c i s) = (if i = j then 2 else 0 : ℝ) • s) ∧
      ∀ s, c i (adjoint (c j) s) + c j (adjoint (c i) s) = (if i = j then 2 else 0 : ℝ) • s := by
  constructor
  · rintro ⟨-, σ, hσ, σ', h1, h2⟩ i j
    have hc (i : ι) (s : F) : σ 0 ((flat E).inner 0 (b i)) s = c i s := by
      refine ((isPrincipalSymbol_constOperator_iff b c σ).1 hσ 0 _ s).trans ?_
      change ∑ j, inner ℝ (b i) (b j) • c j s = c i s
      simp [orthonormal_iff_ite.1 b.orthonormal]
    have hc' (i : ι) (s : F') : σ' 0 ((flat E).inner 0 (b i)) s = adjoint (c i) s :=
      ext_inner_left ℝ fun t => by
        rw [adjoint_inner_right, ← hc]
        exact (h1 0 _ t s).symm
    have hb : 2 * (flat E).inner 0 (b i) (b j) = (if i = j then 2 else 0 : ℝ) := by
      refine (congrArg (2 * ·) (orthonormal_iff_ite.1 b.orthonormal i j)).trans ?_
      simp
    rw [← hb]
    constructor
    · intro s
      have := DFunLike.congr_fun (h2 0 (b i) (b j)).1 s
      rw [← hc, ← hc, ← hc', ← hc']
      exact this
    · intro s
      have := DFunLike.congr_fun (h2 0 (b i) (b j)).2 s
      rw [← hc', ← hc', ← hc, ← hc]
      exact this
  · intro h
    have h0 (v w : E) : ∑ i, inner ℝ v (b i) * inner ℝ w (b i) = inner ℝ v w := by
      simp only [← real_inner_comm w, b.sum_inner_mul_inner]
    refine ⟨isDifferentialOperator_constOperator b c,
      fun _ ξ => (∑ i, (ξ : E →L[ℝ] ℝ) (b i) • c i : F →L[ℝ] F'),
      (isPrincipalSymbol_constOperator_iff b c _).2 fun _ ξ s => by simp; rfl,
      fun _ ξ => (∑ i, (ξ : E →L[ℝ] ℝ) (b i) • adjoint (c i) : F' →L[ℝ] F), fun x ξ s t => ?_,
      fun x (v w : E) => ⟨?_, ?_⟩⟩
    · change inner ℝ ((∑ i, (ξ : E →L[ℝ] ℝ) (b i) • c i) s) t =
        inner ℝ (s : F) ((∑ i, (ξ : E →L[ℝ] ℝ) (b i) • adjoint (c i)) t)
      simp [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, adjoint_inner_right]
    · have h1 := sum_comp_sum (fun i j => (h i j).1) (⟪v, b ·⟫_ℝ) (⟪w, b ·⟫_ℝ)
      rw [h0] at h1
      exact congrArg ContinuousLinearMap.toLinearMap h1
    · have h1 := sum_comp_sum (fun i j => (h i j).2) (⟪v, b ·⟫_ℝ) (⟪w, b ·⟫_ℝ)
      rw [h0] at h1
      exact congrArg ContinuousLinearMap.toLinearMap h1

/-- Skew coefficients, those of a symmetric operator, satisfy the Clifford relations exactly if they
anticommute and have the square `-1`. The square of the operator is then `-∑ ∂_i²`. -/
theorem isDiracType_constOperator_iff_of_skew [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {c : ι → F →L[ℝ] F} (hc : ∀ i s t, ⟪c i s, t⟫_ℝ = -⟪s, c i t⟫_ℝ) :
    IsDiracType (V := Trivial E F) (W := Trivial E F) (flat E) (constOperator b c) ↔
      ∀ i j s, c i (c j s) + c j (c i s) = if i = j then (-2 : ℝ) • s else 0 := by
  have hadj (i : ι) (s : F) : adjoint (c i) s = -c i s := ext_inner_left ℝ fun t => by
    rw [adjoint_inner_right, hc, inner_neg_right]
  have h2 (i j : ι) (s : F) : (if i = j then (-2 : ℝ) • s else 0) =
      -((if i = j then 2 else 0 : ℝ) • s) := by
    split_ifs <;> simp
  simp only [isDiracType_constOperator_iff, hadj, map_neg, ← neg_add, neg_eq_iff_eq_neg, h2,
    and_self]

/-- On `ℝⁿ` the operators with constant coefficients that are of Dirac type for the standard metric
are the operators of Dirac type on open sets whose symbols at unit covectors are isometries. -/
theorem isDiracType_constOperator_iff_isDiracType {n : ℕ} (c : Fin n → F →L[ℝ] F') :
    IsDiracType (V := Trivial (EuclideanSpace ℝ (Fin n)) F) (W := Trivial _ F') (flat _)
        (constOperator (EuclideanSpace.basisFun (Fin n) ℝ) c) ↔
      DiracType.IsDiracType (fun i _ => c i) Set.univ ∧
        ∀ (ξ : Fin n → ℝ) s, ‖DiracType.principalSymbol (fun i _ => c i) 0 ξ s‖ ^ 2 =
          (∑ i, ξ i ^ 2) * ‖s‖ ^ 2 := by
  rw [isDiracType_constOperator_iff]
  let σ (ξ : Fin n → ℝ) : F →L[ℝ] F' := ∑ i, ξ i • c i
  have hadj (ξ : Fin n → ℝ) : adjoint (σ ξ) = ∑ i, ξ i • adjoint (c i) := by simp [σ]
  constructor
  · intro h
    have h1 (ξ : Fin n → ℝ) (s : F) : adjoint (σ ξ) (σ ξ s) = (∑ i, ξ i ^ 2) • s := by
      have h0 := sum_comp_sum (fun i j => (h i j).1) ξ ξ
      rw [← hadj] at h0
      have h1 : adjoint (σ ξ) (σ ξ s) + adjoint (σ ξ) (σ ξ s) = (2 * ∑ i, ξ i * ξ i) • s :=
        DFunLike.congr_fun h0 s
      refine smul_right_injective F (two_ne_zero (α := ℝ)) ?_
      simpa only [two_smul, sq, mul_smul] using h1
    have h2 (ξ : Fin n → ℝ) (s : F') : σ ξ (adjoint (σ ξ) s) = (∑ i, ξ i ^ 2) • s := by
      have h0 := sum_comp_sum (fun i j => (h i j).2) ξ ξ
      rw [← hadj] at h0
      have h1 : σ ξ (adjoint (σ ξ) s) + σ ξ (adjoint (σ ξ) s) = (2 * ∑ i, ξ i * ξ i) • s :=
        DFunLike.congr_fun h0 s
      refine smul_right_injective F' (two_ne_zero (α := ℝ)) ?_
      simpa only [two_smul, sq, mul_smul] using h1
    have h3 (ξ : Fin n → ℝ) (s : F) : ‖σ ξ s‖ ^ 2 = (∑ i, ξ i ^ 2) * ‖s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, h1, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    refine ⟨⟨fun i => contDiffOn_const, fun x _ ξ hξ => ?_⟩, h3⟩
    have h4 : 0 < ∑ i, ξ i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩
    have h5 := Real.sqrt_pos.2 h4
    let f : F →ₗᵢ[ℝ] F' := ⟨(√(∑ i, ξ i ^ 2))⁻¹ • σ ξ, fun s => by
      have h6 : ‖σ ξ s‖ = √(∑ i, ξ i ^ 2) * ‖s‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h3, mul_pow, Real.sq_sqrt h4.le]
      change ‖(√(∑ i, ξ i ^ 2))⁻¹ • σ ξ s‖ = ‖s‖
      rw [norm_smul, h6, norm_inv, Real.norm_of_nonneg h5.le, inv_mul_cancel_left₀ h5.ne']⟩
    refine ⟨√(∑ i, ξ i ^ 2), h5,
      .ofSurjective f fun t => ⟨(√(∑ i, ξ i ^ 2))⁻¹ • adjoint (σ ξ) t, ?_⟩, fun s => ?_⟩
    · change (√(∑ i, ξ i ^ 2))⁻¹ • σ ξ ((√(∑ i, ξ i ^ 2))⁻¹ • adjoint (σ ξ) t) = t
      rw [map_smul, h2, smul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt h4.le,
        inv_mul_cancel₀ h4.ne', one_smul]
    · exact (smul_inv_smul₀ h5.ne' _).symm
  · rintro ⟨⟨-, h1⟩, h2⟩ i j
    have h3 (ξ : Fin n → ℝ) (s : F) : adjoint (σ ξ) (σ ξ s) = (∑ i, ξ i ^ 2) • s := by
      refine ext_inner_left ℝ fun t => ?_
      rw [adjoint_inner_right,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
        ← sq, ← sq, ← sq]
      have h0 (s : F) : ‖σ ξ s‖ ^ 2 = (∑ i, ξ i ^ 2) * ‖s‖ ^ 2 := h2 ξ s
      rw [h0, h0, h0, real_inner_smul_right,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      ring
    have h4 (ξ : Fin n → ℝ) (s : F') : σ ξ (adjoint (σ ξ) s) = (∑ i, ξ i ^ 2) • s := by
      obtain rfl | hξ := eq_or_ne ξ 0
      · simp [σ]
      obtain ⟨r, hr, e, he⟩ := h1 0 trivial ξ hξ
      obtain ⟨t, rfl⟩ := e.surjective s
      have h5 : e t = r⁻¹ • σ ξ t := by
        rw [eq_inv_smul_iff₀ hr.ne']
        exact (he t).symm
      rw [h5, map_smul, map_smul, h3, map_smul, smul_comm]
    have h5 (i : Fin n) : σ (Pi.single i 1) = c i := by
      simp [σ]
    have h6 : σ (Pi.single i 1 + Pi.single j 1) = c i + c j := by
      simp [σ, Pi.single_apply, add_smul, Finset.sum_add_distrib]
    have h7 : ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) k ^ 2 =
        2 + if i = j then 2 else 0 := by
      obtain rfl | hij := eq_or_ne i j
      · simp [Pi.single_apply, add_sq, Finset.sum_add_distrib]
        norm_num
      · simp [Pi.single_apply, add_sq, Finset.sum_add_distrib, hij, hij.symm]
        norm_num
    have h8 (i : Fin n) : ∑ k, (Pi.single i 1 : Fin n → ℝ) k ^ 2 = 1 := by
      simp [Pi.single_apply]
    constructor
    · intro s
      have h9 := h3 (Pi.single i 1 + Pi.single j 1) s
      have hi := h3 (Pi.single i 1) s
      have hj := h3 (Pi.single j 1) s
      rw [h8, h5] at hi hj
      rw [h6, h7, map_add, add_apply, add_apply, map_add, map_add] at h9
      linear_combination (norm := module) h9 - hi - hj
    · intro s
      have h9 := h4 (Pi.single i 1 + Pi.single j 1) s
      have hi := h4 (Pi.single i 1) s
      have hj := h4 (Pi.single j 1) s
      rw [h8, h5] at hi hj
      rw [h6, h7, map_add, add_apply, add_apply, map_add, map_add] at h9
      linear_combination (norm := module) h9 - hi - hj

end ConstantCoefficients

/-- The classical Dirac operator `i ∂_1 + j ∂_2 + k ∂_3` on functions on three-space with values in
the quaternions is of Dirac type; among its multiples only the opposite operator is so, too. -/
theorem isDiracType_quaternionOperator_iff (r : ℝ) :
    IsDiracType (V := Trivial _ (Quaternion ℝ)) (W := Trivial _ (Quaternion ℝ)) (flat _)
      (quaternionOperator r) ↔ r = 1 ∨ r = -1 := by
  have key (i j : Fin 3) (s : Quaternion ℝ) :
      r • (imag (Pi.single i 1) * (r • (imag (Pi.single j 1) * s))) +
        r • (imag (Pi.single j 1) * (r • (imag (Pi.single i 1) * s))) =
      (r ^ 2 * if i = j then -2 else 0) • s := by
    rw [mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, ← smul_add, ← mul_assoc, ← mul_assoc,
      ← add_mul, imag_mul, Quaternion.coe_mul_eq_smul, smul_smul, sq, single_one_dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [quaternionOperator, isDiracType_constOperator_iff_of_skew _ fun i s t => ?_,
    ← mul_self_eq_one_iff, ← sq]
  · constructor
    · intro h
      have h1 := (key 0 0 1).symm.trans (h 0 0 1)
      have h2 : r ^ 2 * -2 * 1 = -2 * 1 := congrArg (·.re) h1
      linarith
    · intro h i j s
      refine (key i j s).trans ?_
      rw [h]
      split_ifs <;> simp
  · change ⟪r • (imag (Pi.single i 1) * s), t⟫_ℝ = -⟪s, r • (imag (Pi.single i 1) * t)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, inner_imag_mul, mul_neg]

/-- The Cauchy–Riemann operator `∂_x + i ∂_y` on complex functions on the plane is of Dirac type. -/
theorem isDiracType_cauchyRiemann :
    IsDiracType (V := Trivial (EuclideanSpace ℝ (Fin 2)) ℂ) (W := Trivial _ ℂ) (flat _)
      (constOperator (EuclideanSpace.basisFun (Fin 2) ℝ) fun m =>
        ContinuousLinearMap.mul ℝ ℂ (![1, Complex.I] m)) := by
  have hadj (a s : ℂ) : adjoint (ContinuousLinearMap.mul ℝ ℂ a) s = conj a * s :=
    ext_inner_left ℝ fun t => by
      rw [adjoint_inner_right, Complex.inner, Complex.inner, ContinuousLinearMap.mul_apply',
        map_mul]
      ring_nf
  rw [isDiracType_constOperator_iff]
  intro i j
  simp only [hadj, ContinuousLinearMap.mul_apply']
  constructor <;> intro s <;> fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp

/-- The derivative, as an operator from the real to the complex functions on the line, is not of
Dirac type: its symbol is not surjective. -/
theorem not_isDiracType_ofReal :
    ¬ IsDiracType (V := Trivial (EuclideanSpace ℝ (Fin 1)) ℝ) (W := Trivial _ ℂ) (flat _)
      (constOperator (EuclideanSpace.basisFun (Fin 1) ℝ) fun _ => Complex.ofRealCLM) := by
  rw [isDiracType_constOperator_iff]
  intro h
  have h1 := congrArg Complex.im ((h 0 0).2 Complex.I)
  simp at h1

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- On a manifold of finite dimension, operators of Dirac type are elliptic. -/
theorem isEllipticOperator_of_isDiracType
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W} (h : IsDiracType g D) :
    IsEllipticOperator 1 D := by
  obtain ⟨hD, σ, hσ, σ', -, h⟩ := h
  refine ⟨hD, σ, hσ, fun x ξ hξ => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, g.inner x v = ξ := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
    let e : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
      LinearMap.toContinuousLinearMap.symm
    have h1 : Function.Injective (g.inner x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h0 => ?_
      exact (g.pos x v h0).ne' (by rw [hv]; rfl)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (g.inner x : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] ℝ))
      (by rw [e.finrank_eq, Subspace.dual_finrank_eq])).1 h1 ξ
  have hv : (2 * g.inner x v v : 𝕜) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (RCLike.ofReal_ne_zero.2 (g.pos x v fun h0 => hξ ?_).ne')
    rw [h0, map_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun s =>
    ⟨(2 * g.inner x v v : 𝕜)⁻¹ • (σ' x (g.inner x v) s + σ' x (g.inner x v) s), ?_⟩⟩
  · have h1 : σ' x (g.inner x v) (σ x (g.inner x v) s) + σ' x (g.inner x v) (σ x (g.inner x v) s) =
        (2 * g.inner x v v : 𝕜) • s := DFunLike.congr_fun (h x v v).1 s
    rw [hs, map_zero, add_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hv
  · rw [map_smul, map_add, inv_smul_eq_iff₀ hv]
    exact DFunLike.congr_fun (h x v v).2 s

end Elliptic

end Published3.Riemannian.DiracTypeTests
