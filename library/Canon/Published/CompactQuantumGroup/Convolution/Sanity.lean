import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Published.CompactQuantumGroup.Convolution
import Canon.Published.CompactQuantumGroup.CorepMatrix
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup
import Canon.StandardForms.CompactQuantumGroup.Slice

/-!
# Tests of convolution on a compact quantum group

On the functions on a finite group the convolution of two points is their product and the
convolution operators are the translations.  On every compact quantum group convolution is
associative, the Haar state absorbs every functional, and a corepresentation turns convolution into
the product of matrices.
-/

noncomputable section

open scoped TensorProduct CStarAlgebra ComplexOrder
open CStarMinTensor StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup.ConvolutionSanity

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-! ### Slices and products of functionals -/

/-- The two slice maps are those of the official predicate. -/
theorem isSlicePair (φ : StrongDual ℂ A) :
    IsSlicePair φ.toLinearMap (sliceRight φ) (sliceLeft φ) :=
  ⟨fun a b => sliceRight_tmul φ a b, fun a b => sliceLeft_tmul φ a b⟩

/-- The slice maps are the only ones with their values on elementary tensors. -/
theorem eq_slice_of_isSlicePair {φ : StrongDual ℂ A} {L R : CStarMinTensor A A →L[ℂ] A}
    (h : IsSlicePair φ.toLinearMap L R) : L = sliceRight φ ∧ R = sliceLeft φ :=
  ⟨clm_ext fun a b => (h.applyRight a b).trans (sliceRight_tmul φ a b).symm,
    clm_ext fun a b => (h.applyLeft a b).trans (sliceLeft_tmul φ a b).symm⟩

/-- The slice map of a functional has at most its norm. -/
theorem norm_sliceLeft_le (φ : StrongDual ℂ A) (z : CStarMinTensor A B) :
    ‖sliceLeft φ z‖ ≤ ‖φ‖ * ‖z‖ := by
  refine denseRange_ofAlgTensor.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  refine le_of_eq_of_le (congrArg norm ?_) (norm_algSlice_le φ x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact (sliceLeft_tmul φ a b).trans (algSlice_tmul _ a b).symm
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]

/-- The functional `φ ⊗ ψ` can be computed in either order. -/
theorem prodDual_eq_comp_sliceRight (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B) :
    prodDual φ ψ = φ.comp (sliceRight ψ) :=
  clm_ext fun a b => by simp [mul_comm]

/-- Continuous linear maps on `(A ⊗ B) ⊗ C` that agree on elementary tensors are equal. -/
theorem clm_ext_three {C : Type u} [CStarAlgebra C] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S T : CStarMinTensor (CStarMinTensor A B) C →L[ℂ] E}
    (h : ∀ a b c, S (tmul (tmul a b) c) = T (tmul (tmul a b) c)) : S = T := by
  refine clm_ext fun z c => ?_
  let m : CStarMinTensor A B →L[ℂ] CStarMinTensor (CStarMinTensor A B) C :=
    ((ContinuousLinearMap.mul ℂ _).flip (tmul 1 c)).comp (homCLM (inl _ C))
  have hm : ∀ z, m z = tmul z c := fun z => by
    change tmul z 1 * tmul 1 c = _
    rw [tmul_mul_tmul, mul_one, one_mul]
  rw [← hm]
  exact DFunLike.congr_fun (clm_ext (S := S.comp m) (T := T.comp m) fun a b => by
    simp only [ContinuousLinearMap.comp_apply, hm, h]) z

/-! ### The action on the algebra -/

variable (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- The convolution is the second functional after the first operator. -/
theorem conv_apply_leftConv (φ ψ : StrongDual ℂ A) (a : A) : conv Δ φ ψ a = ψ (leftConv Δ φ a) :=
  rfl

/-- The convolution is the first functional after the second operator. -/
theorem conv_apply_rightConv (φ ψ : StrongDual ℂ A) (a : A) : conv Δ φ ψ a = φ (rightConv Δ ψ a) :=
  DFunLike.congr_fun (prodDual_eq_comp_sliceRight φ ψ) (Δ a)

/-- The convolution operators are bounded by the norm of the functional. -/
theorem norm_leftConv_le (φ : StrongDual ℂ A) (a : A) : ‖leftConv Δ φ a‖ ≤ ‖φ‖ * ‖a‖ :=
  (norm_sliceLeft_le φ (Δ a)).trans
    (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le Δ a) (norm_nonneg φ))

/-- The norm of a convolution is at most the product of the norms. -/
theorem norm_conv_le (φ ψ : StrongDual ℂ A) : ‖conv Δ φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
    (ψ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (norm_leftConv_le Δ φ a)
      (norm_nonneg ψ)).trans_eq (by ring))

/-- Slicing the first leg commutes with a map on the second. -/
theorem sliceLeft_mapRight {C : Type u} [CStarAlgebra C] (f : B →⋆ₐ[ℂ] C) (φ : StrongDual ℂ A)
    (z : CStarMinTensor A B) : sliceLeft φ (mapRight A f z) = f (sliceLeft φ z) :=
  DFunLike.congr_fun (clm_ext (S := (sliceLeft φ).comp (homCLM (mapRight A f)))
    (T := (homCLM f).comp (sliceLeft φ)) fun a b => by
      simp [homCLM_apply, mapRight_tmul]) z

/-- Slicing the first leg after a map on it. -/
theorem sliceLeft_mapLeft {C : Type u} [CStarAlgebra C] (f : A →⋆ₐ[ℂ] B) (φ : StrongDual ℂ B)
    (z : CStarMinTensor A C) : sliceLeft φ (mapLeft f C z) = sliceLeft (φ.comp (homCLM f)) z :=
  DFunLike.congr_fun (clm_ext (S := (sliceLeft φ).comp (homCLM (mapLeft f C)))
    (T := sliceLeft (φ.comp (homCLM f))) fun a b => by
      simp [homCLM_apply, mapLeft_tmul]) z

/-- Slicing two legs at once or one after the other. -/
theorem sliceLeft_prodDual {C : Type u} [CStarAlgebra C] (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B)
    (z : CStarMinTensor (CStarMinTensor A B) C) :
    sliceLeft (prodDual φ ψ) z = sliceLeft ψ (sliceLeft φ (assoc A B C z)) :=
  DFunLike.congr_fun (clm_ext_three (S := sliceLeft (prodDual φ ψ))
    (T := ((sliceLeft ψ).comp (sliceLeft φ)).comp (homCLM (assocHom A B C))) fun a b c => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, homCLM_apply,
        assocHom_tmul, sliceLeft_tmul, sliceLeft_tmul, prodDual_tmul, map_smul, sliceLeft_tmul,
        mul_smul]) z

/-- On a compact quantum group the operator `((φ ∗ ψ) ⊗ id) Δ` is that of `φ` followed by that of
`ψ`. -/
theorem leftConv_conv {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ ψ : StrongDual ℂ A) (a : A) :
    leftConv Δ (conv Δ φ ψ) a = leftConv Δ ψ (leftConv Δ φ a) := by
  change sliceLeft ((prodDual φ ψ).comp (homCLM Δ)) (Δ a) = sliceLeft ψ (Δ (sliceLeft φ (Δ a)))
  rw [← sliceLeft_mapLeft, sliceLeft_prodDual, h.coassoc, sliceLeft_mapRight]

/-- Convolution on a compact quantum group is associative. -/
theorem conv_assoc {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ ψ χ : StrongDual ℂ A) : conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ) :=
  ContinuousLinearMap.ext fun a => congrArg χ (leftConv_conv h φ ψ a)

/-- On a compact quantum group the operator `(id ⊗ (φ ∗ ψ)) Δ` is that of `ψ` followed by that of
`φ`. -/
theorem rightConv_conv {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ ψ : StrongDual ℂ A) (a : A) :
    rightConv Δ (conv Δ φ ψ) a = rightConv Δ φ (rightConv Δ ψ a) :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun χ => by
    rw [← conv_apply_rightConv, ← conv_assoc h, conv_apply_rightConv, conv_apply_rightConv]

/-- The two kinds of convolution operators commute on a compact quantum group. -/
theorem leftConv_rightConv {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ ψ : StrongDual ℂ A) (a : A) :
    leftConv Δ φ (rightConv Δ ψ a) = rightConv Δ ψ (leftConv Δ φ a) :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun χ => by
    rw [← conv_apply_leftConv, ← conv_apply_rightConv, conv_assoc h, conv_apply_leftConv,
      ← conv_apply_rightConv]

/-- A convolution power does not depend on the bracketing. -/
theorem convPow_succ' {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ : StrongDual ℂ A) (n : ℕ) : convPow Δ φ (n + 1) = conv Δ φ (convPow Δ φ n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (conv Δ · φ) ih).trans (conv_assoc h φ (convPow Δ φ n) φ)

/-- The convolution powers with `m + 1` and `n + 1` factors have one with `m + n + 2` as product. -/
theorem conv_convPow {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (h : IsCompactQuantumGroup Δ)
    (φ : StrongDual ℂ A) (m n : ℕ) :
    conv Δ (convPow Δ φ m) (convPow Δ φ n) = convPow Δ φ (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [convPow, ← conv_assoc h, ih]; rfl

/-! ### States and the Haar state -/

/-- The convolution of two states is a state. -/
theorem isState_conv {φ ψ : StrongDual ℂ A} (hφ : CStarAlgebra.IsState φ.toLinearMap)
    (hψ : CStarAlgebra.IsState ψ.toLinearMap) :
    CStarAlgebra.IsState (conv Δ φ ψ).toLinearMap :=
  .of_norm_le ((norm_conv_le Δ φ ψ).trans (mul_le_one₀ hφ.norm_le (norm_nonneg ψ) hψ.norm_le)) <| by
    change prodDual φ ψ (Δ 1) = 1
    rw [map_one, ← tmul_one_one, prodDual_tmul, hφ.map_one, hψ.map_one, mul_one]

/-- A Haar state is a state for which both convolution operators are `a ↦ h a • 1`. -/
theorem isHaarState_iff (h : StrongDual ℂ A) :
    CompactMatrixQuantumGroup.IsHaarState Δ h.toLinearMap ↔
      CStarAlgebra.IsState h.toLinearMap ∧
        ∀ a, rightConv Δ h a = h a • 1 ∧ leftConv Δ h a = h a • 1 := by
  refine and_congr_right fun _ => ⟨?_, fun H => ⟨sliceRight h, sliceLeft h, fun a b =>
    sliceRight_tmul h a b, fun a b => sliceLeft_tmul h a b, H⟩⟩
  rintro ⟨L, R, hL, hR, H⟩
  obtain ⟨rfl, rfl⟩ := eq_slice_of_isSlicePair (φ := h) ⟨hL, hR⟩
  exact H

/-- A Haar state absorbs every functional under convolution. -/
theorem conv_haar {h : StrongDual ℂ A}
    (hh : CompactMatrixQuantumGroup.IsHaarState Δ h.toLinearMap) (φ : StrongDual ℂ A) :
    conv Δ h φ = φ 1 • h ∧ conv Δ φ h = φ 1 • h := by
  have H := ((isHaarState_iff Δ h).1 hh).2
  constructor <;> ext a
  · rw [conv_apply_leftConv, (H a).2]; simp [mul_comm]
  · rw [conv_apply_rightConv, (H a).1]; simp [mul_comm]

/-! ### Corepresentations -/

/-- On the coefficients of a corepresentation convolution is the product of matrices. -/
theorem conv_coefficient {ι : Type*} [Fintype ι] {v : Matrix ι ι A} (hv : IsCorepMatrix Δ v)
    (φ ψ : StrongDual ℂ A) :
    v.map (conv Δ φ ψ) = v.map φ * v.map ψ := by
  ext i j
  change prodDual φ ψ (Δ (v i j)) = _
  simp [hv i j, Matrix.mul_apply]

/-- The convolution operators on the coefficients of a corepresentation. -/
theorem leftConv_rightConv_coefficient {ι : Type*} [Fintype ι] {v : Matrix ι ι A}
    (hv : IsCorepMatrix Δ v) (φ : StrongDual ℂ A) (i j : ι) :
    leftConv Δ φ (v i j) = ∑ k, φ (v i k) • v k j ∧
      rightConv Δ φ (v i j) = ∑ k, φ (v k j) • v i k := by
  constructor
  · change sliceLeft φ (Δ (v i j)) = _
    simp [hv i j]
  · change sliceRight φ (Δ (v i j)) = _
    simp [hv i j]

/-! ### Finite groups -/

open FinitePoints

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The evaluation at a point. -/
def point (x : M) : StrongDual ℂ (M → ℂ) := ContinuousLinearMap.proj x

/-- On the functions on a finite set with an operation the operator `(φ ⊗ id) Δ` of a point is the
translation by it from the left. -/
theorem leftConv_point (op : M → M → M) (a : M) (f : M → ℂ) :
    leftConv (comul op) (point a) f = fun x => f (op a x) := by
  change sliceLeft (point a) (∑ x, ∑ y, f (op x y) • tmul (e x) (e y)) = _
  ext z
  simp [point, e, Pi.single_apply, ite_apply]

/-- The operator `(id ⊗ φ) Δ` of a point is the translation by it from the right. -/
theorem rightConv_point (op : M → M → M) (a : M) (f : M → ℂ) :
    rightConv (comul op) (point a) f = fun x => f (op x a) := by
  change sliceRight (point a) (∑ x, ∑ y, f (op x y) • tmul (e x) (e y)) = _
  ext z
  simp [point, e, Pi.single_apply]

/-- The convolution of two points is their product. -/
theorem conv_point (op : M → M → M) (a b : M) :
    conv (comul op) (point a) (point b) = point (op a b) :=
  ContinuousLinearMap.ext fun f => congrFun (leftConv_point op a f) b

/-- The convolution powers of a point are its powers. -/
theorem convPow_point [Monoid M] (a : M) (n : ℕ) :
    convPow (comul fun x y : M => x * y) (point a) n = point (a ^ (n + 1)) := by
  induction n with
  | zero => simp [convPow]
  | succ n ih => rw [convPow, ih, conv_point, ← pow_succ]

/-- The convolution of two functionals on the functions on a finite group is that of their
densities. -/
theorem conv_apply_indicator {G : Type} [Fintype G] [DecidableEq G] [Group G]
    (φ ψ : StrongDual ℂ (G → ℂ)) (g : G) :
    conv (comul fun x y : G => x * y) φ ψ (e g) = ∑ x, φ (e x) * ψ (e (x⁻¹ * g)) := by
  change prodDual φ ψ (∑ x, ∑ y, e g (x * y) • tmul (e x) (e y)) = _
  simp only [map_sum, map_smul, prodDual_tmul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x⁻¹ * g)]
  · simp [e]
  · intro y _ hy
    have : x * y ≠ g := fun h => hy (by rw [← h]; group)
    simp [e, this]
  · simp

/-- Convolution is not commutative: two transpositions of three points. -/
theorem conv_not_comm :
    conv (comul fun x y : Equiv.Perm (Fin 3) => x * y) (point (Equiv.swap 0 1))
        (point (Equiv.swap 1 2)) ≠
      conv (comul fun x y : Equiv.Perm (Fin 3) => x * y) (point (Equiv.swap 1 2))
        (point (Equiv.swap 0 1)) := by
  rw [conv_point, conv_point]
  intro h
  have h' := DFunLike.congr_fun h (e (Equiv.swap 0 1 * Equiv.swap 1 2))
  have hne : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠
    Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  simp [point, e, hne] at h'

end Published.CompactQuantumGroup.ConvolutionSanity

end
