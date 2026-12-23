/-
The cobracket of the standard r-matrix on the Chevalley generators.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.RMatrix

/-!
# The cobracket of the standard r-matrix

* `QuantumGroup.CartanDatum.lie_serreE_rMatrix`: `[E i, r] = d i / 2 • (E i ⊗ H i - H i ⊗ E i)`.
* `QuantumGroup.CartanDatum.lie_serreF_rMatrix`: the same with `F i` for `E i`.
-/

noncomputable section

open TensorProduct Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)

/-- The pairing of the action of an element on a tensor. -/
theorem pairTensor_lie (a b x : Matrix.ToLieAlgebra ℂ C.cartan)
    (z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b ⁅x, z⁆ =
      C.pairTensor hC ⁅a, x⁆ b z + C.pairTensor hC a ⁅b, x⁆ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, C.pairTensor_tmul,
      C.invariantForm_lie hC]
  | add p q hp hq =>
    rw [lie_add, map_add, map_add, map_add, hp, hq]
    abel

/-- An element of `𝔥` is determined by its pairings with the `H j`. -/
theorem eq_of_mem_rootSpace_zero {z z' : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ C.rootSpace 0) (hz' : z' ∈ C.rootSpace 0)
    (h : ∀ j, C.invariantForm hC z (CartanMatrix.serreH C.cartan j) =
      C.invariantForm hC z' (CartanMatrix.serreH C.cartan j)) : z = z' := by
  refine C.ext_invariantForm hC fun y => ?_
  refine C.rootSpace_induction
    (p := fun y => C.invariantForm hC z y = C.invariantForm hC z' y) y (fun γ y hy => ?_)
    (by simp) fun a b ha hb => by rw [map_add, map_add, ha, hb]
  by_cases hγ : γ = 0
  · subst hγ
    rw [← C.cartanSpan_eq] at hy
    induction hy using Submodule.span_induction with
    | mem a ha => obtain ⟨j, rfl⟩ := ha; exact h j
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, map_smul, ha]
  · rw [C.invariantForm_eq_zero hC hz hy (by rwa [zero_add]),
      C.invariantForm_eq_zero hC hz' hy (by rwa [zero_add])]

/-- The bracket of an element of degree `±αᵢ` with one of the opposite degree. -/
theorem lie_eq_smul_serreH {i : I} {s : ℤ} {x a : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace (s • single i 1)) (ha : a ∈ C.rootSpace (-(s • single i 1))) :
    ⁅x, a⁆ =
      ((s : ℂ) * (C.d i : ℂ) * C.invariantForm hC x a) • CartanMatrix.serreH C.cartan i := by
  refine C.eq_of_mem_rootSpace_zero hC ?_ (Submodule.smul_mem _ _ (C.serreH_mem_rootSpace i))
    fun j => ?_
  · simpa using C.lie_mem_rootSpace hC hx ha
  · have hd : (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
    have hj : (C.d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
    rw [C.invariantForm_lie hC, ← lie_skew a, C.lie_serreH_of_mem ha j, map_neg, map_smul,
      map_neg, map_zsmul, C.simpleCoroot_single, map_smul, LinearMap.smul_apply,
      C.invariantForm_H_H, smul_eq_mul, smul_eq_mul, one_mul, smul_eq_mul]
    push_cast
    field_simp
    linear_combination -(s : ℂ) * C.invariantForm hC x a * hd

/-- The action of an element of degree zero on one of degree `±αᵢ`. -/
theorem lie_eq_smul_of_mem_zero {i : I} {s : ℤ} {x a : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace (s • single i 1)) (ha : a ∈ C.rootSpace 0) :
    ⁅a, x⁆ =
      ((s : ℂ) * (C.d i : ℂ) * C.invariantForm hC (CartanMatrix.serreH C.cartan i) a) • x := by
  rw [← C.cartanSpan_eq] at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j, rfl⟩ := hb
    have hd : (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
    have hj : (C.d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
    rw [C.lie_serreH_of_mem hx j, map_zsmul, C.simpleCoroot_single, C.invariantForm_H_H]
    congr 1
    rw [smul_eq_mul, one_mul]
    push_cast
    field_simp
    linear_combination -(s : ℂ) * hd
  | zero => simp
  | add b c _ _ hb hc => rw [add_lie, hb, hc, map_add, mul_add, add_smul]
  | smul r b _ hb =>
    rw [smul_lie, hb, map_smul, smul_smul, smul_eq_mul]
    congr 1
    ring

omit [Fintype I] in
/-- No degree strictly between `-αᵢ` and `0`. -/
theorem single_add_eq_zero {i : I} {γ : I →₀ ℤ} (hne : γ ≠ 0) (h : γ ≤ 0)
    (h' : 0 ≤ single i 1 + γ) : single i 1 + γ = 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hne
  have hij : j = i := by
    by_contra hji
    have h1 := h' j
    have h2 := h j
    simp only [coe_zero, Pi.zero_apply, coe_add, Pi.add_apply,
      single_eq_of_ne hji] at h1 h2 hj
    omega
  subst hij
  ext k
  have h1 := h' k
  have h2 := h k
  simp only [coe_zero, Pi.zero_apply, coe_add, Pi.add_apply] at h1 h2 hj ⊢
  rcases eq_or_ne k j with rfl | hk
  · rw [single_eq_same] at h1 ⊢
    omega
  · rw [single_eq_of_ne hk] at h1 ⊢
    omega

omit [Fintype I] in
/-- No degree strictly between `0` and `αᵢ`. -/
theorem neg_single_add_eq_zero {i : I} {γ : I →₀ ℤ} (hne : γ ≠ 0) (h : 0 ≤ γ)
    (h' : -single i 1 + γ ≤ 0) : -single i 1 + γ = 0 := by
  have e : -(-single i (1 : ℤ) + γ) = single i 1 + -γ := by abel
  rw [← neg_eq_zero, e]
  exact single_add_eq_zero (neg_ne_zero.2 hne) (neg_nonpos.2 h) (e ▸ neg_nonneg.2 h')

/-- The commutator of `ad (E i)` with `R`. -/
theorem lie_serreE_negHalf (i : I) (a : Matrix.ToLieAlgebra ℂ C.cartan) :
    ⁅CartanMatrix.serreE C.cartan i, C.negHalf hC a⁆ -
        C.negHalf hC ⁅CartanMatrix.serreE C.cartan i, a⁆ =
      ((C.d i : ℂ) / 2) •
        (C.invariantForm hC (CartanMatrix.serreE C.cartan i) a • CartanMatrix.serreH C.cartan i -
          C.invariantForm hC (CartanMatrix.serreH C.cartan i) a •
            CartanMatrix.serreE C.cartan i) := by
  have hα : (0 : I →₀ ℤ) < single i 1 :=
    lt_of_le_of_ne (single_nonneg.2 zero_le_one) (single_ne_zero.2 one_ne_zero).symm
  have hE : CartanMatrix.serreE C.cartan i ∈ C.rootSpace ((1 : ℤ) • single i 1) := by
    simpa using C.serreE_mem_rootSpace i
  refine C.rootSpace_induction (p := fun a => ⁅CartanMatrix.serreE C.cartan i, C.negHalf hC a⁆ -
    C.negHalf hC ⁅CartanMatrix.serreE C.cartan i, a⁆ = ((C.d i : ℂ) / 2) •
      (C.invariantForm hC (CartanMatrix.serreE C.cartan i) a • CartanMatrix.serreH C.cartan i -
        C.invariantForm hC (CartanMatrix.serreH C.cartan i) a • CartanMatrix.serreE C.cartan i))
    a (fun γ a ha => ?_) (by simp) (fun u v hu hv => by
      simp only [map_add, lie_add]
      linear_combination (norm := module) hu + hv)
  by_cases hγ0 : C.rootSpace γ = ⊥
  · rw [hγ0, Submodule.mem_bot] at ha
    simp [ha]
  have hl := C.lie_mem_rootSpace hC (C.serreE_mem_rootSpace i) ha
  obtain ⟨a1, a2, a3⟩ := C.negHalf_of_mem_rootSpace hC ha
  obtain ⟨c1, c2, c3⟩ := C.negHalf_of_mem_rootSpace hC hl
  have hH : γ ≠ 0 → C.invariantForm hC (CartanMatrix.serreH C.cartan i) a = 0 := fun h =>
    C.invariantForm_eq_zero hC (C.serreH_mem_rootSpace i) ha (by rwa [zero_add])
  have hEa : single i 1 + γ ≠ 0 → C.invariantForm hC (CartanMatrix.serreE C.cartan i) a = 0 :=
    fun h => C.invariantForm_eq_zero hC (C.serreE_mem_rootSpace i) ha h
  rcases eq_or_ne γ 0 with rfl | hne
  · rw [a2 rfl, c1 (by simp [hα]), hEa (by simp), lie_smul,
      ← lie_skew _ a, C.lie_eq_smul_of_mem_zero hC hE ha]
    module
  rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hγ0 with h | h
  · have hpos := lt_of_le_of_ne h hne.symm
    rw [a1 hpos, c1 (add_pos hα hpos), hEa (add_pos hα hpos).ne', hH hne]
    simp
  · have hneg := lt_of_le_of_ne h hne
    rw [a3 hneg, hH hne]
    rcases eq_or_ne (single i 1 + γ) 0 with h0 | h0
    · rw [c2 h0, C.lie_eq_smul_serreH hC hE
        (by rwa [one_zsmul, ← eq_neg_of_add_eq_zero_right h0])]
      module
    · rw [hEa h0]
      by_cases hb : C.rootSpace (single i 1 + γ) = ⊥
      · rw [hb, Submodule.mem_bot] at hl
        simp [hl]
      · rw [c3]
        · simp
        rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hb with h' | h'
        · exact absurd (single_add_eq_zero hne h h') h0
        · exact lt_of_le_of_ne h' h0

/-- The commutator of `ad (F i)` with `R`. -/
theorem lie_serreF_negHalf (i : I) (a : Matrix.ToLieAlgebra ℂ C.cartan) :
    ⁅CartanMatrix.serreF C.cartan i, C.negHalf hC a⁆ -
        C.negHalf hC ⁅CartanMatrix.serreF C.cartan i, a⁆ =
      ((C.d i : ℂ) / 2) •
        (C.invariantForm hC (CartanMatrix.serreF C.cartan i) a • CartanMatrix.serreH C.cartan i -
          C.invariantForm hC (CartanMatrix.serreH C.cartan i) a •
            CartanMatrix.serreF C.cartan i) := by
  have hα : -single i (1 : ℤ) < 0 := neg_lt_zero.2
    (lt_of_le_of_ne (single_nonneg.2 zero_le_one) (single_ne_zero.2 one_ne_zero).symm)
  have hF : CartanMatrix.serreF C.cartan i ∈ C.rootSpace ((-1 : ℤ) • single i 1) := by
    simpa using C.serreF_mem_rootSpace i
  refine C.rootSpace_induction (p := fun a => ⁅CartanMatrix.serreF C.cartan i, C.negHalf hC a⁆ -
    C.negHalf hC ⁅CartanMatrix.serreF C.cartan i, a⁆ = ((C.d i : ℂ) / 2) •
      (C.invariantForm hC (CartanMatrix.serreF C.cartan i) a • CartanMatrix.serreH C.cartan i -
        C.invariantForm hC (CartanMatrix.serreH C.cartan i) a • CartanMatrix.serreF C.cartan i))
    a (fun γ a ha => ?_) (by simp) (fun u v hu hv => by
      simp only [map_add, lie_add]
      linear_combination (norm := module) hu + hv)
  by_cases hγ0 : C.rootSpace γ = ⊥
  · rw [hγ0, Submodule.mem_bot] at ha
    simp [ha]
  have hl := C.lie_mem_rootSpace hC (C.serreF_mem_rootSpace i) ha
  obtain ⟨a1, a2, a3⟩ := C.negHalf_of_mem_rootSpace hC ha
  obtain ⟨c1, c2, c3⟩ := C.negHalf_of_mem_rootSpace hC hl
  have hH : γ ≠ 0 → C.invariantForm hC (CartanMatrix.serreH C.cartan i) a = 0 := fun h =>
    C.invariantForm_eq_zero hC (C.serreH_mem_rootSpace i) ha (by rwa [zero_add])
  have hFa : -single i 1 + γ ≠ 0 → C.invariantForm hC (CartanMatrix.serreF C.cartan i) a = 0 :=
    fun h => C.invariantForm_eq_zero hC (C.serreF_mem_rootSpace i) ha h
  rcases eq_or_ne γ 0 with rfl | hne
  · rw [a2 rfl, c3 (by simp [hα]), hFa (by simp), lie_smul,
      ← lie_skew _ a, C.lie_eq_smul_of_mem_zero hC hF ha]
    module
  rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hγ0 with h | h
  · have hpos := lt_of_le_of_ne h hne.symm
    rw [a1 hpos, hH hne, lie_zero]
    rcases eq_or_ne (-single i 1 + γ) 0 with h0 | h0
    · rw [c2 h0, C.lie_eq_smul_serreH hC hF (by
        rwa [neg_one_zsmul, ← eq_neg_of_add_eq_zero_right h0])]
      module
    · rw [hFa h0]
      by_cases hb : C.rootSpace (-single i 1 + γ) = ⊥
      · rw [hb, Submodule.mem_bot] at hl
        simp [hl]
      · rw [c1]
        · simp
        rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hb with h' | h'
        · exact lt_of_le_of_ne h' h0.symm
        · exact absurd (neg_single_add_eq_zero hne h h') h0
  · have hneg := lt_of_le_of_ne h hne
    rw [a3 hneg, c3 (Left.add_neg hα hneg), hFa (Left.add_neg hα hneg).ne, hH hne]
    simp

/-- The value of the cobracket at an element from the operator identity. -/
theorem lie_rMatrix_eq {x h : Matrix.ToLieAlgebra ℂ C.cartan} (c : ℂ)
    (hR : ∀ a, ⁅x, C.negHalf hC a⁆ - C.negHalf hC ⁅x, a⁆ =
      c • (C.invariantForm hC x a • h - C.invariantForm hC h a • x)) :
    ⁅x, C.rMatrix hC⁆ = c • (x ⊗ₜ h - h ⊗ₜ x) := by
  refine C.eq_of_pairTensor_eq hC fun a b => ?_
  have e := congrArg (fun t => C.invariantForm hC t b) (hR a)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e
  rw [C.pairTensor_lie, C.pairTensor_rMatrix, C.pairTensor_rMatrix, map_smul, map_sub,
    C.pairTensor_tmul, C.pairTensor_tmul, smul_eq_mul, ← lie_skew a x, map_neg, map_neg,
    LinearMap.neg_apply, ← lie_skew b x, map_neg, ← C.invariantForm_lie hC,
    ← lie_skew (C.negHalf hC a) x, map_neg, LinearMap.neg_apply, neg_neg,
    C.invariantForm_comm hC a, C.invariantForm_comm hC a h, C.invariantForm_comm hC b,
    C.invariantForm_comm hC b x]
  linear_combination e

/-- **The cobracket of the standard r-matrix at `E i`.** -/
theorem lie_serreE_rMatrix (i : I) :
    ⁅CartanMatrix.serreE C.cartan i, C.rMatrix hC⁆ = ((C.d i : ℂ) / 2) •
      (CartanMatrix.serreE C.cartan i ⊗ₜ CartanMatrix.serreH C.cartan i -
        CartanMatrix.serreH C.cartan i ⊗ₜ CartanMatrix.serreE C.cartan i) :=
  C.lie_rMatrix_eq hC _ (C.lie_serreE_negHalf hC i)

/-- **The cobracket of the standard r-matrix at `F i`.** -/
theorem lie_serreF_rMatrix (i : I) :
    ⁅CartanMatrix.serreF C.cartan i, C.rMatrix hC⁆ = ((C.d i : ℂ) / 2) •
      (CartanMatrix.serreF C.cartan i ⊗ₜ CartanMatrix.serreH C.cartan i -
        CartanMatrix.serreH C.cartan i ⊗ₜ CartanMatrix.serreF C.cartan i) :=
  C.lie_rMatrix_eq hC _ (C.lie_serreF_negHalf hC i)

end QuantumGroup.CartanDatum

end
