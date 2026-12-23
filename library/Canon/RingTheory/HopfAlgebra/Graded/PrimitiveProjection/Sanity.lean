import Canon.RingTheory.HopfAlgebra.Graded.PrimitiveProjection

open TensorProduct WithConv Coalgebra

namespace GradedBialgebra

section Primitive

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- Degenerate case: in a connected graded bialgebra (`A₀ = R · 1`) there are no primitives of
degree `0`. -/
theorem primitiveComponent_zero_eq_bot_of_connected (𝒜 : ℕ → Submodule R A)
    (h0 : 𝒜 0 = Submodule.span R {1}) : primitiveComponent 𝒜 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [primitiveComponent, Submodule.mem_inf, Coalgebra.mem_skewPrimitive,
    IsSkewPrimitiveElem, GroupLike.val_one] at hx
  rw [h0, Submodule.mem_span_singleton] at hx
  obtain ⟨⟨r, rfl⟩, hΔ⟩ := hx
  have h := congrArg (fun t ↦ TensorProduct.lid R A (counit.rTensor A t)) hΔ
  simp only [rTensor_counit_comul, map_add, LinearMap.rTensor_tmul, Bialgebra.counit_one,
    map_smul, lid_tmul, one_smul, smul_eq_mul, mul_one] at h
  rw [Submodule.mem_bot]
  simpa using h

/-- The square of a primitive `x ∈ Pₘ` lies in `P₂ₘ` exactly when `x ⊗ x + x ⊗ x = 0`. -/
theorem mul_self_mem_primitiveComponent_iff (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    {m : ℕ} {x : A} (hx : x ∈ primitiveComponent 𝒜 m) :
    x * x ∈ primitiveComponent 𝒜 (m + m) ↔ x ⊗ₜ[R] x + x ⊗ₜ[R] x = 0 := by
  simp only [primitiveComponent, Submodule.mem_inf, Coalgebra.mem_skewPrimitive,
    IsSkewPrimitiveElem, GroupLike.val_one] at hx ⊢
  have e : comul (R := R) (x * x) =
      (1 ⊗ₜ[R] (x * x) + (x * x) ⊗ₜ[R] 1) + (x ⊗ₜ[R] x + x ⊗ₜ[R] x) := by
    rw [Bialgebra.comul_mul, hx.2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    abel
  rw [e]
  exact ⟨fun h ↦ add_eq_left.mp h.2,
    fun h ↦ ⟨SetLike.GradedMul.mul_mem hx.1 hx.1, add_eq_left.mpr h⟩⟩

end Primitive

section Projection

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

private lemma primitiveProjection_of_mem [Algebra ℚ R] (𝒜 : ℕ → Submodule R A)
    [GradedBialgebra 𝒜] {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) :
    primitiveProjection 𝒜 x = (logTruncated 𝒜 n).ofConv x := by
  have := DirectSum.decomposeLinearEquiv_apply_coe 𝒜 n ⟨x, hx⟩
  simp only [primitiveProjection, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [this, DirectSum.toModule_lof]
  rfl

private lemma conv_apply_primitive (f g : WithConv (A →ₗ[R] A)) {x : A}
    (hx : comul (R := R) x = 1 ⊗ₜ[R] x + x ⊗ₜ[R] 1) :
    (f * g).ofConv x = f.ofConv 1 * g.ofConv x + f.ofConv x * g.ofConv 1 := by
  rw [LinearMap.convMul_apply, hx]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply]

private lemma pow_succ_apply_one (f : WithConv (A →ₗ[R] A)) (hf : f.ofConv 1 = 0) (j : ℕ) :
    (f ^ (j + 1)).ofConv 1 = 0 := by
  rw [pow_succ, LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply, hf, mul_zero]

private lemma pow_add_two_apply_primitive (f : WithConv (A →ₗ[R] A)) (hf : f.ofConv 1 = 0)
    (j : ℕ) {x : A} (hx : comul (R := R) x = 1 ⊗ₜ[R] x + x ⊗ₜ[R] 1) :
    (f ^ (j + 2)).ofConv x = 0 := by
  rw [pow_succ, conv_apply_primitive _ _ hx, pow_succ_apply_one f hf, hf, zero_mul, mul_zero,
    add_zero]

variable [Algebra ℚ R] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]

/-- `π` restricts to the identity on the primitives of positive degree: `π(x) = x` for
`x ∈ Pₙ`, `n > 0`. -/
theorem primitiveProjection_of_mem_primitiveComponent {n : ℕ} (hn : 0 < n) {x : A}
    (hx : x ∈ primitiveComponent 𝒜 n) : primitiveProjection 𝒜 x = x := by
  simp only [primitiveComponent, Submodule.mem_inf, Coalgebra.mem_skewPrimitive,
    IsSkewPrimitiveElem, GroupLike.val_one] at hx
  have hI1 : (positiveDegreeProjection 𝒜).ofConv 1 = 0 := by
    change (1 : A) - GradedAlgebra.proj 𝒜 0 1 = 0
    rw [GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem, sub_self]
  have hIx : (positiveDegreeProjection 𝒜).ofConv x = x := by
    change x - GradedAlgebra.proj 𝒜 0 x = x
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hx.1 hn.ne', sub_zero]
  rw [primitiveProjection_of_mem 𝒜 hx.1]
  simp only [logTruncated, ofConv_sum, LinearMap.sum_apply, ofConv_smul, LinearMap.smul_apply]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one (positiveDegreeProjection 𝒜), hIx]
    norm_num
  · intro k hk hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by simp at hk; omega⟩
    rw [pow_add_two_apply_primitive _ hI1 j hx.2, smul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h

/-- `π` kills the product of two commuting primitives of positive degree (a decomposable
element): `π(x y) = 0` for `x ∈ Pₘ`, `y ∈ Pₙ`, `m, n > 0`, `x y = y x`. -/
theorem primitiveProjection_mul_of_mem_primitiveComponent {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x y : A} (hx : x ∈ primitiveComponent 𝒜 m) (hy : y ∈ primitiveComponent 𝒜 n)
    (hxy : x * y = y * x) : primitiveProjection 𝒜 (x * y) = 0 := by
  simp only [primitiveComponent, Submodule.mem_inf, Coalgebra.mem_skewPrimitive,
    IsSkewPrimitiveElem, GroupLike.val_one] at hx hy
  have hmem : x * y ∈ 𝒜 (m + n) := SetLike.GradedMul.mul_mem hx.1 hy.1
  have hI1 : (positiveDegreeProjection 𝒜).ofConv 1 = 0 := by
    change (1 : A) - GradedAlgebra.proj 𝒜 0 1 = 0
    rw [GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem, sub_self]
  have hI : ∀ {k : ℕ}, k ≠ 0 → ∀ {z : A}, z ∈ 𝒜 k →
      (positiveDegreeProjection 𝒜).ofConv z = z := by
    intro k hk z hz
    change z - GradedAlgebra.proj 𝒜 0 z = z
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hz hk, sub_zero]
  have hΔ : comul (R := R) (x * y) =
      1 ⊗ₜ[R] (x * y) + y ⊗ₜ[R] x + x ⊗ₜ[R] y + (x * y) ⊗ₜ[R] 1 := by
    rw [Bialgebra.comul_mul, hx.2, hy.2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    abel
  have hpow : ∀ j : ℕ, (positiveDegreeProjection 𝒜 ^ (j + 2)).ofConv (x * y) =
      (positiveDegreeProjection 𝒜 ^ (j + 1)).ofConv y * x +
        (positiveDegreeProjection 𝒜 ^ (j + 1)).ofConv x * y := by
    intro j
    rw [pow_succ (positiveDegreeProjection 𝒜) (j + 1), LinearMap.convMul_apply, hΔ]
    simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply, hI1, mul_zero,
      pow_succ_apply_one _ hI1, zero_mul, hI hm.ne' hx.1, hI hn.ne' hy.1, zero_add, add_zero]
  rw [primitiveProjection_of_mem 𝒜 hmem]
  simp only [logTruncated, ofConv_sum, LinearMap.sum_apply, ofConv_smul, LinearMap.smul_apply]
  rw [← Finset.sum_subset (s₁ := {1, 2})]
  · rw [Finset.sum_pair (by norm_num), pow_one (positiveDegreeProjection 𝒜),
      hI (by omega) hmem, hpow 0, zero_add, pow_one (positiveDegreeProjection 𝒜),
      hI hm.ne' hx.1, hI hn.ne' hy.1, hxy, ← two_smul R (y * x), smul_smul, ← hxy]
    have h2 : algebraMap ℚ R ((-1) ^ (2 + 1) / ((2 : ℕ) : ℚ)) * 2 = -1 := by
      rw [(map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul]
      norm_num
    rw [h2]
    norm_num
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk hk12
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk12
    simp only [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [hpow (j + 1), pow_add_two_apply_primitive _ hI1 j hx.2,
      pow_add_two_apply_primitive _ hI1 j hy.2, zero_mul, zero_mul, add_zero, smul_zero]

end Projection

end GradedBialgebra

namespace GradedBialgebra

section PrimitiveAgreement

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- Agreement of the alias `Coalgebra.skewPrimitive R 1 1` with the source's primitive elements
of a bialgebra: `x` is primitive exactly when `Δ(x) = 1 ⊗ x + x ⊗ 1`.
Catalogue: qt-def-primitive-element-of-a-bialgebra-2. -/
theorem mem_skewPrimitive_one_one_iff {x : A} :
    x ∈ Coalgebra.skewPrimitive R (1 : GroupLike R A) 1 ↔
      comul (R := R) x = 1 ⊗ₜ[R] x + x ⊗ₜ[R] 1 := by
  simp only [Coalgebra.mem_skewPrimitive, IsSkewPrimitiveElem, GroupLike.val_one]

/-- The weight-system form of primitivity (Chmutov–Duzhin–Mostovoy §4.5.3) seen through the
pairing: for `x ∈ Coalgebra.skewPrimitive R 1 1`, evaluation at `x` obeys
`(f * g)(x) = f(1) g(x) + f(x) g(1)` for all functionals `f, g` on `A` under the convolution
product, evaluation at `1` being the counit (the unit `I₀`) of the dual.
Catalogue: qt-def-primitive-element-of-a-bialgebra-2. -/
theorem skewPrimitive_one_one_convMul_apply {x : A}
    (hx : x ∈ Coalgebra.skewPrimitive R (1 : GroupLike R A) 1) (f g : WithConv (A →ₗ[R] R)) :
    (f * g).ofConv x = f.ofConv 1 * g.ofConv x + f.ofConv x * g.ofConv 1 := by
  rw [mem_skewPrimitive_one_one_iff] at hx
  rw [LinearMap.convMul_apply, hx]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The weight-system form, seen through the pairing: evaluation at a primitive
`x ∈ Coalgebra.skewPrimitive R 1 1` vanishes on a convolution product `f * g` of two functionals
with `f(1) = g(1) = 0` (both factors ⸢nontrivial⸣).
Catalogue: qt-def-primitive-element-of-a-bialgebra-2. -/
theorem skewPrimitive_one_one_convMul_apply_eq_zero {x : A}
    (hx : x ∈ Coalgebra.skewPrimitive R (1 : GroupLike R A) 1) {f g : WithConv (A →ₗ[R] R)}
    (hf : f.ofConv 1 = 0) (hg : g.ofConv 1 = 0) : (f * g).ofConv x = 0 := by
  rw [skewPrimitive_one_one_convMul_apply hx, hf, hg, zero_mul, mul_zero, add_zero]

end PrimitiveAgreement

end GradedBialgebra
