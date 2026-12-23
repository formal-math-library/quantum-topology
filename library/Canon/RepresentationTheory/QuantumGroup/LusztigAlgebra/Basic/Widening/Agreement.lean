import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic

noncomputable section

namespace QuantumGroup

open scoped TensorProduct

open FreeAlgebra GradedAlgebra

section Twisted

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)
  (𝒜 : (I →₀ ℤ) → Submodule R A) [GradedAlgebra 𝒜] (ℬ : (I →₀ ℤ) → Submodule R B)
  [GradedAlgebra ℬ]

/-- Helper lemma: the twist on homogeneous elements, `b ⊗ a ↦ q^{-|b|·|a|} a ⊗ b`.
See more: Khovanov–Lauda I, formula (3.1). -/
theorem twistedBraid_of_mem {a : A} {b : B} {μ ν : I →₀ ℤ} (hb : b ∈ ℬ μ) (ha : a ∈ 𝒜 ν) :
    twistedBraid β q 𝒜 ℬ b a = ((q ^ (-β μ ν) : Rˣ) : R) • (a ⊗ₜ b) := by
  simp [twistedBraid, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hb,
    DirectSum.decompose_of_mem _ ha, ← DirectSum.lof_eq_of R]

/-- Helper lemma: the twisted product on pure tensors with homogeneous inner factors,
`(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q^{-|x₂|·|x₁'|} x₁x₁' ⊗ x₂x₂'`.
See more: Khovanov–Lauda I, formula (3.1). -/
theorem twistedMul_tmul_of_mem {a₁ a₂ : A} {b₁ b₂ : B} {μ ν : I →₀ ℤ} (hb : b₁ ∈ ℬ μ)
    (ha : a₂ ∈ 𝒜 ν) :
    twistedMul β q 𝒜 ℬ (a₁ ⊗ₜ b₁) (a₂ ⊗ₜ b₂) =
      ((q ^ (-β μ ν) : Rˣ) : R) • ((a₁ * a₂) ⊗ₜ (b₁ * b₂)) := by
  simp only [twistedMul, TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
    twistedBraid_of_mem β q 𝒜 ℬ hb ha, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The twisted product of formula (3.1) on `A ⊗ B` is associative, for every bilinear `β` and
every unit `q`. The source asserts this associativity.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, formula (3.1). -/
theorem twistedMul_assoc (x y z : A ⊗[R] B) :
    twistedMul β q 𝒜 ℬ (twistedMul β q 𝒜 ℬ x y) z =
      twistedMul β q 𝒜 ℬ x (twistedMul β q 𝒜 ℬ y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a₁ b₁ =>
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
  | tmul a₂ b₂ =>
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a₃ b₃ =>
  induction b₁ using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
  | add b b' hb hb' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hb, hb']
  | homogeneous b₁ =>
  induction a₂ using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  | add a a' ha ha' =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, ha']
  | homogeneous a₂ =>
  induction b₂ using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
  | add b b' hb hb' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hb, hb']
  | homogeneous b₂ =>
  induction a₃ using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
  | homogeneous a₃ =>
  rw [twistedMul_tmul_of_mem β q 𝒜 ℬ b₁.2 a₂.2, map_smul, LinearMap.smul_apply,
    twistedMul_tmul_of_mem β q 𝒜 ℬ (SetLike.mul_mem_graded b₁.2 b₂.2) a₃.2,
    twistedMul_tmul_of_mem β q 𝒜 ℬ b₂.2 a₃.2, map_smul,
    twistedMul_tmul_of_mem β q 𝒜 ℬ b₁.2 (SetLike.mul_mem_graded a₂.2 a₃.2), smul_smul,
    smul_smul, mul_assoc, mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3
  simp only [map_add, LinearMap.add_apply]
  ring

/-- `1 ⊗ 1` is a left unit of the twisted product of formula (3.1) on `A ⊗ B`. The source states
that `1 ⊗ 1` is the unit of this product.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, formula (3.1). -/
theorem twistedMul_one_left (x : A ⊗[R] B) : twistedMul β q 𝒜 ℬ (1 ⊗ₜ 1) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul a b =>
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
  | homogeneous a =>
  rw [twistedMul_tmul_of_mem β q 𝒜 ℬ (SetLike.GradedOne.one_mem : (1 : B) ∈ ℬ 0) a.2]
  simp

/-- `1 ⊗ 1` is a right unit of the twisted product of formula (3.1) on `A ⊗ B`. The source states
that `1 ⊗ 1` is the unit of this product.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, formula (3.1). -/
theorem twistedMul_one_right (x : A ⊗[R] B) : twistedMul β q 𝒜 ℬ x (1 ⊗ₜ 1) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
  | add b b' hb hb' => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hb, hb']
  | homogeneous b =>
  rw [twistedMul_tmul_of_mem β q 𝒜 ℬ b.2 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
  simp

end Twisted

section Comul

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)

/-- Helper lemma: the left twisted multiplication by `r(x)` is the operator that the definition of
`r` attaches to `x`. -/
theorem lift_apply_eq_twistedMul_lusztigComul (x : FreeAlgebra R I)
    (v : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    (lift R (A := Module.End R (FreeAlgebra R I ⊗[R] FreeAlgebra R I)) fun i =>
      twistedMul β q (weightSpace R I) (weightSpace R I) (ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i)) x v =
      twistedMul β q (weightSpace R I) (weightSpace R I) (lusztigComul β q x) v := by
  induction x using FreeAlgebra.induction generalizing v with
  | grade0 r =>
    simp only [lusztigComul, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.commutes, LinearMap.applyₗ_apply_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, twistedMul_one_left]
  | grade1 i =>
    simp only [lusztigComul, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      lift_ι_apply, LinearMap.applyₗ_apply_apply, twistedMul_one_right]
  | mul a b ha hb =>
    have hab : lusztigComul β q (a * b) =
        twistedMul β q (weightSpace R I) (weightSpace R I) (lusztigComul β q a)
          (lusztigComul β q b) := by
      change (lift R (A := Module.End R (FreeAlgebra R I ⊗[R] FreeAlgebra R I)) fun i =>
        twistedMul β q (weightSpace R I) (weightSpace R I) (ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i)) (a * b)
          (1 ⊗ₜ 1) = _
      rw [map_mul, Module.End.mul_apply, ha, hb, twistedMul_one_right]
    rw [map_mul, Module.End.mul_apply, hb, ha, hab, twistedMul_assoc]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, map_add,
      LinearMap.add_apply]

/-- Lusztig's `r` is multiplicative for the twisted product of formula (3.1):
`r(xy) = r(x) r(y)`, for every bilinear `β` and every unit `q`. In the source, `r` is an algebra
homomorphism into `′f ⊗ ′f`, where `′f ⊗ ′f` carries the twisted product.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem lusztigComul_mul (x y : FreeAlgebra R I) :
    lusztigComul β q (x * y) =
      twistedMul β q (weightSpace R I) (weightSpace R I) (lusztigComul β q x)
        (lusztigComul β q y) := by
  rw [← lift_apply_eq_twistedMul_lusztigComul]
  change (lift R (A := Module.End R (FreeAlgebra R I ⊗[R] FreeAlgebra R I)) fun i =>
    twistedMul β q (weightSpace R I) (weightSpace R I) (ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i)) (x * y)
      (1 ⊗ₜ 1) = _
  rw [map_mul, Module.End.mul_apply]
  rfl

/-- Lusztig's `r` sends `1` to `1 ⊗ 1`, the unit of the twisted product (an algebra homomorphism
is unital).
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem lusztigComul_one : lusztigComul β q (1 : FreeAlgebra R I) = 1 ⊗ₜ 1 := by
  simp only [lusztigComul, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    map_one, LinearMap.applyₗ_apply_apply, Module.End.one_apply]

/-- Lusztig's `r` on a generator: `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem lusztigComul_ι (i : I) : lusztigComul β q (ι R i) = ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i := by
  simp only [lusztigComul, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    lift_ι_apply, LinearMap.applyₗ_apply_apply, twistedMul_one_right]

/-- Uniqueness of Lusztig's `r`: a linear map `′f → ′f ⊗ ′f` that sends `1` to `1 ⊗ 1`, is
multiplicative for the twisted product of formula (3.1) and sends `θ_i` to `θ_i ⊗ 1 + 1 ⊗ θ_i`
is `r`. These are the properties by which the source characterises `r`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem lusztigComul_unique (φ : FreeAlgebra R I →ₗ[R] FreeAlgebra R I ⊗[R] FreeAlgebra R I)
    (h_one : φ 1 = 1 ⊗ₜ 1)
    (h_mul : ∀ x y, φ (x * y) =
      twistedMul β q (weightSpace R I) (weightSpace R I) (φ x) (φ y))
    (h_ι : ∀ i, φ (ι R i) = ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i) :
    φ = lusztigComul β q := by
  ext x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h_one, lusztigComul_one]
  | grade1 i => rw [h_ι, lusztigComul_ι]
  | mul a b ha hb => rw [h_mul, lusztigComul_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Comul

section Coeff

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]

/-- `coeffGen i` on a generator: the coefficient of `θ_i` in `θ_j` is `δ_ij`. The functional is an
auxiliary device of this library and does not appear in the source. In the source, the form's
value on a pair of generators carries the factor `(1 − q_i²)⁻¹`; here that factor is supplied
by the definition of the form.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem coeffGen_ι (i j : I) : coeffGen (K := K) i (ι K j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [coeffGen, h]

/-- `coeffGen i` vanishes at `1`: the coefficient of `θ_i` in `1` is `0`. An auxiliary device of
this library; the print does not print it.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem coeffGen_one (i : I) : coeffGen (K := K) i 1 = 0 := by simp [coeffGen]

/-- Helper lemma: the first component of the dual-number lift behind `coeffGen i` is the
augmentation `ε` (the constant term). -/
theorem fst_lift_eq_algebraMapInv (i : I) (x : FreeAlgebra K I) :
    TrivSqZeroExt.fst
        ((lift K fun j => if j = i then (DualNumber.eps : DualNumber K) else 0) x) =
      algebraMapInv (R := K) (X := I) x := by
  have h : (TrivSqZeroExt.fstHom K K K).comp
      (lift K fun j => if j = i then (DualNumber.eps : DualNumber K) else 0) =
      algebraMapInv (R := K) (X := I) := by
    ext j
    by_cases h : j = i <;> simp [h, algebraMapInv]
  exact AlgHom.congr_fun h x

/-- `coeffGen i` is an `ε`-derivation, `ε` the augmentation (constant term):
`coeffGen i (x y) = coeffGen i x · ε(y) + ε(x) · coeffGen i y`. An auxiliary device of this
library; the print does not print it.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem coeffGen_mul (i : I) (x y : FreeAlgebra K I) :
    coeffGen i (x * y) =
      coeffGen i x * algebraMapInv (R := K) (X := I) y +
        algebraMapInv (R := K) (X := I) x * coeffGen i y := by
  simp only [coeffGen, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, fst_lift_eq_algebraMapInv]
  ring

/-- `coeffGen k` vanishes on two-letter words: the coefficient of `θ_k` in `θ_aθ_b` is `0`. An
auxiliary device of this library; the print does not print it.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem coeffGen_ι_mul_ι (k a b : I) : coeffGen (K := K) k (ι K a * ι K b) = 0 := by
  rw [coeffGen_mul]
  simp [algebraMapInv]

/-- Characterisation of `coeffGen i`: a linear functional on `′f` with value `δ_ij` on `θ_j` that
is an `ε`-derivation (`f(xy) = f(x) ε(y) + ε(x) f(y)`) is `coeffGen i`, the coefficient of `θ_i`.
The functional is an auxiliary device of this library, used in `ρ_i = (coeffGen i ⊗ id) ∘ r`
inside the form; the print does not print it.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem coeffGen_unique (i : I) (f : FreeAlgebra K I →ₗ[K] K)
    (h_ι : ∀ j, f (ι K j) = if j = i then 1 else 0)
    (h_mul : ∀ x y, f (x * y) =
      f x * algebraMapInv (R := K) (X := I) y + algebraMapInv (R := K) (X := I) x * f y) :
    f = coeffGen i := by
  have h1 : f 1 = 0 := by
    have := h_mul 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  ext x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, coeffGen_one]
  | grade1 j => rw [h_ι, coeffGen_ι]
  | mul a b ha hb => rw [h_mul, coeffGen_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Coeff

section Form

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Kˣ)

/-- The form's recursion in its second argument. This is the case `y = θ_i` of the source's
product rule in the second argument (see `lusztigBilinForm_mul_right`):
`(x, θ_i y) = c_i (ρ_i x, y)` for all `x`, `y`. Here `c_i = (1 - q^{β(i,i)})⁻¹` is the value of
`(θ_i, θ_j)` at `i = j`, and `ρ_i x = (coeffGen i ⊗ id) (r x)` is the `θ_i ⊗ –` component of
`r(x)`, with `K ⊗ ′f` read as `′f`. No hypothesis on `β` or `q`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered. -/
theorem lusztigBilinForm_ι_mul (i : I) (x y : FreeAlgebra K I) :
    lusztigBilinForm β q x (ι K i * y) =
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ •
        lusztigBilinForm β q
          (TensorProduct.lid K (FreeAlgebra K I)
            ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q x))) y := by
  simp only [lusztigBilinForm, LinearMap.flip_apply, LinearMap.compr₂_apply,
    LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul, lift_ι_apply,
    LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul,
    MulOpposite.unop_op, Module.End.mul_apply, LinearMap.smul_apply, map_smul]

end Form

end QuantumGroup
