import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic.Widening.Agreement

/-!
# Tests for the comultiplication on the free algebra `′f`

The comultiplication `r : ′f → ′f ⊗ ′f`: its values on `1`, on the generators `θ_i`, on the
products `θ_i θ_j` and on the squares `θ_i²`; multiplicativity for the twisted product of the
tensor square; uniqueness from the values on the generators; and an instance where it fails to be
multiplicative for the ordinary product.
-/

namespace QuantumGroup.LusztigComulSanity

open scoped TensorProduct

open FreeAlgebra GradedAlgebra

section Laws

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)

/-- The twisted product on tensors of homogeneous elements:
`(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q^{-|x₂|·|x₁'|} x₁x₁' ⊗ x₂x₂'`. -/
theorem twistedMul_tmul {x₁ x₂ x₁' x₂' : FreeAlgebra R I} {μ ν : I →₀ ℤ}
    (h₂ : x₂ ∈ weightSpace R I μ) (h₁' : x₁' ∈ weightSpace R I ν) :
    twistedMul β q (weightSpace R I) (weightSpace R I) (x₁ ⊗ₜ x₂) (x₁' ⊗ₜ x₂') =
      ((q ^ (-β μ ν) : Rˣ) : R) • ((x₁ * x₁') ⊗ₜ (x₂ * x₂')) :=
  twistedMul_tmul_of_mem β q _ _ h₂ h₁'

/-- The comultiplication sends `1` to `1 ⊗ 1`. -/
theorem comul_one : lusztigComul β q (1 : FreeAlgebra R I) = 1 ⊗ₜ 1 :=
  lusztigComul_one β q

/-- The comultiplication sends a generator `θ_i` to `θ_i ⊗ 1 + 1 ⊗ θ_i`. -/
theorem comul_ι (i : I) : lusztigComul β q (ι R i) = ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i :=
  lusztigComul_ι β q i

/-- The comultiplication is multiplicative for the twisted product on the tensor square. -/
theorem comul_mul (x y : FreeAlgebra R I) :
    lusztigComul β q (x * y) =
      twistedMul β q (weightSpace R I) (weightSpace R I) (lusztigComul β q x)
        (lusztigComul β q y) :=
  lusztigComul_mul β q x y

/-- The values on the generators fix the comultiplication: a linear map that sends `1` to
`1 ⊗ 1`, is multiplicative for the twisted product and sends each `θ_i` to `θ_i ⊗ 1 + 1 ⊗ θ_i`
is the comultiplication. -/
theorem comul_unique (φ : FreeAlgebra R I →ₗ[R] FreeAlgebra R I ⊗[R] FreeAlgebra R I)
    (h_one : φ 1 = 1 ⊗ₜ 1)
    (h_mul : ∀ x y, φ (x * y) =
      twistedMul β q (weightSpace R I) (weightSpace R I) (φ x) (φ y))
    (h_ι : ∀ i, φ (ι R i) = ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i) :
    φ = lusztigComul β q :=
  lusztigComul_unique β q φ h_one h_mul h_ι

omit [DecidableEq I] in
/-- A generator `θ_i` has weight `i`. -/
theorem ι_mem (i : I) : ι R i ∈ weightSpace R I (Finsupp.single i 1) :=
  Submodule.subset_span ⟨[i], by simp, by simp⟩

/-- The comultiplication on a product of two generators:
`r(θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^{-i·j} θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`. The twist enters in
the third term, where `θ_i` in the second factor moves past `θ_j` in the first. -/
theorem comul_ι_mul_ι (i j : I) :
    lusztigComul β q (ι R i * ι R j) =
      (ι R i * ι R j) ⊗ₜ 1 + ι R i ⊗ₜ ι R j +
        ((q ^ (-β (Finsupp.single i 1) (Finsupp.single j 1)) : Rˣ) : R) • (ι R j ⊗ₜ ι R i) +
        1 ⊗ₜ (ι R i * ι R j) := by
  have h1 : (1 : FreeAlgebra R I) ∈ weightSpace R I 0 := SetLike.GradedOne.one_mem
  rw [comul_mul, comul_ι, comul_ι]
  simp only [map_add, LinearMap.add_apply]
  rw [twistedMul_tmul β q h1 (ι_mem j), twistedMul_tmul β q h1 h1,
    twistedMul_tmul β q (ι_mem i) (ι_mem j), twistedMul_tmul β q (ι_mem i) h1]
  simp only [map_zero, LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul, mul_one,
    one_mul]
  abel

/-- The square of a generator: `r(θ_i²) = θ_i² ⊗ 1 + (1 + q^{-i·i}) θ_i ⊗ θ_i + 1 ⊗ θ_i²`. -/
theorem comul_ι_sq (i : I) :
    lusztigComul β q (ι R i * ι R i) =
      (ι R i * ι R i) ⊗ₜ 1 +
        (1 + ((q ^ (-β (Finsupp.single i 1) (Finsupp.single i 1)) : Rˣ) : R)) • (ι R i ⊗ₜ ι R i) +
        1 ⊗ₜ (ι R i * ι R i) := by
  rw [comul_ι_mul_ι, add_smul, one_smul]
  abel

end Laws

section Twist

variable {I : Type*} [DecidableEq I]

/-- The twist matters: for `q = 2` and a vertex `i` with `i · i = 2`, the comultiplication is not
multiplicative for the ordinary product of the tensor square. The coefficient of `θ_i ⊗ θ_i` in
`r(θ_i²)` is `1 + q⁻² = 5/4`, and in the ordinary square of `r(θ_i)` it is `2`. -/
theorem comul_ι_sq_ne_mul (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (i : I)
    (hβ : β (Finsupp.single i 1) (Finsupp.single i 1) = 2) (q : ℚˣ) (hq : (q : ℚ) = 2) :
    lusztigComul β q (ι ℚ i * ι ℚ i) ≠ lusztigComul β q (ι ℚ i) * lusztigComul β q (ι ℚ i) := by
  intro h
  have key := congrArg (fun t => TensorProduct.lid ℚ ℚ
    (TensorProduct.map (coeffGen (K := ℚ) i) (coeffGen (K := ℚ) i) t)) h
  have hqz : ((q ^ (-(2 : ℤ)) : ℚˣ) : ℚ) = 1 / 4 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, hq]
    norm_num
  simp only [comul_ι_sq, comul_ι, hβ, hqz, map_add, map_smul, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coeffGen_ι, coeffGen_one, coeffGen_ι_mul_ι, if_true, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, smul_eq_mul, mul_zero, add_zero,
    zero_add] at key
  norm_num at key

end Twist

end QuantumGroup.LusztigComulSanity

namespace FreeAlgebra.WeightSpaceSanity

/-!
# Tests for the weight grading of the free algebra `′f`

The weight spaces of the free algebra on generators `θ_i`: the weights of generators, words and
products; the direct sum decomposition; the weight spaces of weight `0` and `n i`; and the
decomposition map on generators, homogeneous elements and the sum of two generators.
-/

open FreeAlgebra DirectSum

section Laws

variable {R : Type*} [CommRing R] {I : Type*}

/-- A generator `θ_i` has weight `i`. -/
theorem ι_mem_weightSpace (i : I) : ι R i ∈ weightSpace R I (Finsupp.single i 1) :=
  Submodule.subset_span ⟨[i], by simp, by simp⟩

/-- The unit has weight `0`. -/
theorem one_mem_weightSpace : (1 : FreeAlgebra R I) ∈ weightSpace R I 0 :=
  SetLike.GradedOne.one_mem

/-- Weights add under multiplication. -/
theorem mul_mem_weightSpace {μ ν : I →₀ ℤ} {x y : FreeAlgebra R I} (hx : x ∈ weightSpace R I μ)
    (hy : y ∈ weightSpace R I ν) : x * y ∈ weightSpace R I (μ + ν) :=
  SetLike.GradedMul.mul_mem hx hy

variable [DecidableEq I]

/-- The weight of a word counts its letters: the coefficient of `i` is the number of times that
`i` occurs. -/
theorem wordWeight_apply (w : List I) (i : I) :
    (w.map fun j => Finsupp.single j (1 : ℤ)).sum i = w.count i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = i
    · simp [h]; ring
    · simp [h]

/-- A word `θ_{i₁} ⋯ θ_{iₙ}` has the weight that counts its letters. -/
theorem word_mem_weightSpace (w : List I) (ν : I →₀ ℤ) (hν : ∀ i, ν i = w.count i) :
    (w.map (ι R)).prod ∈ weightSpace R I ν :=
  Submodule.subset_span ⟨w, Finsupp.ext fun i => (wordWeight_apply w i).trans (hν i).symm, rfl⟩

/-- The free algebra is the direct sum of its weight spaces. -/
theorem weightSpace_isInternal : DirectSum.IsInternal (weightSpace R I) :=
  DirectSum.Decomposition.isInternal _

/-- An element that lies in two different weight spaces is zero. -/
theorem eq_zero_of_mem_weightSpace_of_ne {μ ν : I →₀ ℤ} (h : μ ≠ ν) {x : FreeAlgebra R I}
    (hμ : x ∈ weightSpace R I μ) (hν : x ∈ weightSpace R I ν) : x = 0 :=
  (DirectSum.decompose_of_mem_same _ hν).symm.trans (DirectSum.decompose_of_mem_ne _ hμ h)

/-- A weight with a negative coefficient has the zero weight space: the grading is by `ℕ[I]`. -/
theorem weightSpace_eq_bot_of_neg {ν : I →₀ ℤ} {i : I} (h : ν i < 0) : weightSpace R I ν = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨w, rfl, -⟩
  rw [wordWeight_apply] at h
  omega

/-- The weight space of weight `0` consists of the scalars. -/
theorem weightSpace_zero : weightSpace R I 0 = Submodule.span R {(1 : FreeAlgebra R I)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨w, hw, rfl⟩
    cases w with
    | nil => exact Submodule.subset_span (by simp)
    | cons j w =>
      have h := congrArg (fun ν : I →₀ ℤ => ν j) hw
      simp only [wordWeight_apply, Finsupp.zero_apply, List.count_cons_self] at h
      omega
  · rintro x rfl
    exact one_mem_weightSpace

/-- The weight space of weight `n i` is spanned by the power `θ_i ^ n`. -/
theorem weightSpace_single (i : I) (n : ℕ) :
    weightSpace R I (Finsupp.single i (n : ℤ)) = Submodule.span R {ι R i ^ n} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨w, hw, rfl⟩
    have hc : ∀ j, (w.count j : ℤ) = Finsupp.single i (n : ℤ) j := fun j => by
      rw [← hw, wordWeight_apply]
    have hall : ∀ j ∈ w, j = i := fun j hj => by
      by_contra hji
      have := hc j
      rw [Finsupp.single_apply, if_neg (Ne.symm hji)] at this
      have h1 : 0 < w.count j := List.count_pos_iff.2 hj
      omega
    have hw' : w = List.replicate n i := by
      have h1 := List.eq_replicate_of_mem hall
      have h2 := hc i
      rw [Finsupp.single_eq_same, h1, List.count_replicate_self] at h2
      rw [h1, Nat.cast_injective h2]
    rw [hw', List.map_replicate, List.prod_replicate]
    exact Submodule.subset_span rfl
  · rintro x rfl
    refine Submodule.subset_span ⟨List.replicate n i, Finsupp.ext fun j => ?_, by simp⟩
    rw [wordWeight_apply, Finsupp.single_apply, List.count_replicate]
    split_ifs <;> simp_all

/-- The decomposition sends a generator `θ_i` to itself, placed in weight `i`. -/
theorem weightDecompose_ι (i : I) :
    weightDecompose R I (ι R i) =
      DirectSum.of (fun ν => weightSpace R I ν) (Finsupp.single i 1)
        ⟨ι R i, ι_mem_weightSpace i⟩ :=
  lift_ι_apply _ i

/-- The decomposition sends an element of weight `ν` to itself, placed in weight `ν`. -/
theorem weightDecompose_of_mem {ν : I →₀ ℤ} {x : FreeAlgebra R I} (hx : x ∈ weightSpace R I ν) :
    weightDecompose R I x = DirectSum.of (fun ν => weightSpace R I ν) ν ⟨x, hx⟩ :=
  DirectSum.decompose_of_mem _ hx

/-- Every element is the sum of the components of its decomposition. -/
theorem coeAlgHom_weightDecompose (x : FreeAlgebra R I) :
    DirectSum.coeAlgHom (weightSpace R I) (weightDecompose R I x) = x :=
  DirectSum.Decomposition.left_inv (ℳ := weightSpace R I) x

/-- The decomposition of a family of homogeneous components is that family. -/
theorem weightDecompose_coeAlgHom (y : ⨁ ν, weightSpace R I ν) :
    weightDecompose R I (DirectSum.coeAlgHom (weightSpace R I) y) = y :=
  DirectSum.Decomposition.right_inv (ℳ := weightSpace R I) y

/-- The components of `θ_i + θ_j`, for `i ≠ j`: `θ_i` in weight `i`, `θ_j` in weight `j`, and
zero in every other weight. -/
theorem weightDecompose_ι_add_ι {i j : I} (h : i ≠ j) (ν : I →₀ ℤ) :
    ((weightDecompose R I (ι R i + ι R j) ν : weightSpace R I ν) : FreeAlgebra R I) =
      if ν = Finsupp.single i 1 then ι R i else if ν = Finsupp.single j 1 then ι R j else 0 := by
  have hij : (Finsupp.single i 1 : I →₀ ℤ) ≠ Finsupp.single j 1 := fun e =>
    h (Finsupp.single_left_injective one_ne_zero e)
  rw [map_add, weightDecompose_ι, weightDecompose_ι, DirectSum.add_apply, Submodule.coe_add]
  by_cases h₁ : ν = Finsupp.single i 1
  · subst h₁
    rw [if_pos rfl, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hij, Submodule.coe_zero,
      add_zero]
  · rw [if_neg h₁, DirectSum.of_eq_of_ne _ _ _ h₁, Submodule.coe_zero, zero_add]
    by_cases h₂ : ν = Finsupp.single j 1
    · subst h₂
      rw [if_pos rfl, DirectSum.of_eq_same]
    · rw [if_neg h₂, DirectSum.of_eq_of_ne _ _ _ h₂, Submodule.coe_zero]

/-- The sum `θ_i + θ_j` of two different generators lies in no weight space. -/
theorem ι_add_ι_notMem_weightSpace [Nontrivial R] {i j : I} (h : i ≠ j) (ν : I →₀ ℤ) :
    ι R i + ι R j ∉ weightSpace R I ν := fun hx => by
  have hij : (Finsupp.single i 1 : I →₀ ℤ) ≠ Finsupp.single j 1 := fun e =>
    h (Finsupp.single_left_injective one_ne_zero e)
  have key := fun μ => congrArg (fun y : ⨁ ν, weightSpace R I ν =>
    ((y μ : weightSpace R I μ) : FreeAlgebra R I)) (weightDecompose_of_mem hx)
  simp only [weightDecompose_ι_add_ι h] at key
  by_cases h₁ : ν = Finsupp.single i 1
  · have := key (Finsupp.single j 1)
    rw [if_neg (Ne.symm hij), if_pos rfl, DirectSum.of_eq_of_ne _ _ _ (h₁ ▸ Ne.symm hij),
      Submodule.coe_zero] at this
    exact ι_ne_zero j this
  · have := key (Finsupp.single i 1)
    rw [if_pos rfl, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h₁), Submodule.coe_zero] at this
    exact ι_ne_zero i this

end Laws

end FreeAlgebra.WeightSpaceSanity

namespace GradedAlgebra.TwistedMulSanity

/-!
# Tests for the twisted product on a tensor product of graded algebras

The product `(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q^{-|x₂|·|x₁'|} x₁x₁' ⊗ x₂x₂'`: it is associative with unit
`1 ⊗ 1`; each factor is a subalgebra; its values on the generators and on the words of the
tensor square `′f ⊗ ′f` of the free algebra; at `q = 1`, and for the zero form, it is the product
of the tensor product of algebras; for `q = 2` it is neither that product nor commutative on
`θ_i ⊗ 1` and `1 ⊗ θ_i`.
-/

open scoped TensorProduct

open FreeAlgebra GradedAlgebra QuantumGroup

section Laws

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)
  (𝒜 : (I →₀ ℤ) → Submodule R A) [GradedAlgebra 𝒜] (ℬ : (I →₀ ℤ) → Submodule R B)
  [GradedAlgebra ℬ]

/-- The twisted product is associative. -/
theorem twistedMul_mul_assoc (x y z : A ⊗[R] B) :
    twistedMul β q 𝒜 ℬ (twistedMul β q 𝒜 ℬ x y) z =
      twistedMul β q 𝒜 ℬ x (twistedMul β q 𝒜 ℬ y z) :=
  twistedMul_assoc β q 𝒜 ℬ x y z

/-- The tensor `1 ⊗ 1` is a unit of the twisted product on both sides. -/
theorem twistedMul_one_tmul_one (x : A ⊗[R] B) :
    twistedMul β q 𝒜 ℬ (1 ⊗ₜ 1) x = x ∧ twistedMul β q 𝒜 ℬ x (1 ⊗ₜ 1) = x :=
  ⟨twistedMul_one_left β q 𝒜 ℬ x, twistedMul_one_right β q 𝒜 ℬ x⟩

/-- No twist when the second factor of the left tensor is `1`:
`(a₁ ⊗ 1)(a₂ ⊗ b) = a₁a₂ ⊗ b`, for all `a₂`, homogeneous or not. -/
theorem twistedMul_tmul_one_left (a₁ a₂ : A) (b : B) :
    twistedMul β q 𝒜 ℬ (a₁ ⊗ₜ 1) (a₂ ⊗ₜ b) = (a₁ * a₂) ⊗ₜ b := by
  induction a₂ using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
  | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, mul_add, ha, ha']
  | homogeneous a =>
    rw [twistedMul_tmul_of_mem β q 𝒜 ℬ (SetLike.GradedOne.one_mem : (1 : B) ∈ ℬ 0) a.2]
    simp

/-- No twist when the first factor of the right tensor is `1`:
`(a ⊗ b₁)(1 ⊗ b₂) = a ⊗ b₁b₂`, for all `b₁`, homogeneous or not. -/
theorem twistedMul_one_tmul_right (a : A) (b₁ b₂ : B) :
    twistedMul β q 𝒜 ℬ (a ⊗ₜ b₁) (1 ⊗ₜ b₂) = a ⊗ₜ (b₁ * b₂) := by
  induction b₁ using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | add b b' hb hb' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, add_mul, hb, hb']
  | homogeneous b =>
    rw [twistedMul_tmul_of_mem β q 𝒜 ℬ b.2 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
    simp

/-- At `q = 1` the twisted product is the product of the tensor product of the two algebras. -/
theorem twistedMul_one_eq_mul (x y : A ⊗[R] B) : twistedMul β (1 : Rˣ) 𝒜 ℬ x y = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul a₁ b₁ =>
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
  | tmul a₂ b₂ =>
  induction b₁ using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | add b b' hb hb' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, add_mul, hb, hb']
  | homogeneous b =>
  induction a₂ using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
  | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, mul_add, ha, ha']
  | homogeneous a =>
    rw [twistedMul_tmul_of_mem β 1 𝒜 ℬ b.2 a.2, one_zpow, Units.val_one, one_smul,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- For the zero form the twisted product is the product of the tensor product of the two
algebras, whatever `q` is. -/
theorem twistedMul_zero_eq_mul (x y : A ⊗[R] B) :
    twistedMul (0 : LinearMap.BilinForm ℤ (I →₀ ℤ)) q 𝒜 ℬ x y = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul a₁ b₁ =>
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
  | tmul a₂ b₂ =>
  induction b₁ using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | add b b' hb hb' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, add_mul, hb, hb']
  | homogeneous b =>
  induction a₂ using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
  | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, mul_add, ha, ha']
  | homogeneous a =>
    rw [twistedMul_tmul_of_mem 0 q 𝒜 ℬ b.2 a.2, LinearMap.zero_apply, LinearMap.zero_apply,
      neg_zero, zpow_zero, Units.val_one, one_smul, Algebra.TensorProduct.tmul_mul_tmul]

end Laws

section Free

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)

/-- In `′f ⊗ ′f`, moving a generator of the second factor past a generator of the first costs the
twist: `(1 ⊗ θ_i)(θ_j ⊗ 1) = q^{-i·j} θ_j ⊗ θ_i`. -/
theorem twistedMul_one_tmul_ι_ι_tmul_one (i j : I) :
    twistedMul β q (weightSpace R I) (weightSpace R I) (1 ⊗ₜ ι R i) (ι R j ⊗ₜ 1) =
      ((q ^ (-β (Finsupp.single i 1) (Finsupp.single j 1)) : Rˣ) : R) • (ι R j ⊗ₜ ι R i) := by
  rw [twistedMul_tmul_of_mem β q _ _ (LusztigComulSanity.ι_mem i) (LusztigComulSanity.ι_mem j),
    one_mul, mul_one]

/-- In `′f ⊗ ′f`, in the other order there is no twist: `(θ_j ⊗ 1)(1 ⊗ θ_i) = θ_j ⊗ θ_i`. -/
theorem twistedMul_ι_tmul_one_one_tmul_ι (i j : I) :
    twistedMul β q (weightSpace R I) (weightSpace R I) (ι R j ⊗ₜ 1) (1 ⊗ₜ ι R i) =
      ι R j ⊗ₜ ι R i := by
  rw [twistedMul_one_tmul_right, one_mul]

/-- In `′f ⊗ ′f`, on words `w = θ_{i₁} ⋯ θ_{i_m}` and `w' = θ_{j₁} ⋯ θ_{j_n}` the twist is the
product over all pairs of letters: `(1 ⊗ w)(w' ⊗ 1) = q^{-∑ i_a·j_b} w' ⊗ w`. -/
theorem twistedMul_one_tmul_word_word_tmul_one (w w' : List I) :
    twistedMul β q (weightSpace R I) (weightSpace R I) (1 ⊗ₜ (w.map (ι R)).prod)
        ((w'.map (ι R)).prod ⊗ₜ 1) =
      ((q ^ (-((w.map fun i => (w'.map fun j =>
          β (Finsupp.single i 1) (Finsupp.single j 1)).sum).sum)) : Rˣ) : R) •
        ((w'.map (ι R)).prod ⊗ₜ (w.map (ι R)).prod) := by
  have hexp : β ((w.map fun i => Finsupp.single i (1 : ℤ)).sum)
      ((w'.map fun j => Finsupp.single j (1 : ℤ)).sum) =
      (w.map fun i => (w'.map fun j =>
        β (Finsupp.single i 1) (Finsupp.single j 1)).sum).sum := by
    have h1 : ∀ x : I →₀ ℤ, β x ((w'.map fun j => Finsupp.single j (1 : ℤ)).sum) =
        (w'.map fun j => β x (Finsupp.single j 1)).sum := fun x => by
      rw [map_list_sum, List.map_map]
      rfl
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih, h1, List.map_cons,
        List.sum_cons]
  have hw : (w.map (ι R)).prod ∈
      weightSpace R I ((w.map fun i => Finsupp.single i (1 : ℤ)).sum) :=
    Submodule.subset_span ⟨w, rfl, rfl⟩
  have hw' : (w'.map (ι R)).prod ∈
      weightSpace R I ((w'.map fun j => Finsupp.single j (1 : ℤ)).sum) :=
    Submodule.subset_span ⟨w', rfl, rfl⟩
  rw [twistedMul_tmul_of_mem β q _ _ hw hw', one_mul, mul_one, hexp]

end Free

section Twist

variable {I : Type*} [DecidableEq I]

/-- The twist matters: for `q = 2` and a vertex `i` with `i · i = 2`, the twisted product of
`1 ⊗ θ_i` and `θ_i ⊗ 1` is `1/4 • θ_i ⊗ θ_i`, and not their product `θ_i ⊗ θ_i` in the tensor
product of algebras. -/
theorem twistedMul_ne_mul (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (i : I)
    (hβ : β (Finsupp.single i 1) (Finsupp.single i 1) = 2) (q : ℚˣ) (hq : (q : ℚ) = 2) :
    twistedMul β q (weightSpace ℚ I) (weightSpace ℚ I) (1 ⊗ₜ ι ℚ i) (ι ℚ i ⊗ₜ 1) ≠
      (1 ⊗ₜ[ℚ] ι ℚ i : FreeAlgebra ℚ I ⊗[ℚ] FreeAlgebra ℚ I) * (ι ℚ i ⊗ₜ[ℚ] 1) := by
  intro h
  have key := congrArg (fun t => TensorProduct.lid ℚ ℚ
    (TensorProduct.map (coeffGen (K := ℚ) i) (coeffGen (K := ℚ) i) t)) h
  have hqz : ((q ^ (-(2 : ℤ)) : ℚˣ) : ℚ) = 1 / 4 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, hq]
    norm_num
  simp only [twistedMul_one_tmul_ι_ι_tmul_one, hβ, hqz, map_smul, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coeffGen_ι, if_true, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, smul_eq_mul] at key
  norm_num at key

/-- The twisted product is not commutative, even on `θ_i ⊗ 1` and `1 ⊗ θ_i`, which commute in the
tensor product of algebras: for `q = 2` and a vertex `i` with `i · i = 2`,
`(1 ⊗ θ_i)(θ_i ⊗ 1) = 1/4 • θ_i ⊗ θ_i` and `(θ_i ⊗ 1)(1 ⊗ θ_i) = θ_i ⊗ θ_i`. -/
theorem twistedMul_not_comm (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (i : I)
    (hβ : β (Finsupp.single i 1) (Finsupp.single i 1) = 2) (q : ℚˣ) (hq : (q : ℚ) = 2) :
    twistedMul β q (weightSpace ℚ I) (weightSpace ℚ I) (1 ⊗ₜ ι ℚ i) (ι ℚ i ⊗ₜ 1) ≠
      twistedMul β q (weightSpace ℚ I) (weightSpace ℚ I) (ι ℚ i ⊗ₜ 1) (1 ⊗ₜ ι ℚ i) := by
  rw [twistedMul_ι_tmul_one_one_tmul_ι]
  intro h
  refine twistedMul_ne_mul β i hβ q hq (h.trans ?_)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Twist

end GradedAlgebra.TwistedMulSanity
