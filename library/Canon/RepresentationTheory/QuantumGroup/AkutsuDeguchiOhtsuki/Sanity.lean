/-
Tests for Yang–Baxter operators, Turaev's invariant and the Akutsu–Deguchi–Ohtsuki
representation.
-/
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleFlipOperators
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleJonesFamily
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleJonesEnhanced
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleAlexander
import Canon.Lemmas.AkutsuDeguchiOhtsuki.Representation
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.FreeStrand
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.StrandMoves
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.Lemmas.YangBaxter.AlexanderOperator
import Canon.Topology.Knot.Braid.SigmaRelations

/-!
# Tests for Yang–Baxter operators

* The flip `x ⊗ y ↦ y ⊗ x` and the twisted flips `x ⊗ y ↦ y ⊗ g x` are Yang–Baxter operators over
  every commutative ring; the inverse of a Yang–Baxter operator is one.
* The Jones R-matrix with the entries `t`, `t - t⁻³`, `t⁻¹` is a Yang–Baxter operator on
  `K² ⊗ K²` for every field `K` and every `t ≠ 0`; over the complex numbers, at a root of unity,
  it is one that is not its own inverse.
* Non-examples: an automorphism of the shape of the Jones R-matrix with another middle entry; the
  automorphism `g ⊗ id` for the exchange `g` of the two coordinates of the plane.
* In coordinates of `K² ⊗ K²` the condition is the Yang–Baxter equation between `8 × 8`
  matrices.
-/

namespace AkutsuDeguchiOhtsukiSanity

open TensorProduct
open AkutsuDeguchiOhtsukiJonesFamilyExample

/-! ### Yang–Baxter operators -/

/-- The flip `x ⊗ y ↦ y ⊗ x` is a Yang–Baxter operator, for every module over a commutative
ring: both sides of the equation send `x ⊗ y ⊗ z` to `z ⊗ y ⊗ x`. -/
theorem isYangBaxterOperator_comm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    IsYangBaxterOperator (TensorProduct.comm K V V) := by
  unfold IsYangBaxterOperator
  ext x y z
  simp [LinearEquiv.conj_apply]

/-- The twisted flip `x ⊗ y ↦ y ⊗ g x`, for an automorphism `g` of the module, is a
Yang–Baxter operator: both sides of the equation send `x ⊗ y ⊗ z` to `z ⊗ g y ⊗ g (g x)`. -/
theorem isYangBaxterOperator_comm_trans_congr {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (g : V ≃ₗ[K] V) :
    IsYangBaxterOperator
      ((TensorProduct.comm K V V).trans (TensorProduct.congr (LinearEquiv.refl K V) g)) := by
  unfold IsYangBaxterOperator
  ext x y z
  simp [LinearEquiv.conj_apply]

/-- The inverse of a Yang–Baxter operator is a Yang–Baxter operator. -/
theorem isYangBaxterOperator_symm {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V} (h : IsYangBaxterOperator R) :
    IsYangBaxterOperator R.symm := by
  unfold IsYangBaxterOperator at h ⊢
  have hA : (TensorProduct.assoc K V V V).conj (R.symm.toLinearMap.rTensor V) *
      (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) = 1 := by
    ext x y z
    simp [LinearEquiv.conj_apply]
  have hA' : (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
      (TensorProduct.assoc K V V V).conj (R.symm.toLinearMap.rTensor V) = 1 := by
    ext x y z
    simp [LinearEquiv.conj_apply]
  have hB : R.symm.toLinearMap.lTensor V * R.toLinearMap.lTensor V = 1 := by
    ext x y z
    simp
  have hB' : R.toLinearMap.lTensor V * R.symm.toLinearMap.lTensor V = 1 := by
    ext x y z
    simp
  generalize (TensorProduct.assoc K V V V).conj (R.symm.toLinearMap.rTensor V) = a' at *
  generalize (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) = a at *
  generalize R.symm.toLinearMap.lTensor V = b' at *
  generalize R.toLinearMap.lTensor V = b at *
  calc a' * b' * a' = a' * b' * a' * (b * a * b) * (b' * a' * b') := by
        simp only [mul_assoc]
        rw [← mul_assoc b b', hB', one_mul, ← mul_assoc a a', hA', one_mul, hB', mul_one]
    _ = a' * b' * a' * (a * b * a) * (b' * a' * b') := by rw [h]
    _ = b' * a' * b' := by
        simp only [mul_assoc]
        rw [← mul_assoc a' a, hA, one_mul, ← mul_assoc b' b, hB, one_mul, ← mul_assoc a' a, hA,
          one_mul]

/-- Non-example: on the plane `ℚ × ℚ`, with `g` the exchange of the two coordinates, the
automorphism `g ⊗ id` of the tensor square is not a Yang–Baxter operator: the two sides of the
equation send `x ⊗ y ⊗ z` to `x ⊗ g y ⊗ z` and to `g x ⊗ y ⊗ z`. -/
theorem not_isYangBaxterOperator_congr_prodComm :
    ¬ IsYangBaxterOperator
      (TensorProduct.congr (LinearEquiv.prodComm ℚ ℚ ℚ) (LinearEquiv.refl ℚ (ℚ × ℚ))) := by
  unfold IsYangBaxterOperator
  intro h
  have h1 := congrArg (fun f : Module.End ℚ ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) =>
    TensorProduct.lid ℚ ℚ (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ)
      ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ))
      (f ((1, 0) ⊗ₜ ((1, 0) ⊗ₜ (1, 0)))))) h
  simp [LinearEquiv.conj_apply] at h1

/-- Example: for every field `K` and every `t ≠ 0`, the Jones R-matrix `R_t` of the plane
`K²`, with the entries `t` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, `t - t⁻³` on `e₀ ⊗ e₁` and `t⁻¹` at the
two places that exchange `e₀ ⊗ e₁` and `e₁ ⊗ e₀`, is a Yang–Baxter operator. -/
theorem isYangBaxterOperator_jonesR {K : Type*} [Field K] (t : Kˣ) :
    IsYangBaxterOperator (jonesFamilyR t) :=
  isYangBaxterOperator_jonesFamilyR t

/-- The Jones R-matrix is not a multiple of the identity. -/
theorem jonesR_ne_smul_one {K : Type*} [Field K] (t : Kˣ) (c : K) :
    (jonesFamilyR t).toLinearMap ≠ c • 1 :=
  jonesFamilyR_ne_smul_one t c

/-- Over the complex numbers, the source's ground field, there is a Yang–Baxter operator on
`ℂ² ⊗ ℂ²` that is not its own inverse: the Jones R-matrix at `t = exp(π√-1/3)`. -/
theorem exists_isYangBaxterOperator_complex_ne_symm :
    ∃ R : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
      IsYangBaxterOperator R ∧ R ≠ R.symm :=
  exists_isYangBaxterOperator_ne_symm_complex

/-- Non-example, a near miss: the automorphism of `K² ⊗ K²` of the shape of the Jones
R-matrix, whose middle entry `x` is neither `0` nor `t - t⁻³`, is not a Yang–Baxter operator. -/
theorem not_isYangBaxterOperator_shape {K : Type*} [Field K] (t : Kˣ) (x : K) (hx0 : x ≠ 0)
    (hx : x ≠ (t : K) - (t : K)⁻¹ ^ 3) : ¬ IsYangBaxterOperator (shapeR t x) :=
  not_isYangBaxterOperator_shapeR t x hx0 hx

/-- In coordinates: an automorphism `R` of `K² ⊗ K²` is a Yang–Baxter operator exactly when
its matrix `M` in the basis `e_i ⊗ e_j` satisfies the Yang–Baxter equation
`(M ⊗ 1)(1 ⊗ M)(M ⊗ 1) = (1 ⊗ M)(M ⊗ 1)(1 ⊗ M)` between `8 × 8` matrices, where `M ⊗ 1` has
the entry `M_{(i,j),(i',j')} δ_{k,k'}` at `(i, j, k), (i', j', k')` and `1 ⊗ M` is the Kronecker
product. -/
theorem isYangBaxterOperator_iff_matrix {K : Type*} [Field K]
    (R : V K ⊗[K] V K ≃ₗ[K] V K ⊗[K] V K) :
    IsYangBaxterOperator R ↔
      oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) =
        twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) :=
  isYangBaxterOperator_iff_toMatrix R

/-!
### The representation `F(p)` of Akutsu, Deguchi and Ohtsuki

Throughout, `f_i` is the basis vector `Pi.single i 1` of `ℂ^N`, and `X`, `Y`, `K` are the
images of the generators `E`, `F`, `kHalf` of `QuantumSl2.UqTilde s`, `s = exp(π√-1/N)`, whose
relations are those of the source for `X`, `Y`, `K`.

* The source's formulas: `X f_{i+1} = √([2p - i][i + 1]) f_i`, `X f_0 = 0`,
  `Y f_i = √([2p - i][i + 1]) f_{i+1}`, `Y f_{N-1} = 0`, `K f_i = s^{p-i} f_i`.
* Properties: `X^N = 0`, `Y^N = 0`, `K^{2N} = exp(2π√-1 p)`; the quantum Casimir element acts
  by `(s^{2p+1} + s^{-2p-1})/(s - s⁻¹)²`.
* The source's example `p = (N - 1)/2`: there `X f_{i+1} = [i + 1] f_i` and
  `Y f_i = [i + 1] f_{i+1}` with the positive numbers `[i + 1]`, so `Y f_0 = f_1`.
* At `p = 0` the vector `f_0` is killed by `X` and `Y` and fixed by `K`: the line that it spans
  is a subrepresentation, and `F(0)` is not irreducible.
* Another choice of the square roots gives the same operators in a basis `± f_i`.
-/

section Representation

open AkutsuDeguchiOhtsuki QuantumSl2

/-- The source's formula for `X`: `X f_{i+1} = √([2p - i][i + 1]) f_i` for `i + 1 < N`, and
`X f_0 = 0`, so that `f_0` is a highest weight vector. -/
theorem representation_gen_E_single :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ),
      (∀ (i : ℕ) (h : i + 1 < N),
        representation N hN p (UqTilde.gen _ HalfLetter.E)
            (Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) =
          (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) •
            Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) ∧
        representation N hN p (UqTilde.gen _ HalfLetter.E)
          (Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ)) = 0 := by
  intro N hN p
  rw [representation_gen_E]
  exact ⟨fun i h => raising_single_succ N p i h, raising_single_zero N p (by omega)⟩

/-- The source's formula for `Y`: `Y f_i = √([2p - i][i + 1]) f_{i+1}` for `i + 1 < N`, and
`Y f_{N-1} = 0`. -/
theorem representation_gen_F_single :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ),
      (∀ (i : ℕ) (h : i + 1 < N),
        representation N hN p (UqTilde.gen _ HalfLetter.F)
            (Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) =
          (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) •
            Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) ∧
        representation N hN p (UqTilde.gen _ HalfLetter.F)
          (Pi.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℂ)) = 0 := by
  intro N hN p
  rw [representation_gen_F]
  exact ⟨fun i h => lowering_single N p i h,
    lowering_single_last N p ⟨N - 1, by omega⟩ (by simp only; omega)⟩

/-- The source's formula for `K`: `K f_i = s^{p-i} f_i`; and the generator `kHalfInv` acts by
the inverse of `K`. -/
theorem representation_gen_kHalf_single :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ) (i : Fin N),
      representation N hN p (UqTilde.gen _ HalfLetter.kHalf) (Pi.single i (1 : ℂ)) =
          sPow N (p - (i : ℕ)) • Pi.single i (1 : ℂ) ∧
        representation N hN p (UqTilde.gen _ HalfLetter.kHalfInv)
            (representation N hN p (UqTilde.gen _ HalfLetter.kHalf) (Pi.single i (1 : ℂ))) =
          Pi.single i (1 : ℂ) := by
  intro N hN p i
  rw [representation_gen_kHalf, representation_gen_kHalfInv]
  exact ⟨cartan_single N p i, (cartan N p).symm_apply_apply _⟩

/-- Property: `X^N = 0` and `Y^N = 0`. -/
theorem representation_gen_pow_eq_zero :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ),
      representation N hN p (UqTilde.gen _ HalfLetter.E) ^ N = 0 ∧
        representation N hN p (UqTilde.gen _ HalfLetter.F) ^ N = 0 := by
  intro N hN p
  rw [representation_gen_E, representation_gen_F]
  exact ⟨raising_pow_self N p, lowering_pow_self N p⟩

/-- Property: `K^{2N}` is the scalar `s^{2Np} = exp(2π√-1 p)`. -/
theorem representation_gen_kHalf_pow :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ),
      representation N hN p (UqTilde.gen _ HalfLetter.kHalf) ^ (2 * N) =
        Complex.exp (2 * Real.pi * Complex.I * p) • (1 : Module.End ℂ (Fin N → ℂ)) := by
  intro N hN p
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [representation_gen_kHalf, cartan_pow_two_mul N (by omega) p, sPow]
  congr 2
  field_simp

/-- Value: the quantum Casimir element `EF + (s⁻¹K² + sK⁻²)/(s - s⁻¹)²` of
`QuantumSl2.UqTilde s` acts on `F(p)` by the scalar `(s^{2p+1} + s^{-2p-1})/(s - s⁻¹)²`. -/
theorem representation_casimir :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ),
      representation N hN p (UqTilde.casimir _) =
        ((sPow N (2 * p + 1) + sPow N (-(2 * p + 1))) / (sPow N 1 - sPow N (-1)) ^ 2) •
          (1 : Module.End ℂ (Fin N → ℂ)) :=
  AkutsuDeguchiOhtsuki.representation_casimir

/-- The source's example `F((N - 1)/2)`: the square roots are the positive numbers `[i + 1]`,
so `X f_{i+1} = [i + 1] f_i` and `Y f_i = [i + 1] f_{i+1}` for `i + 1 < N`. -/
theorem representation_half_single :
    ∀ (N : ℕ) (hN : 2 ≤ N) (i : ℕ) (h : i + 1 < N),
      representation N hN (((N : ℂ) - 1) / 2) (UqTilde.gen _ HalfLetter.E)
            (Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) =
          qBracket N (i + 1) • Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ) ∧
        representation N hN (((N : ℂ) - 1) / 2) (UqTilde.gen _ HalfLetter.F)
            (Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) =
          qBracket N (i + 1) • Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ) := by
  intro N hN i h
  rw [representation_gen_E, representation_gen_F, raising_single_succ, lowering_single _ _ i h,
    cpow_half_qBracket_mul N hN i h]
  exact ⟨rfl, rfl⟩

/-- In the source's example `F((N - 1)/2)` the vector `f_0` is not killed by `Y`:
`Y f_0 = f_1`. -/
theorem representation_half_gen_F_single_zero :
    ∀ (N : ℕ) (hN : 2 ≤ N),
      representation N hN (((N : ℂ) - 1) / 2) (UqTilde.gen _ HalfLetter.F)
          (Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ)) =
        Pi.single (⟨1, by omega⟩ : Fin N) (1 : ℂ) := by
  intro N hN
  have h := (representation_half_single N hN 0 (by omega)).2
  have h1 : qBracket N (((0 : ℕ) : ℂ) + 1) = 1 := by
    rw [Nat.cast_zero, zero_add, AkutsuDeguchiOhtsuki.qBracket_one hN]
  rw [h1, one_smul] at h
  exact h

/-- Something that fails: `F(0)` is not irreducible. Its vector `f_0` is killed by `X` and by
`Y` and fixed by `K`, so it spans a subrepresentation of dimension `1` in a space of dimension
`N ≥ 2`. -/
theorem representation_zero_single_zero :
    ∀ (N : ℕ) (hN : 2 ≤ N),
      representation N hN 0 (UqTilde.gen _ HalfLetter.E)
          (Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ)) = 0 ∧
        representation N hN 0 (UqTilde.gen _ HalfLetter.F)
          (Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ)) = 0 ∧
        representation N hN 0 (UqTilde.gen _ HalfLetter.kHalf)
            (Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ)) =
          Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℂ) := by
  intro N hN
  rw [representation_gen_E, representation_gen_F, representation_gen_kHalf]
  refine ⟨raising_single_zero N 0 (by omega), lowering_zero_single_zero N (by omega), ?_⟩
  rw [LinearEquiv.coe_coe, cartan_single]
  simp only [Nat.cast_zero, sub_zero, AkutsuDeguchiOhtsuki.sPow_zero, one_smul]

/-- The choice of the square roots is harmless. Let `r_i` be any numbers with
`r_i² = [2p - i][i + 1]`. Then there are signs `d_i`, each `1` or `-1`, such that in the basis
`d_i f_i` the operators have the coefficients `r_i`:
`X (d_{i+1} f_{i+1}) = r_i d_i f_i` and `Y (d_i f_i) = r_i d_{i+1} f_{i+1}`; the vectors
`d_i f_i` are again eigenvectors of `K` for `s^{p-i}`. -/
theorem representation_of_sq_eq :
    ∀ (N : ℕ) (hN : 2 ≤ N) (p : ℂ) (r : ℕ → ℂ),
      (∀ i, r i ^ 2 = qBracket N (2 * p - i) * qBracket N (i + 1)) →
      ∃ d : ℕ → ℂ, (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ (i : ℕ) (h : i + 1 < N),
        representation N hN p (UqTilde.gen _ HalfLetter.E)
            (d (i + 1) • Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) =
          r i • d i • Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ) ∧
        representation N hN p (UqTilde.gen _ HalfLetter.F)
            (d i • Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) =
          r i • d (i + 1) • Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ) := by
  intro N hN p r hr
  refine ⟨rootSign N p r, rootSign_eq_one_or N p r, fun i h => ?_⟩
  rw [representation_gen_E, representation_gen_F]
  exact raising_lowering_rootSign N p r hr i h

end Representation

/-!
# Tests for the Alexander-type invariant `T_{S,1}`

* `TensorPower.partialTraceToOne`: its values on tensor products of endomorphisms and on the
  identity, the trace, the first tensor factor as the one that stays, the formula in a basis and
  in the standard basis of `ℂ^N`, the flip of two factors, and the failure of multiplicativity.
* `EnhancedYangBaxterOperator.alexanderTypeOperator`: the trivial braids, the braids `σ_1` and
  `σ_1⁻¹` on two strings, which give `b⁻¹ • id` as the trivial braid on one string does, the
  relation `tr (μ ∘ T_{S,1}(ξ)) = T_S(ξ)` with Turaev's invariant, naturality under the
  automorphisms of `V`, two examples on `ℚ²`, and the scaled flips of `ℂ^N`.
* Words on more strings, which fix the pair of strings on which `R` acts for each letter: a
  closed string added on the right multiplies `T_{S,1}` by `b⁻¹ tr μ`; an open string added on
  the left gives `b⁻¹ T_S(ξ) • id`; a stabilisation on the last string changes nothing, so that
  `σ_1^{±1} σ_2^{±1}` on three strings gives `b⁻¹ • id`; for the twisted signed flip on `ℚ²`,
  the braid `σ_1²` gives `-μ` on two strings and `0` on three, and `σ_2²` gives `-2 • id`.
* Turaev's invariant `EnhancedYangBaxterOperator.turaevInvariant`: the unlinks, the unknot in
  three presentations, the Hopf link for the twisted signed flip, the scaled flips of `ℚ²` and
  of `ℂ^N`, the split union with an unknot, and invariance under stabilisation and under all
  Markov moves.
* `EnhancedYangBaxterOperator.IsAlexanderType`: the first condition implies the second; operators
  on a line; the vanishing of Turaev's invariant when `tr μ = 0`; the scaled flips are of
  Alexander type, on `ℂ^N` as on every space, and the twisted signed flip on `ℚ²` is not.
* `EnhancedYangBaxterOperator.alexanderTypeInvariant`: the defining property, uniqueness on a
  nonzero space, the value on the zero space, the values on the unknot and on the unlinks, and
  the values for the scaled flips of `ℂ^N`.
* An operator that is not a flip: the Jones R-matrix at `t = 2` on `ℚ²` with the enhancement
  `diag(t⁻², t²)`, `a = t³` and `b = 1`. On two strings `T_{S,1}` and `T_S` are computed for
  `σ_1³` and `σ_1⁻³`, whose closures are the two trefoil knots, and for `σ_1²`, whose closure is
  the Hopf link: the values are those of the Jones polynomial, they tell a trefoil from its
  mirror image, and they satisfy the skein relation of the Jones polynomial.
* An operator of Alexander type with `Sp_1(μ) = 0`: the R-matrix of the Alexander polynomial at
  `t = 4` on `ℚ²` with `μ = diag(1, -1)`, `a = 2` and `b = 1/2`. For every braid word on any
  number of strings `T_{S,1}` is a scalar and Turaev's invariant vanishes; the scalar `c(ξ)` is
  `2` on the unknot, `0` on the unlink of two components, `-3` and `3` on the two Hopf links and
  `13/2` on both trefoil knots; it satisfies the skein relation of the Alexander–Conway
  polynomial, and `c / c(unknot)` is `t - 1 + t⁻¹` on the trefoil.
* The same R-matrix with a parameter `q`, where `t = q⁻²`, over every field: with
  `μ = diag(1, -1)`, `a = 1` and `b = q` it is an enhanced Yang–Baxter operator whose invariant
  of Turaev vanishes on every braid; if `2 ≠ 0` in the field it is of Alexander type; the scalars
  of `σ_1²` and of `σ_1⁻²` on two strings are `1 - q⁻²` and `q⁻² - 1`; there is an instance over
  `ℂ`, and at `q = 1/2` over `ℚ` the values are those of the operator at `t = 4`.
* Invariance: `T_{S,1}` and `c(ξ)` are functions of the braid, unchanged by the relations of the
  braid group and by a stabilisation on the last string; if `Sp_1(μ) ≠ 0`, the scalar `c(ξ)` is
  Turaev's invariant divided by `Sp_1(μ)` and is invariant under all Markov moves.
* Conjugation: for every enhanced Yang–Baxter operator `T_{S,1}` and `c(ξ)` are unchanged when the
  braid is conjugated by a braid that avoids the first string; for the Alexander operator at
  `t = 4` they are unchanged by every conjugation, so that the scalar does not depend on the
  string, nor on the component of the closure, on which the braid is cut open.
-/

/-! ### The iterated partial trace `Sp_2 ⋯ Sp_{m+1}` -/

section PartialTraceToOne

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The iterated partial trace of a tensor product of endomorphisms `F 0 ⊗ F 1 ⊗ ⋯ ⊗ F m` of `V`
is `tr (F 1) ⋯ tr (F m) • F 0`: the first tensor factor stays and every other factor is traced
out. -/
theorem partialTraceToOne_map (m : ℕ) (F : Fin (m + 1) → Module.End K V) :
    TensorPower.partialTraceToOne m (PiTensorProduct.map F) =
      (∏ j : Fin m, LinearMap.trace K V (F j.succ)) • PiTensorProduct.map fun _ : Fin 1 => F 0 :=
  OpenStrand.iterated_map rfl (fun _ => rfl) m F

/-- The iterated partial trace of the identity of `V^{⊗(m+1)}` is `(dim V)^m` times the identity
of `V^{⊗1}`: each of the `m` closed factors gives the trace of the identity of `V`. -/
theorem partialTraceToOne_one (m : ℕ) :
    TensorPower.partialTraceToOne m (1 : Module.End K (⨂[K]^(m + 1) V)) =
      ((Module.finrank K V : K) ^ m) • 1 := by
  have h := partialTraceToOne_map m (fun _ => (LinearMap.id : Module.End K V))
  rw [PiTensorProduct.map_id, PiTensorProduct.map_id] at h
  simp only [LinearMap.trace_id, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The iterated partial trace keeps the trace: `tr (Sp_2 ⋯ Sp_{m+1} f) = tr f`. -/
theorem trace_partialTraceToOne (m : ℕ) (f : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.trace K (⨂[K]^1 V) (TensorPower.partialTraceToOne m f) =
      LinearMap.trace K (⨂[K]^(m + 1) V) f :=
  OpenStrand.trace_iterated rfl (fun _ => rfl) m f

/-- The first tensor factor is the one that stays: an endomorphism `A` of `V` acting on the first
factor of `V^{⊗(m+1)}`, before any `f`, comes out of the iterated partial trace. -/
theorem partialTraceToOne_update_mul (m : ℕ) (A : Module.End K V)
    (f : Module.End K (⨂[K]^(m + 1) V)) :
    TensorPower.partialTraceToOne m
        (PiTensorProduct.map (Function.update (fun _ : Fin (m + 1) => LinearMap.id) 0 A) * f) =
      (PiTensorProduct.map fun _ : Fin 1 => A) * TensorPower.partialTraceToOne m f := by
  rw [← OpenStrand.oneSite_fin_one]
  exact OpenStrand.iterated_oneSite_mul rfl (fun _ => rfl) m A f

/-- The iterated partial trace in a basis `b` of `V`: the entry `(i, i')` of the matrix of
`Sp_2 ⋯ Sp_{m+1} f`, read on `V`, is the sum over the multi-indices `j` of length `m` of the
entries of `f` at `((i, j), (i', j))`, in the basis of `V^{⊗(m+1)}` of the pure tensors of basis
vectors. -/
theorem toMatrix_partialTraceToOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (m : ℕ) (f : Module.End K (⨂[K]^(m + 1) V)) (i i' : ι) :
    LinearMap.toMatrix b b ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (TensorPower.partialTraceToOne m f)) i i' =
      ∑ j : Fin m → ι, LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin (m + 1) => b)
        (Basis.piTensorProduct fun _ : Fin (m + 1) => b) f (Fin.cons i j) (Fin.cons i' j) :=
  congrFun (congrFun (AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne b m f) i) i'

/-- The source's setting `ℂ^N` with its standard basis: the entry `(i, i')` of the matrix of
`Sp_2 ⋯ Sp_{m+1} f` is the sum over the multi-indices `j` of length `m` of the entries of `f` at
`((i, j), (i', j))`. -/
theorem toMatrix_partialTraceToOne_complex (N m : ℕ)
    (f : Module.End ℂ (⨂[ℂ]^(m + 1) (Fin N → ℂ))) (i i' : Fin N) :
    LinearMap.toMatrix'
        ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => Fin N → ℂ) 0).conj
          (TensorPower.partialTraceToOne m f)) i i' =
      ∑ j : Fin m → Fin N,
        LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin (m + 1) => Pi.basisFun ℂ (Fin N))
          (Basis.piTensorProduct fun _ : Fin (m + 1) => Pi.basisFun ℂ (Fin N)) f
          (Fin.cons i j) (Fin.cons i' j) := by
  rw [← LinearMap.toMatrix_eq_toMatrix']
  exact toMatrix_partialTraceToOne (Pi.basisFun ℂ (Fin N)) m f i i'

/-- Example: on two tensor factors, the iterated partial trace of the flip `x ⊗ y ↦ y ⊗ x` is the
identity. -/
theorem partialTraceToOne_flip :
    TensorPower.partialTraceToOne 1
        (TensorPower.tensorSquareEquiv.conj (TensorProduct.comm K V V).toLinearMap) = 1 := by
  show TensorPower.partialTrace 1 _ = 1
  rw [OpenStrand.tensorPower_partialTrace_one_conj, OpenStrand.partialTrace_eq_partialTraceRight,
    YangBaxter.partialTraceRight_comm, LinearEquiv.conj_id]
  rfl

/-- The iterated partial trace is not multiplicative: on the plane `ℚ²` the flip of two tensor
factors squares to the identity, whose iterated partial trace is `2`, and has itself the iterated
partial trace `1`. -/
theorem partialTraceToOne_flip_mul_flip_ne :
    TensorPower.partialTraceToOne 1
        (TensorPower.tensorSquareEquiv.conj
            (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
          TensorPower.tensorSquareEquiv.conj
            (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap) ≠
      TensorPower.partialTraceToOne 1
          (TensorPower.tensorSquareEquiv.conj
            (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap) *
        TensorPower.partialTraceToOne 1
          (TensorPower.tensorSquareEquiv.conj
            (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap) := by
  have hsq : TensorPower.tensorSquareEquiv.conj
        (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
      TensorPower.tensorSquareEquiv.conj
        (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap = 1 := by
    rw [Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
    have h : (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap ∘ₗ
        (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap = LinearMap.id := by
      ext x y; simp
    rw [h, LinearEquiv.conj_id]
    rfl
  rw [hsq, partialTraceToOne_flip, partialTraceToOne_one, mul_one]
  intro h
  have h2 := congrArg (fun f : Module.End ℚ (⨂[ℚ]^1 (Fin 2 → ℚ)) =>
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => (Fin 2 → ℚ)) 0).conj f
      (Pi.single 0 1) 0) h
  simp only [map_smul, Module.End.one_eq_id, LinearEquiv.conj_id, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_same, Module.finrank_fin_fun, smul_eq_mul,
    mul_one, pow_one] at h2
  norm_num at h2

end PartialTraceToOne

/-! ### The endomorphism `T_{S,1}` -/

section AlexanderTypeOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- The trivial braid on `n + 1` strings, with the first string open and the `n` others closed:
`T_{S,1} = b^{-(n+1)} (tr μ)^n • id`. -/
theorem alexanderTypeOperator_nil (n : ℕ) :
    S.alexanderTypeOperator n [] =
      (((S.b ^ (-((n : ℤ) + 1)) : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap ^ n) • 1 := by
  have hb : (QuantumGroup.braidWordHom S.R (n + 1)
      (FreeGroup.mk ([] : List (Fin n × Bool)))).toLinearMap = LinearMap.id := by
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  have hF : ∀ j : Fin n, (if j.succ = 0 then LinearMap.id else S.μ.toLinearMap) =
      S.μ.toLinearMap := fun j => if_neg (Fin.succ_ne_zero j)
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hb, LinearMap.id_comp,
    partialTraceToOne_map]
  simp only [hF, Finset.prod_const, Finset.card_univ, Fintype.card_fin, if_pos, map_smul,
    PiTensorProduct.map_id, LinearEquiv.conj_id, smul_smul]
  simp [GeometricBraid.wordWrithe, Module.End.one_eq_id]

/-- One string: `T_{S,1}` of the trivial braid is `b⁻¹ • id`. -/
theorem alexanderTypeOperator_zero :
    S.alexanderTypeOperator 0 [] = ((S.b⁻¹ : Kˣ) : K) • 1 := by
  rw [alexanderTypeOperator_nil]
  simp

/-- Two strings, the braid `σ_1`, whose closure is the unknot: `T_{S,1} = b⁻¹ • id`, as for the
trivial braid on one string. -/
theorem alexanderTypeOperator_sigma :
    S.alexanderTypeOperator 1 [(0, true)] = ((S.b⁻¹ : Kˣ) : K) • 1 := by
  have h := OpenStrand.partialTrace_sigma S
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator]
  show _ • (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
    (TensorPower.partialTrace 1 _) = _
  rw [h, map_smul, smul_smul, Module.End.one_eq_id, LinearEquiv.conj_id, ← Units.val_mul]
  congr 2
  simp only [GeometricBraid.wordWrithe, Int.reduceNeg, Fin.isValue, List.map_cons, ↓reduceIte,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, zpow_neg, zpow_ofNat, pow_one,
    Nat.cast_one, Int.reduceAdd]
  rw [mul_comm S.a⁻¹, mul_assoc, inv_mul_cancel_left, pow_two, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one]

/-- Two strings, the braid `σ_1⁻¹`, whose closure is again the unknot: `T_{S,1} = b⁻¹ • id`. -/
theorem alexanderTypeOperator_sigma_inv :
    S.alexanderTypeOperator 1 [(0, false)] = ((S.b⁻¹ : Kˣ) : K) • 1 := by
  have h := OpenStrand.partialTrace_sigma_inv S
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator]
  show _ • (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
    (TensorPower.partialTrace 1 _) = _
  rw [h, map_smul, smul_smul, Module.End.one_eq_id, LinearEquiv.conj_id, ← Units.val_mul]
  congr 2
  simp only [GeometricBraid.wordWrithe, Int.reduceNeg, Fin.isValue, List.map_cons,
    Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg,
    zpow_neg, zpow_ofNat, pow_one, Nat.cast_one, Int.reduceAdd]
  rw [mul_comm S.a, mul_assoc, mul_inv_cancel_left, pow_two, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one]

/-- Closing the first string as well, through `μ`, gives Turaev's invariant:
`tr (μ ∘ T_{S,1}(ξ)) = T_S(ξ)` for every braid word. -/
theorem trace_μ_mul_alexanderTypeOperator (n : ℕ) (w : List (Fin n × Bool)) :
    LinearMap.trace K V (S.μ.toLinearMap * S.alexanderTypeOperator n w) =
      S.turaevInvariant (n + 1) w := by
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, mul_smul_comm, map_smul, smul_eq_mul,
    OpenStrand.trace_mul_conj_iterated (P := TensorPower.partialTraceToOne) rfl (fun _ => rfl)]
  rfl

/-- Example: for the twisted signed flip on `ℚ²`, with `μ = diag(1, -1)` and `a = b = 1`, the
braid `σ_1²` on two strings has `T_{S,1} = -μ = diag(-1, 1)`, which is not a scalar. -/
theorem alexanderTypeOperator_twistedFlip_sq :
    AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.alexanderTypeOperator 1 [(0, true), (0, true)] =
      -AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.μ.toLinearMap :=
  AkutsuDeguchiOhtsukiFlipExample.alexanderTypeOperator_sq

/-- A closed string added on the right, unlinked from the others, multiplies `T_{S,1}` by
`b⁻¹ tr μ`: a braid word on `n + 1` strings, read on `n + 2` strings in the same generators
`σ_1, …, σ_n`, has `b⁻¹ tr μ` times the operator that it has on `n + 1` strings.  So the
generator `σ_i` acts on the strings `i` and `i + 1` counted from the open string, and not from
the other end. -/
theorem alexanderTypeOperator_map_castSucc (n : ℕ) (w : List (Fin n × Bool)) :
    S.alexanderTypeOperator (n + 1) (w.map fun l => (l.1.castSucc, l.2)) =
      (((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap) •
        S.alexanderTypeOperator n w := by
  have hw : FreeGroup.mk (w.map fun l : Fin n × Bool => (l.1.castSucc, l.2)) =
      FreeGroup.map Fin.castSucc (FreeGroup.mk w) := rfl
  have hwr : GeometricBraid.wordWrithe (w.map fun l : Fin n × Bool => (l.1.castSucc, l.2)) =
      GeometricBraid.wordWrithe w := by
    simp [GeometricBraid.wordWrithe, Function.comp_def]
  have hF : (fun i : Fin (n + 1) =>
      if i.castSucc = 0 then (LinearMap.id : Module.End K V) else S.μ.toLinearMap) =
      fun i => if i = 0 then LinearMap.id else S.μ.toLinearMap := by
    funext i
    simp only [Fin.castSucc_eq_zero_iff]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    EnhancedYangBaxterOperator.alexanderTypeOperator, hwr]
  show _ • (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
    (TensorPower.partialTraceToOne n (TensorPower.partialTrace (n + 1) _)) = _
  rw [hw, AkutsuDeguchiOhtsukiFreeStrand.partialTrace_braidWordHom_map_castSucc, hF,
    if_neg (Fin.last_pos' (n := n + 1)).ne', map_smul, map_smul, smul_smul, smul_smul]
  have hs : (S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-(((n + 1 : ℕ) : ℤ) + 1)) : Kˣ) =
      S.b⁻¹ * (S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-((n : ℤ) + 1))) := by
    rw [mul_left_comm S.b⁻¹, ← zpow_neg_one S.b, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [hs, Units.val_mul]
  congr 1
  ring

/-- Example, on three strings: for the twisted signed flip on `ℚ²`, with `μ = diag(1, -1)` and
`a = b = 1`, the braid `σ_1²` on three strings has `T_{S,1} = 0`.  The open string is linked
with the second one and the third string closes to a free circle, which contributes `tr μ = 0`;
were the open string the free one, the value would be `T_S` of the Hopf link, `-2`, times the
identity. -/
theorem alexanderTypeOperator_twistedFlip_sq_three :
    AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.alexanderTypeOperator 2
        [(0, true), (0, true)] = 0 := by
  have h := alexanderTypeOperator_map_castSucc AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB 1
    [(0, true), (0, true)]
  rw [AkutsuDeguchiOhtsukiFlipExample.trace_twistedMu, mul_zero, zero_smul] at h
  exact h

/-- Example: for the flip scaled by `r = 2`, with `μ = 3 • id`, `a = 2` and `b = 3`, on the plane
`ℚ²`: the braids `σ_1` and `σ_1⁻¹`, which close to the unknot, have `T_{S,1} = 1/3`, and the
trivial braid on two strings, which closes to the unlink of two components, has
`T_{S,1} = 3⁻² · tr μ = 2/3`. -/
theorem alexanderTypeOperator_scaledFlip :
    (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).alexanderTypeOperator 1 [(0, true)] = (3⁻¹ : ℚ) • 1 ∧
      (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).alexanderTypeOperator 1 [(0, false)] = (3⁻¹ : ℚ) • 1 ∧
      (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).alexanderTypeOperator 1 [] = (2 / 3 : ℚ) • 1 := by
  refine ⟨alexanderTypeOperator_sigma _, alexanderTypeOperator_sigma_inv _, ?_⟩
  rw [alexanderTypeOperator_nil]
  have hμ : LinearMap.trace ℚ (Fin 2 → ℚ) (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ)
      (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)).μ.toLinearMap = 6 := by
    have h : (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).μ.toLinearMap = (3 : ℚ) • LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [h, map_smul, LinearMap.trace_id, Module.finrank_fin_fun]
    norm_num
  rw [hμ]
  congr 1
  show (((Units.mk0 (3 : ℚ) three_ne_zero) ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) * 6 ^ 1 = 2 / 3
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  norm_num

/-- Naturality: if `R` commutes with `g ⊗ g` and `μ` with `g`, for an automorphism `g` of `V`,
then `T_{S,1}(ξ)` commutes with `g`, for every braid `ξ`. -/
theorem commute_alexanderTypeOperator (g : V ≃ₗ[K] V)
    (hR : Commute S.R.toLinearMap (TensorProduct.map g.toLinearMap g.toLinearMap))
    (hμ : Commute S.μ.toLinearMap g.toLinearMap) (n : ℕ) (w : List (Fin n × Bool)) :
    Commute (S.alexanderTypeOperator n w) g.toLinearMap := by
  have hM : Commute (PiTensorProduct.map fun j : Fin (n + 1) =>
        if j = 0 then (LinearMap.id : Module.End K V) else S.μ.toLinearMap)
      (PiTensorProduct.map fun _ : Fin (n + 1) => g.toLinearMap) := by
    show _ * _ = _ * _
    rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
    congr 1
    funext j
    split_ifs
    · rfl
    · exact hμ.eq
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator]
  refine Commute.smul_left ?_ _
  have h := AkutsuDeguchiOhtsukiFlipExample.commute_partialTraceToOne g n _
    ((AkutsuDeguchiOhtsukiFlipExample.commute_braidWordHom S.R g hR (n + 1)
      (FreeGroup.mk w)).mul_left hM)
  have h' : Commute ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (TensorPower.partialTraceToOne n
        ((QuantumGroup.braidWordHom S.R (n + 1) (FreeGroup.mk w)).toLinearMap ∘ₗ
          PiTensorProduct.map fun j => if j = 0 then LinearMap.id else S.μ.toLinearMap)))
      ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (PiTensorProduct.map fun _ : Fin 1 => g.toLinearMap)) := by
    show _ * _ = _ * _
    rw [← TuraevBraid.conj_mul, ← TuraevBraid.conj_mul]
    exact congrArg _ h.eq
  rw [AkutsuDeguchiOhtsukiFlipExample.subsingletonEquiv_conj_map] at h'
  exact h'

/-- The source's setting `ℂ^N`: for the flip of `ℂ^N ⊗ ℂ^N` scaled by `r`, with `μ = m • id`,
`a = r` and `b = m`, the trivial braid on `n + 1` strings has `T_{S,1} = (N^n / m) • id`, and the
braid `σ_1` on two strings has `T_{S,1} = m⁻¹ • id`. -/
theorem alexanderTypeOperator_scaledFlip_complex (N : ℕ) [NeZero N] (r m : ℂˣ) (n : ℕ) :
    (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).alexanderTypeOperator n [] =
        ((N : ℂ) ^ n / m) • 1 ∧
      (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).alexanderTypeOperator 1 [(0, true)] =
        ((m : ℂ)⁻¹) • 1 := by
  refine ⟨?_, ?_⟩
  · rw [alexanderTypeOperator_nil, OpenStrand.scaledFlip_μ, map_smul, LinearMap.trace_id,
      Module.finrank_fin_fun]
    congr 1
    show (((m ^ (-((n : ℤ) + 1)) : ℂˣ)) : ℂ) * _ = _
    rw [Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_pow, zpow_neg, ← Int.natCast_succ,
      zpow_natCast, pow_succ]
    field_simp
  · rw [alexanderTypeOperator_sigma]
    congr 1
    exact Units.val_inv_eq_inv_val m

end AlexanderTypeOperator

/-! ### Turaev's invariant -/

section TuraevInvariant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- The unlink of `n + 1` components, as the closure of the trivial braid on `n + 1` strings:
`T_S = (b⁻¹ tr μ)^(n+1)`. -/
theorem turaevInvariant_nil (n : ℕ) :
    S.turaevInvariant (n + 1) [] =
      (((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap) ^ (n + 1) := by
  rw [← trace_μ_mul_alexanderTypeOperator, alexanderTypeOperator_nil, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul, mul_pow, pow_succ (LinearMap.trace K V S.μ.toLinearMap), ← mul_assoc,
    ← Units.val_pow_eq_pow_val]
  congr 3

/-- The unknot, as the closure of the trivial braid on one string and of the braids `σ_1` and
`σ_1⁻¹` on two strings: `T_S = b⁻¹ tr μ` each time. -/
theorem turaevInvariant_unknot :
    S.turaevInvariant 1 [] = ((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap ∧
      S.turaevInvariant 2 [(0, true)] =
        ((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap ∧
      S.turaevInvariant 2 [(0, false)] =
        ((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap := by
  refine ⟨?_, ?_, ?_⟩
  · rw [turaevInvariant_nil, pow_one]
  · rw [← trace_μ_mul_alexanderTypeOperator S 1, alexanderTypeOperator_sigma, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul]
  · rw [← trace_μ_mul_alexanderTypeOperator S 1, alexanderTypeOperator_sigma_inv, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul]

/-- Example: for the twisted signed flip on `ℚ²`, with `μ = diag(1, -1)` and `a = b = 1`, Turaev's
invariant is `-2` on the braid `σ_1²` on two strings, whose closure is the Hopf link, and `0` on
the trivial braid on two strings, whose closure is the unlink of two components: it tells these
two links apart. -/
theorem turaevInvariant_twistedFlip :
    AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.turaevInvariant 2 [(0, true), (0, true)] = -2 ∧
      AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.turaevInvariant 2 [] = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← trace_μ_mul_alexanderTypeOperator _ 1, alexanderTypeOperator_twistedFlip_sq,
      mul_neg (AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.μ.toLinearMap : Module.End ℚ _),
      map_neg]
    have h : AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.μ.toLinearMap *
        AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.μ.toLinearMap = 1 := by
      refine (LinearMap.toMatrix AkutsuDeguchiOhtsukiJonesExample.bW
        AkutsuDeguchiOhtsukiJonesExample.bW).injective ?_
      rw [LinearMap.toMatrix_mul,
        show AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.μ =
          AkutsuDeguchiOhtsukiFlipExample.twistedMu from rfl,
        AkutsuDeguchiOhtsukiFlipExample.toMatrix_twistedMu,
        AkutsuDeguchiOhtsukiFlipExample.muMat_mul_self, LinearMap.toMatrix_one]
    rw [h, LinearMap.trace_one]
    simp
  · rw [turaevInvariant_nil, AkutsuDeguchiOhtsukiFlipExample.trace_twistedMu, mul_zero]
    simp

/-- Example: for the flip scaled by `r = 2` on the plane `ℚ²`, with `μ = 3 • id`, `a = 2` and
`b = 3`: the unknot has `T_S = 3⁻¹ · tr μ = 2`, as the closure of `σ_1` on two strings, and the
unlink of two components has `T_S = 4`. -/
theorem turaevInvariant_scaledFlip :
    (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).turaevInvariant 2 [(0, true)] = 2 ∧
      (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
        (Units.mk0 3 three_ne_zero)).turaevInvariant 2 [] = 4 := by
  have hμ : LinearMap.trace ℚ (Fin 2 → ℚ) (OpenStrand.scaledFlip ℚ (Fin 2 → ℚ)
      (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)).μ.toLinearMap = 6 := by
    rw [OpenStrand.scaledFlip_μ, map_smul, LinearMap.trace_id, Module.finrank_fin_fun]
    norm_num
  have hb : (((OpenStrand.scaledFlip ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
      (Units.mk0 3 three_ne_zero)).b⁻¹ : ℚˣ) : ℚ) = 3⁻¹ := rfl
  refine ⟨?_, ?_⟩
  · rw [(turaevInvariant_unknot _).2.1, hμ, hb]
    norm_num
  · rw [turaevInvariant_nil, hμ, hb]
    norm_num

end TuraevInvariant

/-! ### Words on more strings: where `R` acts -/

section Strands

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- An open string added on the left, unlinked from the others: a braid word on `n + 1` strings,
read on `n + 2` strings in the generators `σ_2, …, σ_{n+1}`, has `T_{S,1} = b⁻¹ T_S(ξ) • id`. So
the generator `σ_{i+1}` acts on the strings `i + 1` and `i + 2` and leaves the first string
alone: all the strings of the word are closed, to Turaev's invariant of its closure. -/
theorem alexanderTypeOperator_map_succ (n : ℕ) (w : List (Fin n × Bool)) :
    S.alexanderTypeOperator (n + 1) (w.map fun l => (l.1.succ, l.2)) =
      (((S.b⁻¹ : Kˣ) : K) * S.turaevInvariant (n + 1) w) • 1 := by
  have hb : (S.b ^ (-(((n + 1 : ℕ) : ℤ) + 1)) : Kˣ) = S.b⁻¹ * S.b ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [neg_add _ (1 : ℤ), zpow_add, zpow_neg_one, mul_comm]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    AkutsuDeguchiOhtsukiStrandMoves.iterated_succ (P := TensorPower.partialTraceToOne) rfl
      (fun _ => rfl),
    AkutsuDeguchiOhtsukiStrandMoves.wordWrithe_map, map_smul, smul_smul, Module.End.one_eq_id,
    LinearEquiv.conj_id, EnhancedYangBaxterOperator.turaevInvariant, hb]
  congr 1
  simp only [Units.val_mul]
  ring

/-- Example, on three strings: for the twisted signed flip on `ℚ²`, with `μ = diag(1, -1)` and
`a = b = 1`, the braid `σ_2²` on three strings has `T_{S,1} = -2 • id`. The open string is free
and the two others close to a Hopf link, with `T_S = -2`; the braid `σ_1²` on three strings has
`T_{S,1} = 0` instead. So the index of a letter fixes the pair of strings on which `R` acts. -/
theorem alexanderTypeOperator_twistedFlip_sigma_two_sq :
    AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.alexanderTypeOperator 2
        [(1, true), (1, true)] = (-2 : ℚ) • 1 := by
  have h := alexanderTypeOperator_map_succ AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB 1
    [(0, true), (0, true)]
  rw [turaevInvariant_twistedFlip.1] at h
  refine h.trans ?_
  congr 1
  show ((1 : ℚˣ)⁻¹ : ℚˣ) * (-2 : ℚ) = -2
  simp

/-- Stabilisation: a last string added and braided once with its neighbour, after the word. The
closure is the same link, with the same string cut open, and `T_{S,1}` does not change: the
letter `σ_{n+1}^{±1}` acts on the last two strings, where closing the last one leaves
`a^{±1} b`. -/
theorem alexanderTypeOperator_stabilise (n : ℕ) (w : List (Fin n × Bool)) (ε : Bool) :
    S.alexanderTypeOperator (n + 1) ((w.map fun l => (l.1.castSucc, l.2)) ++ [(Fin.last n, ε)]) =
      S.alexanderTypeOperator n w := by
  have hs : LinearMap.partialTrace K V V
      ((if ε then S.R else S.R.symm).toLinearMap * S.μ.toLinearMap.lTensor V) =
      ((S.a ^ (if ε then (1 : ℤ) else -1) * S.b : Kˣ) : K) • 1 := by
    cases ε
    · simpa using S.partialTrace_R_symm
    · simpa using S.partialTrace_R
  have hu : S.a ^ (-(GeometricBraid.wordWrithe w + if ε then (1 : ℤ) else -1)) *
        S.b ^ (-(((n + 1 : ℕ) : ℤ) + 1)) * (S.a ^ (if ε then (1 : ℤ) else -1) * S.b) =
      S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-((n : ℤ) + 1)) := by
    rw [neg_add, zpow_add, Nat.cast_add, Nat.cast_one, neg_add _ (1 : ℤ), zpow_add, zpow_neg_one,
      mul_mul_mul_comm (S.a ^ (-GeometricBraid.wordWrithe w)), mul_assoc,
      mul_mul_mul_comm _ S.b⁻¹, ← zpow_add, neg_add_cancel, zpow_zero, inv_mul_cancel, mul_one,
      mul_one]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    EnhancedYangBaxterOperator.alexanderTypeOperator]
  show _ • (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (TensorPower.partialTraceToOne n (TensorPower.partialTrace (n + 1) _)) = _
  rw [AkutsuDeguchiOhtsukiStrandMoves.tensorPower_partialTrace_stabilise S.R S.μ.toLinearMap n w
      ε _ hs, map_smul, map_smul, smul_smul,
    AkutsuDeguchiOhtsukiStrandMoves.wordWrithe_append_singleton,
    AkutsuDeguchiOhtsukiStrandMoves.wordWrithe_map, ← Units.val_mul, hu]

/-- Three strings: the braids `σ_1^{±1} σ_2^{±1}`, whose closure is the unknot, have
`T_{S,1} = b⁻¹ • id`, as the trivial braid on one string has. Here `σ_1` braids the open string
with the second one and `σ_2` braids the second string with the third. -/
theorem alexanderTypeOperator_sigma_sigma (ε ε' : Bool) :
    S.alexanderTypeOperator 2 [(0, ε), (1, ε')] = ((S.b⁻¹ : Kˣ) : K) • 1 := by
  have h := alexanderTypeOperator_stabilise S 1 [(0, ε)] ε'
  have hw : ([((0 : Fin 1), ε)].map fun l => (l.1.castSucc, l.2)) ++ [(Fin.last 1, ε')] =
      [((0 : Fin 2), ε), (1, ε')] := rfl
  rw [hw] at h
  rw [h]
  cases ε
  · exact alexanderTypeOperator_sigma_inv S
  · exact alexanderTypeOperator_sigma S

/-- Turaev's invariant of a word read on one more string, which no letter touches, is
`b⁻¹ tr μ` times that of the word: the closure is the split union with an unknot. -/
theorem turaevInvariant_map_castSucc (n : ℕ) (w : List (Fin n × Bool)) :
    S.turaevInvariant (n + 2) (w.map fun l => (l.1.castSucc, l.2)) =
      ((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap * S.turaevInvariant (n + 1) w := by
  have h := trace_μ_mul_alexanderTypeOperator S (n + 1) (w.map fun l => (l.1.castSucc, l.2))
  rw [alexanderTypeOperator_map_castSucc, mul_smul_comm, map_smul, smul_eq_mul,
    trace_μ_mul_alexanderTypeOperator] at h
  exact h.symm

/-- Turaev's invariant does not change under stabilisation, the second Markov move on words:
a last string added and braided once with its neighbour, after the word. -/
theorem turaevInvariant_stabilise (n : ℕ) (w : List (Fin n × Bool)) (ε : Bool) :
    S.turaevInvariant (n + 2) ((w.map fun l => (l.1.castSucc, l.2)) ++ [(Fin.last n, ε)]) =
      S.turaevInvariant (n + 1) w := by
  have h := trace_μ_mul_alexanderTypeOperator S (n + 1)
    ((w.map fun l => (l.1.castSucc, l.2)) ++ [(Fin.last n, ε)])
  rw [alexanderTypeOperator_stabilise, trace_μ_mul_alexanderTypeOperator] at h
  exact h.symm

/-- Turaev's invariant is a function of the braid that a word defines, and this function takes
the same value on two braids that differ by a Markov move: a conjugation in a braid group, a
stabilisation `β ↦ β σ_n^{±1}` from `n` to `n + 1` strings, or the inverse of one. -/
theorem turaevInvariant_markov :
    ∃ T : (Σ n, BraidGroup n) → K,
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        T ⟨n, TuraevBraid.wordProd n w⟩ = S.turaevInvariant n w) ∧
      ∀ x y, BraidGroup.MarkovMove x y → T x = T y :=
  TuraevBraid.markovInvariant S

/-- The source's setting `ℂ^N`: for the flip of `ℂ^N ⊗ ℂ^N` scaled by `r`, with `μ = m • id`,
`a = r` and `b = m`, Turaev's invariant is `N^(n+1)` on the trivial braid on `n + 1` strings and
`N` on the braid `σ_1` on two strings. -/
theorem turaevInvariant_scaledFlip_complex (N : ℕ) [NeZero N] (r m : ℂˣ) (n : ℕ) :
    (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).turaevInvariant (n + 1) [] = (N : ℂ) ^ (n + 1) ∧
      (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).turaevInvariant 2 [(0, true)] = N := by
  have hμ : (((OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).b⁻¹ : ℂˣ) : ℂ) *
      LinearMap.trace ℂ (Fin N → ℂ) (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).μ.toLinearMap =
      N := by
    rw [OpenStrand.scaledFlip_μ, map_smul, LinearMap.trace_id, Module.finrank_fin_fun,
      smul_eq_mul]
    show (((m⁻¹ : ℂˣ)) : ℂ) * _ = _
    rw [Units.val_inv_eq_inv_val]
    field_simp
  exact ⟨by rw [turaevInvariant_nil, hμ], by rw [(turaevInvariant_unknot _).2.1, hμ]⟩

end Strands

/-! ### Operators of Alexander type -/

section IsAlexanderType

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- The second condition follows from the first: `S` is of Alexander type as soon as every
`T_{S,1}(ξ)` is a scalar multiple of the identity, because `tr (μ ∘ T_{S,1}(ξ)) = T_S(ξ)`. -/
theorem isAlexanderType_iff :
    S.IsAlexanderType ↔
      ∀ (n : ℕ) (w : List (Fin n × Bool)), ∃ c : K, S.alexanderTypeOperator n w = c • 1 := by
  refine ⟨fun h n w => (h n w).imp fun c hc => hc.1, fun h n w => (h n w).imp fun c hc => ⟨hc, ?_⟩⟩
  rw [← trace_μ_mul_alexanderTypeOperator, hc, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
    mul_comm]

/-- Every enhanced Yang–Baxter operator on a line is of Alexander type: all endomorphisms of a
space of dimension one are scalars. -/
theorem isAlexanderType_of_finrank_eq_one (h : Module.finrank K V = 1) : S.IsAlexanderType :=
  (isAlexanderType_iff S).2 fun n w =>
    (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (S.alexanderTypeOperator n w)).exists

/-- For an operator of Alexander type whose enhancement `μ` has trace zero, Turaev's invariant
vanishes on every braid: `T_S(ξ) = Sp_1(μ) c(ξ) = 0`. -/
theorem turaevInvariant_eq_zero_of_isAlexanderType (hS : S.IsAlexanderType)
    (hμ : LinearMap.trace K V S.μ.toLinearMap = 0) (n : ℕ) (w : List (Fin n × Bool)) :
    S.turaevInvariant (n + 1) w = 0 := by
  obtain ⟨c, -, hc⟩ := hS n w
  rw [← hc, hμ, zero_mul]

/-- Example: the flip `x ⊗ y ↦ y ⊗ x` on the plane `ℚ²`, with `μ = id` and `a = b = 1`, is of
Alexander type. -/
theorem isAlexanderType_flip : AkutsuDeguchiOhtsukiFlipExample.flipYB.IsAlexanderType :=
  AkutsuDeguchiOhtsukiFlipExample.isAlexanderType_flipYB

/-- Non-example: the twisted signed flip on `ℚ²`, with `μ = diag(1, -1)`, is not of Alexander
type, since `T_{S,1}(σ_1²) = diag(-1, 1)` is not a scalar. -/
theorem not_isAlexanderType_twistedFlip :
    ¬ AkutsuDeguchiOhtsukiFlipExample.twistedFlipYB.IsAlexanderType :=
  AkutsuDeguchiOhtsukiFlipExample.not_isAlexanderType_twistedFlipYB

/-- The scaled flip `x ⊗ y ↦ r • (y ⊗ x)` with the enhancement `μ = m • id` is of Alexander type
on every non-zero finite-dimensional space, in particular on `ℂ^N`: each `T_{S,1}(ξ)` commutes with all
automorphisms of `V`, so it is a scalar. -/
theorem isAlexanderType_scaledFlip {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (r m : Kˣ) :
    (OpenStrand.scaledFlip K V r m).IsAlexanderType :=
  (isAlexanderType_iff _).2 fun n w =>
    OpenStrand.exists_eq_smul_one_of_forall_commute _ fun g =>
      commute_alexanderTypeOperator _ g
        (show _ * _ = _ * _ from TensorProduct.ext' fun x y => by
          simp [OpenStrand.scaledFlip, OpenStrand.smulOfUnit_apply])
        (show _ * _ = _ * _ from LinearMap.ext fun x => by
          simp [OpenStrand.scaledFlip, OpenStrand.smulOfUnit_apply]) n w

end IsAlexanderType

/-! ### The scalar `c(ξ)` -/

section AlexanderTypeInvariant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V) (hS : S.IsAlexanderType)

/-- The defining property: `T_{S,1}(ξ) = c(ξ) • id`, on every space. -/
theorem alexanderTypeOperator_eq_alexanderTypeInvariant_smul (n : ℕ) (w : List (Fin n × Bool)) :
    S.alexanderTypeOperator n w = S.alexanderTypeInvariant hS n w • 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact LinearMap.ext fun v => Subsingleton.elim _ _
  · rw [EnhancedYangBaxterOperator.alexanderTypeInvariant, if_pos hV]
    exact (hS n w).choose_spec.1

/-- On a space `V ≠ 0` the scalar is unique: `c(ξ)` is the only `c` with `T_{S,1}(ξ) = c • id`. -/
theorem alexanderTypeInvariant_eq_iff [Nontrivial V] (n : ℕ) (w : List (Fin n × Bool)) (c : K) :
    S.alexanderTypeInvariant hS n w = c ↔ S.alexanderTypeOperator n w = c • 1 := by
  rw [alexanderTypeOperator_eq_alexanderTypeInvariant_smul S hS]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h' := LinearMap.congr_fun h v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply] at h'
  exact smul_left_injective K hv h'

/-- On the zero space, where every scalar `c` has `T_{S,1}(ξ) = c • id`, the value is `0`. -/
theorem alexanderTypeInvariant_of_subsingleton [Subsingleton V] (n : ℕ)
    (w : List (Fin n × Bool)) : S.alexanderTypeInvariant hS n w = 0 :=
  if_neg (not_nontrivial V)

/-- The second condition of the definition: `Sp_1(μ) c(ξ) = T_S(ξ)`. -/
theorem trace_mul_alexanderTypeInvariant (n : ℕ) (w : List (Fin n × Bool)) :
    LinearMap.trace K V S.μ.toLinearMap * S.alexanderTypeInvariant hS n w =
      S.turaevInvariant (n + 1) w := by
  rw [← trace_μ_mul_alexanderTypeOperator,
    alexanderTypeOperator_eq_alexanderTypeInvariant_smul S hS, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul, mul_comm]

/-- The unknot as the closure of the trivial braid on one string: `c = b⁻¹`. -/
theorem alexanderTypeInvariant_zero [Nontrivial V] :
    S.alexanderTypeInvariant hS 0 [] = ((S.b⁻¹ : Kˣ) : K) :=
  (alexanderTypeInvariant_eq_iff S hS 0 [] _).2 (alexanderTypeOperator_zero S)

/-- The unknot as the closure of the braids `σ_1` and `σ_1⁻¹` on two strings: `c = b⁻¹` again,
the value on the trivial braid on one string. -/
theorem alexanderTypeInvariant_sigma [Nontrivial V] :
    S.alexanderTypeInvariant hS 1 [(0, true)] = ((S.b⁻¹ : Kˣ) : K) ∧
      S.alexanderTypeInvariant hS 1 [(0, false)] = ((S.b⁻¹ : Kˣ) : K) :=
  ⟨(alexanderTypeInvariant_eq_iff S hS 1 _ _).2 (alexanderTypeOperator_sigma S),
    (alexanderTypeInvariant_eq_iff S hS 1 _ _).2 (alexanderTypeOperator_sigma_inv S)⟩

/-- The unlink of `n + 1` components as the closure of the trivial braid on `n + 1` strings:
`c = b^{-(n+1)} (tr μ)^n`. -/
theorem alexanderTypeInvariant_nil [Nontrivial V] (n : ℕ) :
    S.alexanderTypeInvariant hS n [] =
      ((S.b ^ (-((n : ℤ) + 1)) : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap ^ n :=
  (alexanderTypeInvariant_eq_iff S hS n [] _).2 (alexanderTypeOperator_nil S n)

/-- Example: for the flip on the plane `ℚ²`, with `μ = id` and `a = b = 1`, the invariant is `2`
on the trivial braid on two strings, whose closure is the unlink of two components, and `1` on
`σ_1`, whose closure is the unknot. -/
theorem alexanderTypeInvariant_flip
    (h : AkutsuDeguchiOhtsukiFlipExample.flipYB.IsAlexanderType) :
    AkutsuDeguchiOhtsukiFlipExample.flipYB.alexanderTypeInvariant h 1 [] = 2 ∧
      AkutsuDeguchiOhtsukiFlipExample.flipYB.alexanderTypeInvariant h 1 [(0, true)] = 1 :=
  AkutsuDeguchiOhtsukiFlipExample.alexanderTypeInvariant_flip

/-- The source's setting `ℂ^N`, `N ≥ 1`: the scaled flip of `ℂ^N ⊗ ℂ^N` with `μ = m • id` is of
Alexander type; its invariant is `N^n / m` on the trivial braid on `n + 1` strings, whose closure
is the unlink of `n + 1` components, and `1 / m` on the braid `σ_1`, whose closure is the
unknot. -/
theorem alexanderTypeInvariant_scaledFlip_complex (N : ℕ) [NeZero N] (r m : ℂˣ) (n : ℕ) :
    ∃ h : (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).IsAlexanderType,
      (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).alexanderTypeInvariant h n [] =
          (N : ℂ) ^ n / m ∧
        (OpenStrand.scaledFlip ℂ (Fin N → ℂ) r m).alexanderTypeInvariant h 1 [(0, true)] =
          (m : ℂ)⁻¹ :=
  ⟨isAlexanderType_scaledFlip r m,
    (alexanderTypeInvariant_eq_iff _ _ n [] _).2
      (alexanderTypeOperator_scaledFlip_complex N r m n).1,
    (alexanderTypeInvariant_eq_iff _ _ 1 _ _).2
      (alexanderTypeOperator_scaledFlip_complex N r m n).2⟩

end AlexanderTypeInvariant

/-! ### The Jones operator: an example that is not a flip -/

section JonesOperator

open AkutsuDeguchiOhtsukiJonesEnhancedExample

/-- Example: the Jones R-matrix at `t = q^{1/4} = 2` on `ℚ²`, the Yang–Baxter operator
`AkutsuDeguchiOhtsukiJonesExample.jonesR` with the entries `t`, `t - t⁻³`, `t⁻¹`, is the
`R` of an enhanced Yang–Baxter operator with `a = t³ = 8`, `b = 1` and an enhancement `μ` of trace
`t² + t⁻² = 17/4`. It is no flip: `R ∘ R ≠ id`. -/
theorem jonesYB_data :
    jonesYB.R = AkutsuDeguchiOhtsukiJonesExample.jonesR ∧ ((jonesYB.a : ℚˣ) : ℚ) = 8 ∧
      ((jonesYB.b : ℚˣ) : ℚ) = 1 ∧
      LinearMap.trace ℚ (Fin 2 → ℚ) jonesYB.μ.toLinearMap = 17 / 4 ∧
      jonesYB.R.toLinearMap * jonesYB.R.toLinearMap ≠ 1 :=
  ⟨rfl, rfl, rfl, trace_jonesMu, AkutsuDeguchiOhtsukiJonesExample.jonesR_mul_self_ne_one⟩

/-- For the Jones operator at `t = 2`, the braid `σ_1³` on two strings, whose closure is a
trefoil knot, has `T_{S,1} = (q + q³ - q⁴) • id` at `q = t⁻⁴ = 1/16`: the Jones polynomial of the
trefoil. -/
theorem alexanderTypeOperator_jones_trefoil :
    jonesYB.alexanderTypeOperator 1 [(0, true), (0, true), (0, true)] =
      ((1 / 16 : ℚ) + (1 / 16) ^ 3 - (1 / 16) ^ 4) • 1 := by
  rw [alexanderTypeOperator_trefoil]
  norm_num

/-- For the Jones operator at `t = 2`, the braid `σ_1⁻³` on two strings, whose closure is the
mirror image of the trefoil of `σ_1³`, has `T_{S,1} = (q + q³ - q⁴) • id` at `q = t⁴ = 16`: the
inverse letters use `R⁻¹` and the power `a^{+3}`. -/
theorem alexanderTypeOperator_jones_mirrorTrefoil :
    jonesYB.alexanderTypeOperator 1 [(0, false), (0, false), (0, false)] =
      ((16 : ℚ) + 16 ^ 3 - 16 ^ 4) • 1 := by
  rw [alexanderTypeOperator_mirrorTrefoil]
  norm_num

/-- The operator `T_{S,1}` of the Jones operator tells the trefoil of `σ_1³` from its mirror
image, the closure of `σ_1⁻³`. -/
theorem alexanderTypeOperator_jones_trefoil_ne :
    jonesYB.alexanderTypeOperator 1 [(0, true), (0, true), (0, true)] ≠
      jonesYB.alexanderTypeOperator 1 [(0, false), (0, false), (0, false)] := by
  rw [alexanderTypeOperator_trefoil, alexanderTypeOperator_mirrorTrefoil]
  intro h
  have h1 := LinearMap.congr_fun h (Pi.single 0 1)
  have h2 := congrFun h1 0
  simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h2
  norm_num at h2

/-- For the Jones operator at `t = 2`, the braid `σ_1²` on two strings, whose closure is the Hopf
link, has `T_{S,1} = t⁻² (1 + t⁻⁸) • id = (257/1024) • id`. -/
theorem alexanderTypeOperator_jones_hopf :
    jonesYB.alexanderTypeOperator 1 [(0, true), (0, true)] = (257 / 1024 : ℚ) • 1 :=
  alexanderTypeOperator_hopf

/-- Turaev's invariant of the Jones operator at `t = 2` on two strings: the trefoil of `σ_1³` has
`T_S = (t² + t⁻²) (q + q³ - q⁴)` at `q = t⁻⁴ = 1/16`, its mirror image, the closure of `σ_1⁻³`, has
the same expression at `q = 16`, the Hopf link of `σ_1²` has `4369/4096`, and the unknot of `σ_1`
has `t² + t⁻² = 17/4`. -/
theorem turaevInvariant_jones :
    jonesYB.turaevInvariant 2 [(0, true), (0, true), (0, true)] =
        17 / 4 * ((1 / 16 : ℚ) + (1 / 16) ^ 3 - (1 / 16) ^ 4) ∧
      jonesYB.turaevInvariant 2 [(0, false), (0, false), (0, false)] =
        17 / 4 * ((16 : ℚ) + 16 ^ 3 - 16 ^ 4) ∧
      jonesYB.turaevInvariant 2 [(0, true), (0, true)] = 4369 / 4096 ∧
      jonesYB.turaevInvariant 2 [(0, true)] = 17 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← trace_μ_mul_alexanderTypeOperator jonesYB 1, alexanderTypeOperator_jones_trefoil,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, trace_jonesMu, mul_comm]
  · rw [← trace_μ_mul_alexanderTypeOperator jonesYB 1, alexanderTypeOperator_jones_mirrorTrefoil,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, trace_jonesMu, mul_comm]
  · rw [← trace_μ_mul_alexanderTypeOperator jonesYB 1, alexanderTypeOperator_jones_hopf,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, trace_jonesMu]
    norm_num
  · rw [(turaevInvariant_unknot jonesYB).2.1, trace_jonesMu]
    show ((1 : ℚˣ)⁻¹ : ℚˣ) * (17 / 4 : ℚ) = 17 / 4
    simp

/-- Turaev's invariant of the Jones operator tells the two trefoil knots apart. -/
theorem turaevInvariant_jones_trefoil_ne :
    jonesYB.turaevInvariant 2 [(0, true), (0, true), (0, true)] ≠
      jonesYB.turaevInvariant 2 [(0, false), (0, false), (0, false)] := by
  rw [turaevInvariant_jones.1, turaevInvariant_jones.2.1]
  norm_num

/-- The skein relation of the Jones polynomial in the normalisation of `T_S`,
`t⁴ T_S(L₊) - t⁻⁴ T_S(L₋) = (t² - t⁻²) T_S(L₀)`, between the trefoil of `σ_1³`, the unknot of
`σ_1` and the Hopf link of `σ_1²`, at `t = 2`. -/
theorem turaevInvariant_jones_skein :
    16 * jonesYB.turaevInvariant 2 [(0, true), (0, true), (0, true)] -
        1 / 16 * jonesYB.turaevInvariant 2 [(0, true)] =
      15 / 4 * jonesYB.turaevInvariant 2 [(0, true), (0, true)] := by
  rw [turaevInvariant_jones.1, turaevInvariant_jones.2.2.1, turaevInvariant_jones.2.2.2]
  norm_num

end JonesOperator

/-! ### The Alexander operator: Alexander type with `Sp_1(μ) = 0` -/

section AlexanderOperator

open AkutsuDeguchiOhtsukiAlexanderExample

/-- Example: the R-matrix of the Alexander polynomial at `t = 4` on `ℚ²` is the `R` of an
enhanced Yang–Baxter operator with `a = t^{1/2} = 2`, `b = t^{-1/2} = 1/2` and an enhancement
`μ = diag(1, -1)` of trace `0`. It is no flip: `R ∘ R ≠ id`. -/
theorem alexanderYB_data :
    ((alexanderYB.a : ℚˣ) : ℚ) = 2 ∧ ((alexanderYB.b : ℚˣ) : ℚ) = 1 / 2 ∧
      LinearMap.trace ℚ (Fin 2 → ℚ) alexanderYB.μ.toLinearMap = 0 ∧
      alexanderYB.R.toLinearMap * alexanderYB.R.toLinearMap ≠ 1 :=
  ⟨rfl, rfl, trace_μ, alexR_mul_self_ne_one⟩

/-- Example: the Alexander operator at `t = 4` is of Alexander type, although the trace of its
enhancement is `0`: for every braid word on any number of strings, `T_{S,1}(ξ)` commutes with the
raising and the lowering operator of the plane, so it is a scalar. -/
theorem isAlexanderType_alexander : alexanderYB.IsAlexanderType :=
  (isAlexanderType_iff _).2 exists_alexanderTypeOperator_eq_smul_one

/-- For the Alexander operator Turaev's invariant vanishes on every braid word, while
`T_{S,1}` does not: the invariant of the source's regime `Sp_1(μ) = 0` is `c(ξ)`. -/
theorem turaevInvariant_alexander (n : ℕ) (w : List (Fin n × Bool)) :
    alexanderYB.turaevInvariant (n + 1) w = 0 :=
  turaevInvariant_eq_zero_of_isAlexanderType _ isAlexanderType_alexander trace_μ n w

/-- The values of `c(ξ)` for the Alexander operator at `t = 4`: `2` on the unknot, as the
closure of the trivial braid on one string and of `σ_1` and `σ_1⁻¹` on two strings; `0` on the
unlink of two components; `-3` on the Hopf link of `σ_1²` and `3` on the Hopf link of `σ_1⁻²`;
`13/2` on the trefoil of `σ_1³` and on its mirror image, the closure of `σ_1⁻³`. -/
theorem alexanderTypeInvariant_alexander (h : alexanderYB.IsAlexanderType) :
    alexanderYB.alexanderTypeInvariant h 0 [] = 2 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, true)] = 2 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, false)] = 2 ∧
      alexanderYB.alexanderTypeInvariant h 1 [] = 0 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true)] = -3 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, false), (0, false)] = 3 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true), (0, true)] = 13 / 2 ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, false), (0, false), (0, false)] = 13 / 2 := by
  have hb : ((alexanderYB.b⁻¹ : ℚˣ) : ℚ) = 2 := by
    show ((alexB⁻¹ : ℚˣ) : ℚ) = 2
    simp [alexB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alexanderTypeInvariant_zero, hb]
  · rw [(alexanderTypeInvariant_sigma _ h).1, hb]
  · rw [(alexanderTypeInvariant_sigma _ h).2, hb]
  · rw [alexanderTypeInvariant_nil, trace_μ, pow_one, mul_zero]
  · exact (alexanderTypeInvariant_eq_iff _ h 1 _ _).2 alexanderTypeOperator_hopf
  · exact (alexanderTypeInvariant_eq_iff _ h 1 _ _).2 alexanderTypeOperator_hopf_inv
  · exact (alexanderTypeInvariant_eq_iff _ h 1 _ _).2 alexanderTypeOperator_trefoil
  · exact (alexanderTypeInvariant_eq_iff _ h 1 _ _).2 alexanderTypeOperator_mirrorTrefoil

/-- The scalar `c(ξ)` of the Alexander operator tells the Hopf link of `σ_1²` from the Hopf link
of `σ_1⁻²`, whose linking numbers are `1` and `-1`: a letter `σ_i` uses `R` and the power `a⁻¹`,
a letter `σ_i⁻¹` uses `R⁻¹` and the power `a`. -/
theorem alexanderTypeInvariant_alexander_hopf_ne (h : alexanderYB.IsAlexanderType) :
    alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true)] ≠
      alexanderYB.alexanderTypeInvariant h 1 [(0, false), (0, false)] := by
  rw [(alexanderTypeInvariant_alexander h).2.2.2.2.1,
    (alexanderTypeInvariant_alexander h).2.2.2.2.2.1]
  norm_num

/-- The skein relation of the Alexander–Conway polynomial,
`c(L₊) - c(L₋) = (t^{-1/2} - t^{1/2}) c(L₀)` at `t = 4`: between the trefoil of `σ_1³`, the
unknot of `σ_1` and the Hopf link of `σ_1²`, and between the Hopf link of `σ_1²`, the unlink of
the trivial braid on two strings and the unknot of `σ_1`. -/
theorem alexanderTypeInvariant_alexander_skein (h : alexanderYB.IsAlexanderType) :
    alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true), (0, true)] -
          alexanderYB.alexanderTypeInvariant h 1 [(0, true)] =
        (1 / 2 - 2) * alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true)] ∧
      alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true)] -
          alexanderYB.alexanderTypeInvariant h 1 [] =
        (1 / 2 - 2) * alexanderYB.alexanderTypeInvariant h 1 [(0, true)] := by
  obtain ⟨-, h1, -, h0, h2, -, h3, -⟩ := alexanderTypeInvariant_alexander h
  rw [h0, h1, h2, h3]
  norm_num

/-- The Alexander polynomial of the trefoil: `c(ξ)` of `σ_1³`, divided by the value on the
unknot, is `t - 1 + t⁻¹` at `t = 4`. -/
theorem alexanderTypeInvariant_alexander_trefoil (h : alexanderYB.IsAlexanderType) :
    alexanderYB.alexanderTypeInvariant h 1 [(0, true), (0, true), (0, true)] /
        alexanderYB.alexanderTypeInvariant h 0 [] = 4 - 1 + 4⁻¹ := by
  obtain ⟨h0, -, -, -, -, -, h3, -⟩ := alexanderTypeInvariant_alexander h
  rw [h0, h3]
  norm_num

end AlexanderOperator

/-! ### The Alexander R-matrix with a parameter `q`, over every field -/

section AlexanderParameter

open AlexanderOperator

/-- The Alexander R-matrix `S = (R, μ, 1, q)` on the plane `K²`, for a field `K` and `q ≠ 0`:
`R` sends `e₀ ⊗ e₀` to `q e₀ ⊗ e₀`, `e₀ ⊗ e₁` to `e₁ ⊗ e₀`, `e₁ ⊗ e₀` to
`e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀` and `e₁ ⊗ e₁` to `-q⁻¹ e₁ ⊗ e₁`; the enhancement is
`μ = diag(1, -1)`, and `a = 1`, `b = q`. -/
theorem alexYB_apply {K : Type*} [Field K] (q : Kˣ) :
    (alexYB q).R (Pi.single 0 1 ⊗ₜ[K] Pi.single 0 1) =
        (q : K) • (Pi.single 0 1 ⊗ₜ[K] Pi.single 0 1) ∧
      (alexYB q).R (Pi.single 0 1 ⊗ₜ[K] Pi.single 1 1) = Pi.single 1 1 ⊗ₜ[K] Pi.single 0 1 ∧
      (alexYB q).R (Pi.single 1 1 ⊗ₜ[K] Pi.single 0 1) =
        Pi.single 0 1 ⊗ₜ[K] Pi.single 1 1 +
          ((q : K) - (q : K)⁻¹) • (Pi.single 1 1 ⊗ₜ[K] Pi.single 0 1) ∧
      (alexYB q).R (Pi.single 1 1 ⊗ₜ[K] Pi.single 1 1) =
        (-(q : K)⁻¹) • (Pi.single 1 1 ⊗ₜ[K] Pi.single 1 1) ∧
      (alexYB q).μ (Pi.single 0 1) = Pi.single 0 1 ∧
      (alexYB q).μ (Pi.single 1 1) = -Pi.single 1 1 ∧
      (alexYB q).a = 1 ∧ (alexYB q).b = q := by
  have hR : ∀ i j : Fin 2, (alexYB q).R (Pi.single i 1 ⊗ₜ[K] Pi.single j 1) =
      ∑ x : Fin 2 × Fin 2, alexMat (q : K) x (i, j) •
        ((Pi.single x.1 1 : Fin 2 → K) ⊗ₜ[K] (Pi.single x.2 1 : Fin 2 → K)) := by
    intro i j
    have h := Matrix.toLin_self (AlexanderOperator.bVV K) (AlexanderOperator.bVV K)
      (alexMat (q : K)) (i, j)
    simp only [Module.Basis.tensorProduct_apply', Pi.basisFun_apply] at h
    exact h
  have hμ : ∀ i : Fin 2, (alexYB q).μ (Pi.single i 1) =
      ∑ x : Fin 2, (muMat : Matrix (Fin 2) (Fin 2) K) x i • (Pi.single x 1 : Fin 2 → K) := by
    intro i
    have h := Matrix.toLin_self (AlexanderOperator.bV K) (AlexanderOperator.bV K)
      (muMat : Matrix (Fin 2) (Fin 2) K) i
    simp only [Pi.basisFun_apply] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [hR]
    simp [alexMat]
  · rw [hR]
    simp [Fintype.sum_prod_type, alexMat]
  · rw [hR]
    simp [Fintype.sum_prod_type, alexMat]
  · rw [hR]
    simp [alexMat]
  · rw [hμ]
    simp [muMat]
  · rw [hμ]
    simp [muMat]

/-- The enhancement of the Alexander R-matrix has `Sp_1(μ) = 0`. -/
theorem trace_μ_alexYB {K : Type*} [Field K] (q : Kˣ) :
    LinearMap.trace K (Fin 2 → K) (alexYB q).μ.toLinearMap = 0 :=
  trace_alexMu

/-- Turaev's invariant of the Alexander R-matrix vanishes on every braid, over every field. -/
theorem turaevInvariant_alexYB {K : Type*} [Field K] (q : Kˣ) (n : ℕ)
    (w : List (Fin n × Bool)) : (alexYB q).turaevInvariant (n + 1) w = 0 := by
  rw [EnhancedYangBaxterOperator.turaevInvariant]
  exact mul_eq_zero_of_right _ (trace_braidWordHom_alexR q n (FreeGroup.mk w))

/-- Example in the source's regime `Sp_1(μ) = 0`: the Alexander R-matrix is of Alexander type,
over every field in which `2 ≠ 0`. Here no `T_{S,1}(ξ)` is a scalar for a reason of dimension or
of symmetry under all automorphisms of the plane. -/
theorem isAlexanderType_alexYB {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (q : Kˣ) :
    (alexYB q).IsAlexanderType :=
  (isAlexanderType_iff _).2 fun n w => by
    obtain ⟨c, hc⟩ := conj_iterated_eq_smul_one (P := TensorPower.partialTraceToOne) rfl
      (fun _ => rfl) h2 q n (FreeGroup.mk w)
    refine ⟨(((alexYB q).a ^ (-GeometricBraid.wordWrithe w) *
      (alexYB q).b ^ (-((n : ℤ) + 1)) : Kˣ) : K) * c, ?_⟩
    rw [EnhancedYangBaxterOperator.alexanderTypeOperator, mul_smul]
    exact congrArg _ hc


/-- Two strings, the braids `σ_1²` and `σ_1⁻²`, for every enhanced Yang–Baxter operator:
`T_{S,1}(σ_1^{±2}) = a^{∓2} b⁻² Sp_2(R^{±2} ∘ (id ⊗ μ))`. -/
theorem alexanderTypeOperator_sq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : EnhancedYangBaxterOperator K V) :
    S.alexanderTypeOperator 1 [(0, true), (0, true)] =
        ((S.a ^ (-2 : ℤ) * S.b ^ (-2 : ℤ) : Kˣ) : K) • LinearMap.partialTrace K V V
          (S.R.toLinearMap * S.R.toLinearMap * S.μ.toLinearMap.lTensor V) ∧
      S.alexanderTypeOperator 1 [(0, false), (0, false)] =
        ((S.a ^ (2 : ℤ) * S.b ^ (-2 : ℤ) : Kˣ) : K) • LinearMap.partialTrace K V V
          (S.R.symm.toLinearMap * S.R.symm.toLinearMap * S.μ.toLinearMap.lTensor V) := by
  refine ⟨?_, ?_⟩
  · rw [EnhancedYangBaxterOperator.alexanderTypeOperator, braidWordHom_two_sq,
      conj_iterated_two (P := TensorPower.partialTraceToOne) rfl (fun _ => rfl)]
    rfl
  · rw [EnhancedYangBaxterOperator.alexanderTypeOperator, braidWordHom_two_sq,
      conj_iterated_two (P := TensorPower.partialTraceToOne) rfl (fun _ => rfl)]
    rfl

/-- The Alexander R-matrix tells a braid from its mirror image: on two strings,
`T_{S,1}(σ_1²) = (1 - q⁻²) • id` and `T_{S,1}(σ_1⁻²) = (q⁻² - 1) • id`, for the closures of
`σ_1²` and of `σ_1⁻²`, the Hopf links with the linking numbers `1` and `-1`. An operator built
with `R⁻¹` for `σ_1` and with `a^{w(ξ)}` would exchange the two values. -/
theorem alexanderTypeOperator_alexYB_sq {K : Type*} [Field K] (q : Kˣ) :
    (alexYB q).alexanderTypeOperator 1 [(0, true), (0, true)] = (1 - ((q : K)⁻¹) ^ 2) • 1 ∧
      (alexYB q).alexanderTypeOperator 1 [(0, false), (0, false)] =
        (((q : K)⁻¹) ^ 2 - 1) • 1 := by
  have hq := q.ne_zero
  have ha : (alexYB q).a = 1 := rfl
  have hb : (alexYB q).b = q := rfl
  have hu : (((1 : Kˣ) ^ (-2 : ℤ) * q ^ (-2 : ℤ) : Kˣ) : K) = ((q : K)⁻¹) ^ 2 := by
    rw [one_zpow, one_mul, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      ← inv_zpow]
    norm_cast
  have hu' : (((1 : Kˣ) ^ (2 : ℤ) * q ^ (-2 : ℤ) : Kˣ) : K) = ((q : K)⁻¹) ^ 2 := by
    rw [one_zpow, one_mul, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      ← inv_zpow]
    norm_cast
  refine ⟨?_, ?_⟩
  · rw [(alexanderTypeOperator_sq (alexYB q)).1, ha, hb, hu]
    show _ • LinearMap.partialTrace K (Fin 2 → K) (Fin 2 → K)
      ((alexR q).toLinearMap * (alexR q).toLinearMap * alexMu.toLinearMap.lTensor _) = _
    rw [partialTrace_alexR_sq, smul_smul]
    congr 1
    field_simp
  · rw [(alexanderTypeOperator_sq (alexYB q)).2, ha, hb, hu']
    show _ • LinearMap.partialTrace K (Fin 2 → K) (Fin 2 → K)
      ((alexR q).symm.toLinearMap * (alexR q).symm.toLinearMap * alexMu.toLinearMap.lTensor _) = _
    rw [partialTrace_alexR_symm_sq, smul_smul]
    congr 1
    field_simp

/-- The scalar `c(ξ)` of the Alexander R-matrix, where `Sp_1(μ) = 0` and Turaev's invariant
vanishes: `c = q⁻¹` on the trivial braid on one string, `c = 0` on the trivial braid on two
strings, `c = 1 - q⁻²` on `σ_1²` and `c = q⁻² - 1` on `σ_1⁻²`. So `c(ξ)` is not the quotient of
`T_S(ξ)` by `Sp_1(μ)`, which would be `0 / 0`. -/
theorem alexanderTypeInvariant_alexYB {K : Type*} [Field K] (q : Kˣ)
    (hS : (alexYB q).IsAlexanderType) :
    (alexYB q).alexanderTypeInvariant hS 0 [] = (q : K)⁻¹ ∧
      (alexYB q).alexanderTypeInvariant hS 1 [] = 0 ∧
      (alexYB q).alexanderTypeInvariant hS 1 [(0, true), (0, true)] = 1 - ((q : K)⁻¹) ^ 2 ∧
      (alexYB q).alexanderTypeInvariant hS 1 [(0, false), (0, false)] = ((q : K)⁻¹) ^ 2 - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [alexanderTypeInvariant_zero]
    exact Units.val_inv_eq_inv_val q
  · rw [alexanderTypeInvariant_nil, trace_μ_alexYB, pow_one, mul_zero]
  · exact (alexanderTypeInvariant_eq_iff _ hS 1 _ _).2 (alexanderTypeOperator_alexYB_sq q).1
  · exact (alexanderTypeInvariant_eq_iff _ hS 1 _ _).2 (alexanderTypeOperator_alexYB_sq q).2

/-- The source's setting `ℂ²`: there is an enhanced Yang–Baxter operator of Alexander type on
`ℂ²` with `Sp_1(μ) = 0` whose scalar `c(ξ)` takes different values on `σ_1²` and on `σ_1⁻²`:
the Alexander R-matrix at `q = 2`, with the values `3/4` and `-3/4`. -/
theorem exists_isAlexanderType_complex :
    ∃ (S : EnhancedYangBaxterOperator ℂ (Fin 2 → ℂ)) (hS : S.IsAlexanderType),
      LinearMap.trace ℂ (Fin 2 → ℂ) S.μ.toLinearMap = 0 ∧
        S.alexanderTypeInvariant hS 1 [(0, true), (0, true)] = 3 / 4 ∧
        S.alexanderTypeInvariant hS 1 [(0, false), (0, false)] = -3 / 4 := by
  refine ⟨alexYB (Units.mk0 2 two_ne_zero), isAlexanderType_alexYB two_ne_zero _,
    trace_μ_alexYB _, ?_, ?_⟩
  · rw [(alexanderTypeInvariant_alexYB _ _).2.2.1, Units.val_mk0]
    norm_num
  · rw [(alexanderTypeInvariant_alexYB _ _).2.2.2, Units.val_mk0]
    norm_num

/-- The two forms of the Alexander R-matrix give the same scalars: the form with the parameter
`q`, at `q = 1/2` over `ℚ`, and the operator `alexanderYB` at `t = q⁻² = 4` have the same `c(ξ)`
on the unknot, on the unlink of two components and on the two Hopf links. -/
theorem alexanderTypeInvariant_alexYB_eq_alexander
    (h : (alexYB (Units.mk0 (1 / 2 : ℚ) (by norm_num))).IsAlexanderType)
    (h' : AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB.IsAlexanderType) :
    (alexYB (Units.mk0 (1 / 2 : ℚ) (by norm_num))).alexanderTypeInvariant h 0 [] =
        AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB.alexanderTypeInvariant h' 0 [] ∧
      (alexYB (Units.mk0 (1 / 2 : ℚ) (by norm_num))).alexanderTypeInvariant h 1 [] =
        AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB.alexanderTypeInvariant h' 1 [] ∧
      (alexYB (Units.mk0 (1 / 2 : ℚ) (by norm_num))).alexanderTypeInvariant h 1
          [(0, true), (0, true)] =
        AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB.alexanderTypeInvariant h' 1
          [(0, true), (0, true)] ∧
      (alexYB (Units.mk0 (1 / 2 : ℚ) (by norm_num))).alexanderTypeInvariant h 1
          [(0, false), (0, false)] =
        AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB.alexanderTypeInvariant h' 1
          [(0, false), (0, false)] := by
  obtain ⟨h0, h1, h2, h3⟩ := alexanderTypeInvariant_alexYB _ h
  obtain ⟨k0, -, -, k1, k2, k3, -, -⟩ := alexanderTypeInvariant_alexander h'
  rw [h0, h1, h2, h3, k0, k1, k2, k3, Units.val_mk0]
  norm_num

end AlexanderParameter

/-! ### Invariance of `T_{S,1}` and of `c(ξ)` -/

section Invariance

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- `T_{S,1}` is a function of the braid: two words on `n + 1` strings with the same product in
the braid group have the same operator. The relations of the braid group are respected. -/
theorem alexanderTypeOperator_congr (n : ℕ) (w w' : List (Fin n × Bool))
    (h : TuraevBraid.wordProd (n + 1) w = TuraevBraid.wordProd (n + 1) w') :
    S.alexanderTypeOperator n w = S.alexanderTypeOperator n w' := by
  have hb : QuantumGroup.braidWordHom S.R (n + 1) (FreeGroup.mk w) =
      QuantumGroup.braidWordHom S.R (n + 1) (FreeGroup.mk w') := by
    rw [← TuraevBraid.braidGroupRep_wordProd S (n + 1) (TuraevBraid.braidRelations S (n + 1)), h,
      TuraevBraid.braidGroupRep_wordProd]
  have hw : GeometricBraid.wordWrithe w = GeometricBraid.wordWrithe w' := by
    have h' := congrArg (TuraevBraid.writheHom (n + 1)) h
    rw [TuraevBraid.writheHom_wordProd, TuraevBraid.writheHom_wordProd] at h'
    exact Multiplicative.ofAdd.injective h'
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    EnhancedYangBaxterOperator.alexanderTypeOperator, hb, hw]

/-- The scalar `c(ξ)` is a function of the braid: two words with the same product in the braid
group have the same scalar. -/
theorem alexanderTypeInvariant_congr (hS : S.IsAlexanderType) (n : ℕ) (w w' : List (Fin n × Bool))
    (h : TuraevBraid.wordProd (n + 1) w = TuraevBraid.wordProd (n + 1) w') :
    S.alexanderTypeInvariant hS n w = S.alexanderTypeInvariant hS n w' := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [alexanderTypeInvariant_of_subsingleton, alexanderTypeInvariant_of_subsingleton]
  · exact (alexanderTypeInvariant_eq_iff S hS n w _).2
      ((alexanderTypeOperator_congr S n w w' h).trans
        (alexanderTypeOperator_eq_alexanderTypeInvariant_smul S hS n w'))

/-- Invariance under the relations between braid words: `c(σ_1 σ_2 σ_1) = c(σ_2 σ_1 σ_2)` on
three strings, `c(σ_1 σ_3) = c(σ_3 σ_1)` on four strings, and `c(σ_1 σ_1⁻¹) = c(1)` on two
strings. -/
theorem alexanderTypeInvariant_relations (hS : S.IsAlexanderType) :
    S.alexanderTypeInvariant hS 2 [(0, true), (1, true), (0, true)] =
        S.alexanderTypeInvariant hS 2 [(1, true), (0, true), (1, true)] ∧
      S.alexanderTypeInvariant hS 3 [(0, true), (2, true)] =
        S.alexanderTypeInvariant hS 3 [(2, true), (0, true)] ∧
      S.alexanderTypeInvariant hS 1 [(0, true), (0, false)] = S.alexanderTypeInvariant hS 1 [] := by
  refine ⟨alexanderTypeInvariant_congr S hS 2 _ _ ?_, alexanderTypeInvariant_congr S hS 3 _ _ ?_,
    alexanderTypeInvariant_congr S hS 1 _ _ ?_⟩
  · simp only [TuraevBraid.wordProd, List.map_cons, List.map_nil, if_true, List.prod_cons,
      List.prod_nil, mul_one]
    rw [← mul_assoc, ← mul_assoc]
    exact BraidGroup.sigma_braid_of_succ (n := 3) 0 1 rfl
  · simp only [TuraevBraid.wordProd, List.map_cons, List.map_nil, if_true, List.prod_cons,
      List.prod_nil, mul_one]
    exact (BraidGroup.sigma_commute_of_lt (n := 4) 0 2 (by decide)).eq
  · simp [TuraevBraid.wordProd]

/-- The scalar `c(ξ)` does not change under stabilisation: a last string added and braided once
with its neighbour, after the word. The closure is the same link with the same string cut
open. -/
theorem alexanderTypeInvariant_stabilise (hS : S.IsAlexanderType) (n : ℕ)
    (w : List (Fin n × Bool)) (ε : Bool) :
    S.alexanderTypeInvariant hS (n + 1)
        ((w.map fun l => (l.1.castSucc, l.2)) ++ [(Fin.last n, ε)]) =
      S.alexanderTypeInvariant hS n w := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [alexanderTypeInvariant_of_subsingleton, alexanderTypeInvariant_of_subsingleton]
  · exact (alexanderTypeInvariant_eq_iff S hS (n + 1) _ _).2
      ((alexanderTypeOperator_stabilise S n w ε).trans
        (alexanderTypeOperator_eq_alexanderTypeInvariant_smul S hS n w))

/-- If `Sp_1(μ) ≠ 0`, the scalar `c(ξ)` is Turaev's invariant divided by `Sp_1(μ)`. -/
theorem alexanderTypeInvariant_eq_div (hS : S.IsAlexanderType)
    (hμ : LinearMap.trace K V S.μ.toLinearMap ≠ 0) (n : ℕ) (w : List (Fin n × Bool)) :
    S.alexanderTypeInvariant hS n w =
      S.turaevInvariant (n + 1) w / LinearMap.trace K V S.μ.toLinearMap := by
  rw [eq_div_iff hμ, mul_comm]
  exact trace_mul_alexanderTypeInvariant S hS n w

/-- If `Sp_1(μ) ≠ 0`, the scalar `c(ξ)` is invariant under the Markov moves: it is a function of
the braid that takes the same value on two braids that differ by a conjugation in a braid group
or by a stabilisation or its inverse, the moves between braids with the same closure. A
conjugation may move the string that is left open. -/
theorem alexanderTypeInvariant_markov (hS : S.IsAlexanderType)
    (hμ : LinearMap.trace K V S.μ.toLinearMap ≠ 0) :
    ∃ T : (Σ n, BraidGroup n) → K,
      (∀ (n : ℕ) (w : List (Fin n × Bool)),
        T ⟨n + 1, TuraevBraid.wordProd (n + 1) w⟩ = S.alexanderTypeInvariant hS n w) ∧
      ∀ x y, BraidGroup.MarkovMove x y → T x = T y := by
  obtain ⟨T, hT, hM⟩ := turaevInvariant_markov S
  refine ⟨fun x => T x / LinearMap.trace K V S.μ.toLinearMap, fun n w => ?_, fun x y h => ?_⟩
  · rw [alexanderTypeInvariant_eq_div S hS hμ]
    exact congrArg (· / _) (hT (n + 1) w)
  · exact congrArg (· / _) (hM x y h)

end Invariance

/-! ### Conjugate braid words: the string that is cut -/

section Conjugation

open AkutsuDeguchiOhtsukiAlexanderExample

/-- For every enhanced Yang–Baxter operator, conjugation by a braid word `η` that avoids the
first string does not change `T_{S,1}`: the words `η ξ η⁻¹` and `ξ` on `k + 2` strings, with `η`
a word in `σ_2, …, σ_{k+1}`, give the same endomorphism, by the cyclicity of the trace over the
closed strings. -/
theorem alexanderTypeOperator_conj_succ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : EnhancedYangBaxterOperator K V) (k : ℕ)
    (u : List (Fin k × Bool)) (w : List (Fin (k + 1) × Bool)) :
    S.alexanderTypeOperator (k + 1)
        ((u.map fun x => (x.1.succ, x.2)) ++ w ++
          FreeGroup.invRev (u.map fun x => (x.1.succ, x.2))) =
      S.alexanderTypeOperator (k + 1) w :=
  AkutsuDeguchiOhtsukiConjugation.alexanderTypeOperator_conj_succ S k u w

/-- For every operator of Alexander type, the scalar `c(ξ)` does not change under conjugation
by a braid word that avoids the first string. -/
theorem alexanderTypeInvariant_conj_succ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : EnhancedYangBaxterOperator K V) (hS : S.IsAlexanderType)
    (k : ℕ) (u : List (Fin k × Bool)) (w : List (Fin (k + 1) × Bool)) :
    S.alexanderTypeInvariant hS (k + 1)
        ((u.map fun x => (x.1.succ, x.2)) ++ w ++
          FreeGroup.invRev (u.map fun x => (x.1.succ, x.2))) =
      S.alexanderTypeInvariant hS (k + 1) w := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [alexanderTypeInvariant_of_subsingleton, alexanderTypeInvariant_of_subsingleton]
  · rw [alexanderTypeInvariant_eq_iff, alexanderTypeOperator_conj_succ]
    exact alexanderTypeOperator_eq_alexanderTypeInvariant_smul S hS _ w

/-- For the Alexander operator at `t = 4`, whose enhancement has trace `0`, conjugate braid
words have the same `T_{S,1}`: for all words `η` and `ξ` on the same number of strings, `η ξ η⁻¹`
and `ξ` give the same endomorphism. A conjugation by `σ_1^{±1}` moves the open first string, so
the cut may be made on any string of the braid. -/
theorem alexanderTypeOperator_alexander_conj (n : ℕ) (u w : List (Fin n × Bool)) :
    alexanderYB.alexanderTypeOperator n (u ++ w ++ FreeGroup.invRev u) =
      alexanderYB.alexanderTypeOperator n w :=
  alexanderTypeOperator_conj n u w

/-- For the Alexander operator at `t = 4`, the scalar `c(ξ)` is the same on conjugate braid
words: it does not depend on the string, nor on the component of the closure, on which the braid
is cut open. -/
theorem alexanderTypeInvariant_alexander_conj (h : alexanderYB.IsAlexanderType) (n : ℕ)
    (u w : List (Fin n × Bool)) :
    alexanderYB.alexanderTypeInvariant h n (u ++ w ++ FreeGroup.invRev u) =
      alexanderYB.alexanderTypeInvariant h n w := by
  rw [alexanderTypeInvariant_eq_iff, alexanderTypeOperator_alexander_conj]
  exact alexanderTypeOperator_eq_alexanderTypeInvariant_smul _ h n w

/-- Example: on three strings the braid `σ_1³ σ_2²` closes to a trefoil knot with an unknot
linked to it, and its first string lies on the trefoil. In the conjugate by the half twist
`η = σ_1 σ_2 σ_1`, which exchanges the first and the third string, the first string lies on the
unknot. The Alexander operator gives both words the same scalar. -/
theorem alexanderTypeInvariant_alexander_cut (h : alexanderYB.IsAlexanderType) :
    alexanderYB.alexanderTypeInvariant h 2
        [(0, true), (1, true), (0, true), (0, true), (0, true), (0, true), (1, true), (1, true),
          (0, false), (1, false), (0, false)] =
      alexanderYB.alexanderTypeInvariant h 2
        [(0, true), (0, true), (0, true), (1, true), (1, true)] :=
  alexanderTypeInvariant_alexander_conj h 2 [(0, true), (1, true), (0, true)]
    [(0, true), (0, true), (0, true), (1, true), (1, true)]

end Conjugation

end AkutsuDeguchiOhtsukiSanity
