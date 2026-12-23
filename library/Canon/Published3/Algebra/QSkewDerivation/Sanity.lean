import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.Links3.Nichols.SkewDerivation
import Canon.Published3.Algebra.QSkewDerivation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Basic

/-!
# Tests for the `q`-skew derivations

* The derivative of the quantum calculus, `X^n ↦ (1 + q + ⋯ + q^(n-1)) X^(n-1)`, is the one `q`-skew
  derivation of the polynomials with the twist `X ↦ q X` and the value `1` at `X`.
* The left skew derivations of the free algebra of a diagonal braiding are `q`-skew, and so are the
  right ones on the opposite algebra.
* For `q = 1` and the identity as twist we get the derivations of Mathlib.
* If `q` is a primitive `N`-th root of unity, then the `N`-th power of a `q`-skew `τ`-derivation is
  a `τ^N`-derivation.
-/

namespace Published3.IsQSkewDerivation

open Polynomial TensorProduct

section Ring

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {q : k} {τ : A →ₐ[k] A} {δ : A →ₗ[k] A}

/-- A skew derivation vanishes at `1`. -/
theorem map_one (h : IsQSkewDerivation q τ δ) : δ 1 = 0 := by
  simpa using h.map_mul 1 1

/-- The difference of an endomorphism and the identity is a skew derivation, for `q = 1`. -/
theorem sub_id (τ : A →ₐ[k] A) : IsQSkewDerivation 1 τ (τ.toLinearMap - LinearMap.id) where
  map_mul a b := by
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, _root_.map_mul,
      mul_sub, sub_mul, sub_add_sub_cancel]
  map_twist a := by simp

end Ring

/-- For `q = 1` and the identity as twist, the `q`-skew derivations of a commutative algebra are the
derivations. -/
theorem one_id_iff {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {δ : A →ₗ[k] A} :
    IsQSkewDerivation 1 (AlgHom.id k A) δ ↔ ∃ D : Derivation k A A, D.toLinearMap = δ := by
  constructor
  · intro h
    refine ⟨Derivation.mk' δ fun a b => ?_, rfl⟩
    have := h.map_mul a b
    simp only [AlgHom.id_apply] at this
    rw [this, smul_eq_mul, smul_eq_mul, mul_comm b]
  · rintro ⟨D, rfl⟩
    exact ⟨fun a b => by simp [mul_comm b], fun a => by simp⟩

section Polynomial

variable {k : Type*} [CommRing k] {q : k} {δ : k[X] →ₗ[k] k[X]}

/-- The values of the derivative of the quantum calculus. -/
theorem map_X_pow (h : IsQSkewDerivation q (aeval (C q * X)) δ) (hX : δ X = 1) (n : ℕ) :
    δ (X ^ n) = C (∑ i ∈ Finset.range n, q ^ i) * X ^ (n - 1) := by
  induction n with
  | zero => simpa using h.map_one
  | succ n ih =>
    rw [pow_succ, h.map_mul, hX, ih, Finset.sum_range_succ]
    rcases n with _ | n
    · simp
    · simp [mul_pow, pow_succ, mul_assoc]
      ring

/-- **The derivative of the quantum calculus.** There is just one `q`-skew derivation of the
polynomials with the twist `X ↦ q X` and the value `1` at `X`. -/
theorem existsUnique_polynomial (q : k) : ∃! δ : k[X] →ₗ[k] k[X],
    IsQSkewDerivation q (aeval (C q * X)) δ ∧ δ X = 1 := by
  let D : k[X] →ₗ[k] k[X] := lsum fun n =>
    monomial (n - 1) ∘ₗ LinearMap.mulLeft k (∑ i ∈ Finset.range n, q ^ i)
  have hD (n : ℕ) (a : k) : D (monomial n a) =
      monomial (n - 1) ((∑ i ∈ Finset.range n, q ^ i) * a) := by
    simp [D, lsum_apply]
  have hτ (n : ℕ) (a : k) : aeval (C q * X) (monomial n a) = monomial n (q ^ n * a) := by
    rw [aeval_monomial, mul_pow, ← C_pow, ← mul_assoc, algebraMap_eq, ← C_mul,
      C_mul_X_pow_eq_monomial, mul_comm a]
  have hs (m n : ℕ) : ∑ i ∈ Finset.range (m + n), q ^ i =
      q ^ m * ∑ i ∈ Finset.range n, q ^ i + ∑ i ∈ Finset.range m, q ^ i := by
    rw [Finset.sum_range_add, add_comm, Finset.mul_sum]
    simp only [pow_add]
  have hX : D X = 1 := by
    rw [← monomial_one_one_eq_X, hD]
    simp
  have hDD : IsQSkewDerivation q (aeval (C q * X)) D := by
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · induction a using Polynomial.induction_on' with
      | add a a' h h' => rw [add_mul, map_add, map_add, h, h', map_add, add_mul, add_mul]; abel
      | monomial m a =>
        induction b using Polynomial.induction_on' with
        | add b b' h h' => rw [mul_add, map_add, map_add, h, h', mul_add, mul_add]; abel
        | monomial n b =>
          rw [monomial_mul_monomial, hD, hD, hD, hτ, monomial_mul_monomial, monomial_mul_monomial,
            hs]
          rcases n with _ | n
          · simp [mul_assoc]
          · rcases m with _ | m
            · simp
              ring_nf
            · have e : m + 1 + (n + 1) - 1 = m + (n + 1) := by omega
              have e' : m + 1 + (n + 1 - 1) = m + (n + 1) := by omega
              rw [e, e', Nat.add_sub_cancel, ← map_add]
              congr 1
              ring
    · induction a using Polynomial.induction_on' with
      | add a a' h h' => simp only [map_add, smul_add, h, h']
      | monomial n a =>
        rw [hτ, hD, hD, hτ, smul_monomial, smul_eq_mul]
        rcases n with _ | n
        · simp
        · rw [Nat.add_sub_cancel]
          congr 1
          ring
  refine ⟨D, ⟨hDD, hX⟩, fun δ ⟨h, h1⟩ => lhom_ext' fun n => LinearMap.ext_ring ?_⟩
  simp only [LinearMap.comp_apply, ← X_pow_eq_monomial]
  rw [h.map_X_pow h1, hDD.map_X_pow hX]

/-- The scalar `q` is determined. -/
theorem eq_of_polynomial {q' : k} (h : IsQSkewDerivation q' (aeval (C q * X)) δ) (hX : δ X = 1) :
    q' = q := by
  have := h.map_twist X
  rw [aeval_X, ← smul_eq_C_mul, map_smul, hX, _root_.map_one, smul_eq_C_mul, smul_eq_C_mul, mul_one,
    mul_one] at this
  exact (C_injective this).symm

end Polynomial

/-- **The skew derivations of the free algebra.** For the matrix `q` of a diagonal braiding, the
left skew derivation of the index `i` is `q i i`-skew; its twist multiplies `x j` by `q j i`. -/
theorem leftDerivation {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ) (i : I) :
    IsQSkewDerivation (q i i : k) (Nichols.rescale (q · i)) (Nichols.leftDerivation q i) where
  map_mul a b := by rw [Nichols.leftDerivation_mul, add_comm]
  map_twist a := Nichols.leftDerivation_rescale q i _ a

/-- The right skew derivation of the index `i`, whose product rule is twisted on the other side, is
a `q i i`-skew derivation of the opposite algebra. -/
theorem rightDerivation {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ) (i : I) :
    IsQSkewDerivation (q i i : k) (AlgHom.op (Nichols.rescale (q i)))
      ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ Nichols.rightDerivation q i ∘ₗ
        (MulOpposite.opLinearEquiv k).symm.toLinearMap) where
  map_mul a b := congrArg MulOpposite.op
    ((Nichols.rightDerivation_mul q i b.unop a.unop).trans (add_comm _ _))
  map_twist a := congrArg MulOpposite.op (Nichols.rightDerivation_rescale q i _ a.unop)

/-- If `q` is a primitive `N`-th root of unity, then the `N`-th power of a `q`-skew `τ`-derivation
is a `τ^N`-derivation. -/
theorem pow_map_mul {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k} {τ : A →ₐ[k] A}
    {δ : A →ₗ[k] A} (h : IsQSkewDerivation q τ δ) {N : ℕ} (hq : IsPrimitiveRoot q N) (hN : 0 < N)
    (a b : A) : (δ ^ N) (a * b) = (τ ^ N) a * (δ ^ N) b + (δ ^ N) a * b := by
  let T : Module.End k (A ⊗[k] A) := TensorProduct.map τ.toLinearMap δ
  let S : Module.End k (A ⊗[k] A) := TensorProduct.map δ LinearMap.id
  have hST : S * T = q • (T * S) := by
    ext x y
    simp [S, T, h.map_twist, smul_tmul']
  have hm (n : ℕ) (z : A ⊗[k] A) :
      (δ ^ n) (LinearMap.mul' k A z) = LinearMap.mul' k A (((T + S) ^ n) z) := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      congr 1
      induction z with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | tmul x y => simp [T, S, h.map_mul]
  have hT (n : ℕ) : (T ^ n) (a ⊗ₜ b) = (τ ^ n) a ⊗ₜ (δ ^ n) b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, ih]
      rfl
  have hS (n : ℕ) : (S ^ n) (a ⊗ₜ b) = (δ ^ n) a ⊗ₜ b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
      rfl
  have := hm N (a ⊗ₜ b)
  rw [QOscillator.add_pow_of_isPrimitiveRoot hST hq hN, LinearMap.add_apply, hT, hS] at this
  simpa using this

end Published3.IsQSkewDerivation
