import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Renormalized
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section

namespace ComplementaryLemmas.Renormalized

open PowerSeries

section Connection

variable {k : Type*} [CommRing k] {ι R : Type*} [CommRing R] [Algebra k R]

/-- Every derivation of `k⟦t⟧` is `ξ(t) ∂_t`. -/
theorem derivation_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧) (g : k⟦X⟧) :
    ξ g = ξ X * derivative k g := by
  let D : Derivation k k⟦X⟧ k⟦X⟧ := ξ - ξ X • derivative k
  have hD (f : k⟦X⟧) : D f = ξ f - ξ X * derivative k f := rfl
  have hX (n : ℕ) : D (X ^ n) = 0 := by
    rw [Derivation.leibniz_pow, hD, derivative_X, mul_one, sub_self, smul_zero, smul_zero]
  have hpoly (p : Polynomial k) : D (p : k⟦X⟧) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
    | monomial n c =>
      rw [Polynomial.coe_monomial, ← mul_one c, ← smul_eq_mul, map_smul, D.map_smul, ← X_pow_eq,
        hX, smul_zero]
  rw [← sub_eq_zero, ← hD]
  ext n
  rw [eq_X_pow_mul_shift_add_trunc (n + 1) g, map_add, hpoly, add_zero, Derivation.leibniz, hX,
    smul_zero, add_zero, smul_eq_mul, coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- A derivation of `R`, acting on power series over `R` coefficientwise. -/
def onCoeff (D : Derivation k R R) : R⟦X⟧ →+ R⟦X⟧ where
  toFun F := mk fun n ↦ D (coeff n F)
  map_zero' := by ext; simp
  map_add' F G := by ext; simp

theorem coeff_onCoeff (D : Derivation k R R) (F : R⟦X⟧) (n : ℕ) :
    coeff n (onCoeff D F) = D (coeff n F) :=
  coeff_mk n fun n ↦ D (coeff n F)

theorem onCoeff_mul (D : Derivation k R R) (F G : R⟦X⟧) :
    onCoeff D (F * G) = F * onCoeff D G + G * onCoeff D F := by
  ext1 n
  simp only [coeff_onCoeff, coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.Nat.sum_antidiagonal_swap.symm

theorem onCoeff_derivative (D : Derivation k R R) (F : R⟦X⟧) :
    onCoeff D (derivative R F) = derivative R (onCoeff D F) := by
  ext1 n
  simp only [coeff_onCoeff, coeff_derivative, Derivation.leibniz, smul_eq_mul]
  rw [← Nat.cast_succ, Derivation.map_natCast, mul_zero, zero_add, mul_comm]

theorem onCoeff_lie (D E : Derivation k R R) (F : R⟦X⟧) :
    onCoeff ⁅D, E⁆ F = onCoeff D (onCoeff E F) - onCoeff E (onCoeff D F) := by
  ext1 n
  simp only [coeff_onCoeff, map_sub, Derivation.commutator_apply]

/-- A power series over `k` as one over `π₀`, with constant coefficients. -/
abbrev const (g : k⟦X⟧) : (MvPolynomial (ι × ℕ) k)⟦X⟧ := map MvPolynomial.C g

theorem onCoeff_const (D : Derivation k (MvPolynomial (ι × ℕ) k) (MvPolynomial (ι × ℕ) k))
    (g : k⟦X⟧) : onCoeff D (const g) = 0 := by
  ext1 n
  rw [coeff_onCoeff, coeff_map, MvPolynomial.derivation_C, map_zero]

theorem derivative_const (g : k⟦X⟧) :
    derivative _ (const g : (MvPolynomial (ι × ℕ) k)⟦X⟧) = const (derivative k g) := by
  ext1 n
  simp only [coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]

variable (k) in
/-- The fields `b_i(t) = Σ_{n<0} b_{i,n} t^{-n-1}` over `π₀`: the universal connection
`∂_t + b_i(t)`. -/
def field (i : ι) : (MvPolynomial (ι × ℕ) k)⟦X⟧ := mk fun j ↦ MvPolynomial.X (i, j)

/-- Formula (6.2-14), infinitesimally: the vector field `f ∂_t` changes `b_i(t)` by
`-(f b_i)' - f''`. -/
theorem onCoeff_piZeroDerivation_field (ξ : Derivation k k⟦X⟧ k⟦X⟧) (i : ι) :
    onCoeff (piZeroDerivation k ι ξ) (field k i) =
      -derivative _ (const (ξ X) * field k i + derivative _ (const (ξ X))) := by
  ext1 j
  simp only [coeff_onCoeff, field, coeff_mk, piZeroDerivation, LinearMap.coe_mk, AddHom.coe_mk,
    MvPolynomial.mkDerivation_X, piZeroGenerator, map_neg, coeff_derivative, map_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_map, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, map_one, map_natCast, map_ofNat]
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- `Der O` acts on `π₀`: the bracket of vector fields acts by the commutator. -/
theorem piZeroDerivation_lie (ξ η : Derivation k k⟦X⟧ k⟦X⟧) :
    piZeroDerivation k ι ⁅ξ, η⁆ = ⁅piZeroDerivation k ι ξ, piZeroDerivation k ι η⁆ := by
  refine MvPolynomial.derivation_ext fun p ↦ ?_
  have hX : ⁅ξ, η⁆ X = ξ X * derivative k (η X) - η X * derivative k (ξ X) := by
    rw [Derivation.commutator_apply, derivation_apply ξ (η X), derivation_apply η (ξ X)]
  have h : onCoeff (piZeroDerivation k ι ⁅ξ, η⁆) (field k p.1) =
      onCoeff ⁅piZeroDerivation k ι ξ, piZeroDerivation k ι η⁆ (field k p.1) := by
    rw [onCoeff_lie, onCoeff_piZeroDerivation_field, hX]
    simp only [map_neg, map_add, map_sub, map_mul, onCoeff_derivative, onCoeff_mul, onCoeff_const,
      derivative_const, onCoeff_piZeroDerivation_field, Derivation.leibniz, smul_eq_mul]
    ring
  simpa only [coeff_onCoeff, field, coeff_mk] using congrArg (coeff p.2) h

variable (k) in
/-- `b_i(t)² - 2 b_i'(t)`: for `sl₂` four times the Miura transform of `∂_t + b(t)`, with constant
term `b_{-1}² - 2 b_{-2}`, four times the image of the Sugawara vector. -/
def miura (i : ι) : (MvPolynomial (ι × ℕ) k)⟦X⟧ :=
  field k i ^ 2 - 2 * derivative _ (field k i)

/-- `Der O` acts on the Miura transform as on projective connections: the vector field `f ∂_t`
changes `v = b² - 2 b'` by `-f v' - 2 f' v + 2 f'''`. -/
theorem onCoeff_miura (ξ : Derivation k k⟦X⟧ k⟦X⟧) (i : ι) :
    onCoeff (piZeroDerivation k ι ξ) (miura k i) = -(const (ξ X) * derivative _ (miura k i)) -
      2 * const (derivative k (ξ X)) * miura k i +
        2 * const (derivative k (derivative k (derivative k (ξ X)))) := by
  rw [miura, pow_two, two_mul, map_sub, map_add, map_sub, map_add]
  simp only [map_neg, map_add, onCoeff_derivative, onCoeff_mul,
    derivative_const, onCoeff_piZeroDerivation_field, Derivation.leibniz, smul_eq_mul]
  ring

/-- The centre at the critical level for `sl₂`, the subalgebra of `π₀` generated by the
coefficients of the Miura transform, is preserved by `Der O`. -/
theorem piZeroDerivation_mem_centre (ξ : Derivation k k⟦X⟧ k⟦X⟧) (i : ι)
    {p : MvPolynomial (ι × ℕ) k}
    (hp : p ∈ Algebra.adjoin k (Set.range fun n ↦ coeff n (miura k i))) :
    piZeroDerivation k ι ξ p ∈ Algebra.adjoin k (Set.range fun n ↦ coeff n (miura k i)) := by
  set S := Algebra.adjoin k (Set.range fun n ↦ coeff n (miura k i)) with hS
  have hC (g : k⟦X⟧) (n : ℕ) : coeff n (const g : (MvPolynomial (ι × ℕ) k)⟦X⟧) ∈ S := by
    rw [coeff_map]
    exact S.algebraMap_mem _
  have hmul {F G : (MvPolynomial (ι × ℕ) k)⟦X⟧} (hF : ∀ n, coeff n F ∈ S)
      (hG : ∀ n, coeff n G ∈ S) (n : ℕ) : coeff n (F * G) ∈ S := by
    rw [coeff_mul]
    exact sum_mem fun x _ ↦ mul_mem (hF _) (hG _)
  have hv (n : ℕ) : coeff n (miura k i) ∈ S := Algebra.subset_adjoin ⟨n, rfl⟩
  have hd (n : ℕ) : coeff n (derivative _ (miura k i)) ∈ S := by
    rw [coeff_derivative]
    exact mul_mem (hv _) (add_mem (natCast_mem S n) (one_mem S))
  have h2 (n : ℕ) : coeff n (2 : (MvPolynomial (ι × ℕ) k)⟦X⟧) ∈ S := by
    have := hC 2 n
    rwa [const, map_ofNat] at this
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [← coeff_onCoeff, onCoeff_miura, map_add, map_sub, map_neg]
    exact add_mem (sub_mem (neg_mem (hmul (hC _) hd n)) (hmul (hmul h2 (hC _)) hv n))
      (hmul h2 (hC _) n)
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem S
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end Connection

section FreeField

open MvPolynomial (pderiv)
open scoped TensorProduct

/-- The Fock module `M` of `sl₂`: polynomials in `a_{-1-i}` (`Sum.inl i`) and `a*_{-i}`
(`Sum.inr i`). -/
abbrev Fock : Type := MvPolynomial (ℕ ⊕ ℕ) ℚ

/-- `a_{-1-i}`. -/
abbrev a (i : ℕ) : Fock := MvPolynomial.X (.inl i)

/-- `a*_{-i}`. -/
abbrev a' (i : ℕ) : Fock := MvPolynomial.X (.inr i)

theorem finite_support (c : ℕ × ℕ → ℚ) (p : Fock) :
    (Function.support fun x : ℕ × ℕ ↦ c x • pderiv (.inl x.1) (pderiv (.inr x.2) p)).Finite := by
  refine ((p.vars.finite_toSet.preimage Sum.inl_injective.injOn).prod
    (p.vars.finite_toSet.preimage Sum.inr_injective.injOn)).subset fun x hx ↦ ?_
  by_contra h
  refine hx ?_
  dsimp only
  rcases not_and_or.1 h with h | h
  · rw [MvPolynomial.pderiv_pderiv_swap, MvPolynomial.pderiv_eq_zero_of_notMem_vars h, map_zero,
      smul_zero]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars h, map_zero, smul_zero]

/-- The part of the action of `f ∂_t` on `M` of first order: on `a_{-1-i}` and `a*_{-i}` it is
`[L_n, a_m] = -m a_{n+m}` and `[L_n, a*_m] = -(n+m) a*_{n+m}`, without the annihilation
operators. -/
def fockFirst : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ →ₗ[ℚ] Derivation ℚ Fock Fock where
  toFun ξ := MvPolynomial.mkDerivation ℚ (Sum.elim
    (fun i : ℕ ↦ -∑ c ∈ Finset.range (i + 2), ((i + 1 : ℚ) * coeff c (ξ X)) • a (i + 1 - c))
    fun i : ℕ ↦ -∑ c ∈ Finset.range (i + 1), ((i + 1 - c : ℚ) * coeff c (ξ X)) • a' (i + 1 - c))
  map_add' ξ η := MvPolynomial.derivation_ext fun x ↦ by
    rcases x with i | i <;>
      simp only [MvPolynomial.mkDerivation_X, Derivation.add_apply, Sum.elim_inl, Sum.elim_inr,
        map_add, mul_add, add_smul, Finset.sum_add_distrib, neg_add]
  map_smul' r ξ := MvPolynomial.derivation_ext fun x ↦ by
    rcases x with i | i <;>
      simp only [MvPolynomial.mkDerivation_X, Derivation.smul_apply, Sum.elim_inl, Sum.elim_inr,
        map_smul, smul_eq_mul, mul_left_comm _ r, mul_smul, Finset.smul_sum, smul_neg,
        RingHom.id_apply]

/-- The part of second order: the annihilation operators `a_l`, `l ≥ 0`, and `a*_m`, `m ≥ 1`, are
the derivatives by `a*_{-l}` and, up to sign, by `a_{-m}`. -/
def fockSecond : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ →ₗ[ℚ] Module.End ℚ Fock where
  toFun ξ :=
    { toFun p := ∑ᶠ x : ℕ × ℕ, (-(x.1 + 1 : ℚ) * coeff (x.1 + x.2 + 2) (ξ X)) •
        pderiv (.inl x.1) (pderiv (.inr x.2) p)
      map_add' p q := by
        rw [← finsum_add_distrib (finite_support _ _) (finite_support _ _)]
        simp only [map_add, smul_add]
      map_smul' c p := by
        rw [RingHom.id_apply, smul_finsum' _ (finite_support _ _)]
        simp only [Derivation.map_smul, smul_comm c] }
  map_add' ξ η := LinearMap.ext fun p ↦ by
    refine Eq.trans ?_ (finsum_add_distrib (finite_support _ p) (finite_support _ p))
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.add_apply, map_add, mul_add, add_smul]
  map_smul' r ξ := LinearMap.ext fun p ↦ by
    refine Eq.trans ?_ (smul_finsum' r (finite_support _ p)).symm
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.smul_apply, map_smul, smul_eq_mul,
      mul_left_comm _ r, mul_smul]

/-- The action of `Der O` on the Fock module `M` of `sl₂`, given by its conformal vector
`a_{-1} a*_{-1}`. -/
def fockAction : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ →ₗ[ℚ] Module.End ℚ Fock :=
  { toFun ξ := (fockFirst ξ : Module.End ℚ Fock)
    map_add' _ _ := by rw [map_add, Derivation.coe_add_linearMap]
    map_smul' _ _ := by rw [map_smul, Derivation.coe_smul_linearMap, RingHom.id_apply] } +
    fockSecond

/-- `b_{-1}`. -/
abbrev b : MvPolynomial (Unit × ℕ) ℚ := MvPolynomial.X ((), 0)

/-- The images in `M ⊗ π₀` of `e_{-1}|0⟩`, `h_{-1}|0⟩` and `f_{-1}|0⟩` under the free field map
(6.2-3) of `sl₂` at the critical level `k = -2`. -/
def current : Fin 3 → Fock ⊗[ℚ] MvPolynomial (Unit × ℕ) ℚ :=
  ![a 0 ⊗ₜ 1, -2 • ((a' 0 * a 0) ⊗ₜ 1) + 1 ⊗ₜ b,
    -((a' 0 ^ 2 * a 0) ⊗ₜ 1) - 2 • (a' 1 ⊗ₜ 1) + a' 0 ⊗ₜ b]

theorem fockSecond_pow_mul (ξ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (n : ℕ) :
    fockSecond ξ (a' 0 ^ n * a 0) = -(n * coeff 2 (ξ X) : ℚ) • a' 0 ^ (n - 1) := by
  have h (x : ℕ × ℕ) : pderiv (.inl x.1) (pderiv (.inr x.2) (a' 0 ^ n * a 0)) =
      if x = (0, 0) then (n : ℚ) • a' 0 ^ (n - 1) else 0 := by
    obtain ⟨i, l⟩ := x
    rcases eq_or_ne l 0 with rfl | hl <;> rcases eq_or_ne i 0 with rfl | hi <;>
      simp_all [MvPolynomial.pderiv_X, Derivation.leibniz_pow, MvPolynomial.smul_eq_C_mul]
  change ∑ᶠ x : ℕ × ℕ, _ = _
  rw [finsum_eq_single _ (0, 0) fun x hx ↦ by rw [h, if_neg hx, smul_zero], h, if_pos rfl,
    smul_smul]
  congr 1
  push_cast
  ring

theorem fockSecond_eq_zero (ξ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) {p : Fock}
    (h : ∀ i l, pderiv (.inl i) (pderiv (.inr l) p) = 0) : fockSecond ξ p = 0 := by
  change ∑ᶠ x : ℕ × ℕ, _ = _
  simp only [h, smul_zero, finsum_zero]

/-- The free field map preserves the action of `Der₊ O`, as far as the currents go: the vector
fields with a double zero kill `x_{-1}|0⟩` for `x ∈ sl₂`, and also its image in `M ⊗ π₀`. -/
theorem freeFieldDerivation_current (ξ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (h0 : coeff 0 (ξ X) = 0)
    (h1 : coeff 1 (ξ X) = 0) (x : Fin 3) :
    freeFieldDerivation ℚ Unit fockAction ξ (current x) = 0 := by
  have hF (p : Fock) : fockAction ξ p = fockFirst ξ p + fockSecond ξ p := rfl
  have e1 : fockFirst ξ (a 0) = 0 := by
    simp [fockFirst, Finset.sum_range_succ, h0, h1]
  have e2 : fockFirst ξ (a' 0) = 0 := by
    simp [fockFirst, Finset.sum_range_succ, h0]
  have e3 : fockFirst ξ (a' 1) = 0 := by
    simp [fockFirst, Finset.sum_range_succ, h0, h1]
  have hb : piZeroDerivation ℚ Unit ξ b = -(2 * coeff 2 (ξ X) : ℚ) • 1 := by
    simp [piZeroDerivation, piZeroGenerator, Finset.sum_range_succ, h0, h1, mul_smul]
  have hT (p : Fock) (q : MvPolynomial (Unit × ℕ) ℚ) :
      freeFieldDerivation ℚ Unit fockAction ξ (p ⊗ₜ q) =
        fockAction ξ p ⊗ₜ q + p ⊗ₜ piZeroDerivation ℚ Unit ξ q := rfl
  have s1 : fockSecond ξ (a' 0 * a 0) = -(coeff 2 (ξ X) : ℚ) • 1 := by
    simpa using fockSecond_pow_mul ξ 1
  have s2 : fockSecond ξ (a' 0 ^ 2 * a 0) = -(2 * coeff 2 (ξ X) : ℚ) • a' 0 := by
    simpa using fockSecond_pow_mul ξ 2
  have s3 : fockSecond ξ (a 0) = 0 := by
    simpa using fockSecond_pow_mul ξ 0
  have s4 (i : ℕ) : fockSecond ξ (a' i) = 0 := fockSecond_eq_zero ξ fun j l ↦ by
    rcases eq_or_ne l i with rfl | hl <;> simp_all [MvPolynomial.pderiv_X]
  have s5 : fockSecond ξ 1 = 0 := fockSecond_eq_zero ξ fun j l ↦ by simp
  fin_cases x
  · simp [current, hT, hF, e1, s3]
  · simp [current, hT, hF, e1, e2, s1, s5, hb, TensorProduct.neg_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_neg, ← TensorProduct.smul_tmul', mul_smul, two_smul]
  · simp [current, hT, hF, e1, e2, e3, s2, s4, hb, Derivation.leibniz_pow, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, ← TensorProduct.smul_tmul']

end FreeField
end ComplementaryLemmas.Renormalized

open CategoryTheory MonoidalCategory MonoidalLeftAction MvPolynomial

namespace RenormalizedSanity

/-- The local elements `U = span{1, x², xy}` of `ℚ[x, y]`. -/
abbrev toyLocal : Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  Submodule.span ℚ {1, X 0 ^ 2, X 0 * X 1}

/-- `φ : U → ℚ[x, y]`, the inclusion of `U = span{1, x², xy}`. -/
abbrev toyMap : toyLocal →ₗ[ℚ] MvPolynomial (Fin 2) ℚ := toyLocal.subtype

/-- `A⁰ = ℚ[x]`. -/
abbrev toyFun : Subalgebra ℚ (MvPolynomial (Fin 2) ℚ) := Algebra.adjoin ℚ {X 0}

/-- `A¹ = span{y, xy}`. -/
abbrev toyVect : Submodule ℚ (MvPolynomial (Fin 2) ℚ) := Submodule.span ℚ {X 1, X 0 * X 1}

/-- Evaluation at `v`, as a `ℚ`-linear functional. -/
abbrev ev (v : Fin 2 → ℚ) : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ := (MvPolynomial.aeval v).toLinearMap

theorem not_mem_span_of_ker {s : Set (MvPolynomial (Fin 2) ℚ)}
    (ℓ : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ) (hs : ∀ p ∈ s, ℓ p = 0) {a : MvPolynomial (Fin 2) ℚ}
    (ha : ℓ a ≠ 0) : a ∉ Submodule.span ℚ s :=
  fun h ↦ ha (LinearMap.mem_ker.1
    (Submodule.span_le.2 (fun p hp ↦ LinearMap.mem_ker.2 (hs p hp)) h))

theorem mem_range_toyMap {a : MvPolynomial (Fin 2) ℚ} :
    a ∈ LinearMap.range toyMap ↔ a ∈ toyLocal := by
  rw [Submodule.range_subtype]

theorem X_zero_not_mem_range : (X 0 : MvPolynomial (Fin 2) ℚ) ∉ LinearMap.range toyMap := by
  rw [mem_range_toyMap]
  refine not_mem_span_of_ker (ev ![1, 0] - ev ![-1, 0]) ?_ (by norm_num)
  rintro _ (rfl | rfl | rfl) <;> norm_num

theorem X_one_not_mem_range : (X 1 : MvPolynomial (Fin 2) ℚ) ∉ LinearMap.range toyMap := by
  rw [mem_range_toyMap]
  refine not_mem_span_of_ker (ev ![0, 1] - ev ![0, 0]) ?_ (by norm_num)
  rintro _ (rfl | rfl | rfl) <;> norm_num

theorem toyFun_le :
    toyFun ≤ AlgHom.equalizer (MvPolynomial.aeval (R := ℚ) ![X 0, 0]) (AlgHom.id ℚ _) :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 ((AlgHom.mem_equalizer _ _ _).2 (by simp)))

theorem toyVect_le :
    toyVect ≤ LinearMap.ker (MvPolynomial.aeval (R := ℚ) (0 : Fin 2 → ℚ)).toLinearMap :=
  Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> simp)

/-- `x` is a function on `LU` that is not local: `x ∈ A⁰` but `x` is not a local functional. -/
theorem X_zero_not_mem_localFunctionals :
    X 0 ∈ toyFun ∧ X 0 ∉ toyMap.localFunctionals toyFun :=
  ⟨Algebra.subset_adjoin rfl, fun h ↦ X_zero_not_mem_range (Submodule.mem_inf.1 h).2⟩

/-- `xy` is a local element (in the image of `φ`) but not a local functional (`xy ∉ A⁰`). -/
theorem X_mul_X_not_mem_localFunctionals :
    X 0 * X 1 ∈ LinearMap.range toyMap ∧ X 0 * X 1 ∉ toyMap.localFunctionals toyFun := by
  refine ⟨mem_range_toyMap.2 (Submodule.subset_span (by simp)), fun h ↦ ?_⟩
  have h1 := (AlgHom.mem_equalizer _ _ _).1 (toyFun_le (Submodule.mem_inf.1 h).1)
  have h2 :
      MvPolynomial.aeval (R := ℚ) ![X 0, (0 : MvPolynomial (Fin 2) ℚ)] (X 0 * X 1) = 0 := by simp
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) (h1.symm.trans h2)

/-- A non-scalar local functional: the function `x²` lies in `A⁰ = ℚ[x]` and in the image of `φ`. -/
theorem X_zero_sq_mem_localFunctionals : X 0 ^ 2 ∈ toyMap.localFunctionals toyFun :=
  Submodule.mem_inf.2 ⟨pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) 2,
    mem_range_toyMap.2 (Submodule.subset_span (by simp))⟩

/-- `φ : span{x} → ℚ[x, y]`, the inclusion. -/
abbrev lineMap : Submodule.span ℚ {(X 0 : MvPolynomial (Fin 2) ℚ)} →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  (Submodule.span ℚ {X 0}).subtype

/-- Local functionals are not closed under products: for `φ` with image `span{x}` and `A⁰ = ℚ[x]`,
`x` is a local functional and `x²` is not. -/
theorem X_zero_sq_not_mem_localFunctionals :
    X 0 ∈ lineMap.localFunctionals toyFun ∧ X 0 ^ 2 ∉ lineMap.localFunctionals toyFun := by
  refine ⟨Submodule.mem_inf.2 ⟨Algebra.subset_adjoin rfl, ?_⟩, fun h ↦ ?_⟩
  · rw [Submodule.range_subtype]
    exact Submodule.mem_span_singleton_self _
  · have h2 := (Submodule.mem_inf.1 h).2
    rw [Submodule.range_subtype] at h2
    refine not_mem_span_of_ker (ev ![1, 0] + ev ![-1, 0]) ?_ (by norm_num) h2
    rintro _ rfl
    norm_num

/-- `xy ∈ A¹ ∩ φ(U)`: a local vector field. -/
theorem X_mul_X_mem_localVectorFields : X 0 * X 1 ∈ toyMap.localVectorFields toyVect :=
  Submodule.mem_inf.2 ⟨Submodule.subset_span (Set.mem_insert_of_mem _ rfl),
    mem_range_toyMap.2 (Submodule.subset_span (by simp))⟩

/-- `y ∈ A¹` is not local: `y ∉ A^𝔤_{1,loc}`. -/
theorem X_one_not_mem_localVectorFields :
    X 1 ∈ toyVect ∧ X 1 ∉ toyMap.localVectorFields toyVect :=
  ⟨Submodule.subset_span (Set.mem_insert _ _),
    fun h ↦ X_one_not_mem_range (Submodule.mem_inf.1 h).2⟩

/-- `1 ∈ φ(U)` is not in `A¹`, so not in `A^𝔤_{1,loc}`. -/
theorem one_not_mem_localVectorFields :
    1 ∈ LinearMap.range toyMap ∧
      (1 : MvPolynomial (Fin 2) ℚ) ∉ toyMap.localVectorFields toyVect := by
  refine ⟨mem_range_toyMap.2 (Submodule.subset_span (by simp)), fun h ↦ ?_⟩
  have := toyVect_le (Submodule.mem_inf.1 h).1
  simp at this

/-- The generator `b_{-j-1}` of `π₀` for `ι = Unit`. -/
abbrev b (j : ℕ) : MvPolynomial (Unit × ℕ) ℚ := X ((), j)

/-- `L m = -t^m ∂_t ∈ Der O`, the Virasoro `L_{m-1}` (`L 0 = L_{-1}`, `L 1 = L_0`). -/
abbrev L (n : ℕ) : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  -((PowerSeries.X ^ n : PowerSeries ℚ) • PowerSeries.derivative ℚ)

theorem piZeroDerivation_X (ξ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)) (p : Unit × ℕ) :
    PowerSeries.piZeroDerivation ℚ Unit ξ (X p) =
      PowerSeries.piZeroGenerator ℚ Unit p (ξ PowerSeries.X) :=
  MvPolynomial.mkDerivation_X _ _ _

/-- `L_{-1} = -∂_t` is the translation `T`: `L_{-1} b_{-1} = b_{-2}`. -/
theorem translation_b_zero : PowerSeries.piZeroDerivation ℚ Unit (L 0) (b 0) = b 1 := by
  rw [piZeroDerivation_X]
  norm_num [PowerSeries.piZeroGenerator, Finset.sum_range_succ, PowerSeries.coeff_one]

/-- `L_0 = -t∂_t` is the degree: `L_0 b_{-2} = 2 b_{-2}`. -/
theorem degree_b_one : PowerSeries.piZeroDerivation ℚ Unit (L 1) (b 1) = (2 : ℚ) • b 1 := by
  rw [piZeroDerivation_X]
  norm_num [PowerSeries.piZeroGenerator, Finset.sum_range_succ, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_one]

/-- The critical anomaly: `L_1 b_{-1} = 2` (a constant, `n(n+1)` at `n = 1`). -/
theorem anomaly_b_zero : PowerSeries.piZeroDerivation ℚ Unit (L 2) (b 0) = 2 := by
  rw [piZeroDerivation_X]
  norm_num [PowerSeries.piZeroGenerator, Finset.sum_range_succ, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_one, Algebra.smul_def]
  exact map_ofNat MvPolynomial.C 2

/-- The Virasoro relation `[L_2, L_{-1}] = 3 L_1` on `b_{-1}`. -/
theorem virasoro_b_zero :
    ⁅PowerSeries.piZeroDerivation ℚ Unit (L 3), PowerSeries.piZeroDerivation ℚ Unit (L 0)⁆ (b 0) =
      3 • PowerSeries.piZeroDerivation ℚ Unit (L 2) (b 0) := by
  rw [Derivation.commutator_apply, translation_b_zero, anomaly_b_zero]
  norm_num [b, piZeroDerivation_X, PowerSeries.piZeroGenerator, Finset.sum_range_succ,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_one, Algebra.smul_def]
  exact map_ofNat MvPolynomial.C 6

/-- `Der O` acting on `O` by derivations (`Ω^0`). -/
def onFunctions :
    Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) →ₗ[ℚ] Module.End ℚ (PowerSeries ℚ) where
  toFun ξ := ξ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `M_𝔤 ⊗ π₀` the `M_𝔤`-summand acts: `∂_t (t ⊗ 1) = 1 ⊗ 1`. -/
theorem freeField_left :
    PowerSeries.freeFieldDerivation ℚ Unit onFunctions (-L 0) (PowerSeries.X ⊗ₜ 1) = 1 ⊗ₜ 1 := by
  simp [PowerSeries.freeFieldDerivation, onFunctions]

/-- On `M_𝔤 ⊗ π₀` the `π₀`-summand acts: `L_{-1} (1 ⊗ b_{-1}) = 1 ⊗ b_{-2}`. -/
theorem freeField_right :
    PowerSeries.freeFieldDerivation ℚ Unit onFunctions (L 0) (1 ⊗ₜ b 0) = 1 ⊗ₜ b 1 := by
  norm_num [PowerSeries.freeFieldDerivation, onFunctions, piZeroDerivation_X,
    PowerSeries.piZeroGenerator, Finset.sum_range_succ, PowerSeries.coeff_one,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- `Discrete (Multiplicative ℤ)`, acting on itself. -/
abbrev ZD := Discrete (Multiplicative ℤ)

instance (c : ZD) : (MonoidalLeftAction.actionLeft ZD c).LeftLinear ZD where
  μₗ _ _ := Discrete.eqToHom (by change _ * (_ * _) = _ * (_ * _); exact mul_left_comm _ _ _)
  δₗ _ _ := Discrete.eqToHom (by change _ * (_ * _) = _ * (_ * _); exact mul_left_comm _ _ _)
  μₗ_comp_δₗ _ _ := Subsingleton.elim _ _
  δₗ_comp_μₗ _ _ := Subsingleton.elim _ _

/-- With eigenvalue the identity every object is a Hecke eigenobject. -/
theorem exists_eigen_id (m : ZD) : ∃ E : HeckeEigenobject ZD
    (Discrete.monoidalFunctor (MonoidHom.id (Multiplicative ℤ))), E.obj = m := by
  refine ⟨⟨m, fun c ↦ Iso.refl _, ?_, ?_, ?_⟩, rfl⟩ <;> intros <;> exact Subsingleton.elim _ _

/-- With the trivial eigenvalue `c ↦ 1` there is no Hecke eigenobject (`c ⊗ m ≇ m`). -/
theorem not_eigen_one (E : HeckeEigenobject ZD
    (Discrete.monoidalFunctor (1 : Multiplicative ℤ →* Multiplicative ℤ))) : False := by
  have h := Discrete.eq_of_hom (E.iso (⟨Multiplicative.ofAdd 1⟩ : ZD)).hom
  change Multiplicative.ofAdd (1 : ℤ) * E.obj.as = 1 * E.obj.as at h
  have h2 := mul_right_cancel h
  simp at h2

/-- `Discrete PUnit`, acting trivially. -/
abbrev PD := Discrete PUnit.{1}

instance : MonoidalLeftAction PD Type where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight := fun _ {_ _} f ↦ f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d
  actionHom_def := by intros; rfl
  actionHomRight_id _ _ := rfl
  id_actionHomLeft := by intros; rfl
  actionHom_comp := by intros; rfl
  actionAssocIso_hom_naturality := by intros; rfl
  actionUnitIso_hom_naturality := by intros; rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom := by intros; rfl
  leftUnitor_actionHom := by intros; rfl
  rightUnitor_actionHom := by intros; rfl

instance (c : PD) : (MonoidalLeftAction.actionLeft Type c).LeftLinear PD where
  μₗ _ d := 𝟙 d
  μₗ_naturality_left := by intros; rfl
  μₗ_naturality_right := by intros; rfl
  μₗ_associativity := by intros; rfl
  μₗ_unitality := by intros; rfl
  δₗ _ d := 𝟙 d
  δₗ_naturality_left := by intros; rfl
  δₗ_naturality_right := by intros; rfl
  δₗ_associativity := by intros; rfl
  δₗ_unitality_inv := by intros; rfl
  μₗ_comp_δₗ := by intros; rfl
  δₗ_comp_μₗ := by intros; rfl

/-- Rigidity: for the trivial group acting trivially, every eigen-isomorphism is the identity (an
automorphism such as `not : Bool → Bool` is not an eigenstructure). -/
theorem eigen_iso_eq_id (E : HeckeEigenobject Type (𝟭 PD)) (c : PD) :
    (E.iso c).hom = 𝟙 E.obj := by
  obtain rfl : c = 𝟙_ PD := Subsingleton.elim _ _
  rw [E.iso_unit]
  rfl

/-- A set graded by the lattice `ℤ = Gr_{𝔾_m}(k)`. -/
structure GradedSet where
  /-- The underlying set. -/
  carrier : Type
  /-- The grading. -/
  deg : carrier → ℤ

/-- Grading-preserving maps. -/
instance : Category GradedSet where
  Hom M N := {f : M.carrier → N.carrier // ∀ x, N.deg (f x) = M.deg x}
  id _ := ⟨id, fun _ ↦ rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun x ↦ (g.2 _).trans (f.2 x)⟩

theorem GradedSet.hom_ext {M N : GradedSet} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The character `n` of `𝔾_m` translates the grading by `n`. -/
instance : MonoidalLeftAction ZD GradedSet where
  actionObj c M := ⟨M.carrier, fun x ↦ M.deg x + c.as.toAdd⟩
  actionHomLeft f M := ⟨id, fun x ↦ by
    change M.deg x + _ = M.deg x + _; rw [Discrete.eq_of_hom f]⟩
  actionHomRight _ _ _ f := ⟨f.1, fun x ↦ congrArg (· + _) (f.2 x)⟩
  actionAssocIso c c' M :=
    { hom := ⟨id, fun x ↦ by
        change M.deg x + c'.as.toAdd + c.as.toAdd = M.deg x + (c.as * c'.as).toAdd
        rw [toAdd_mul]; ring⟩
      inv := ⟨id, fun x ↦ by
        change M.deg x + (c.as * c'.as).toAdd = M.deg x + c'.as.toAdd + c.as.toAdd
        rw [toAdd_mul]; ring⟩ }
  actionUnitIso M :=
    { hom := ⟨id, fun x ↦ by change M.deg x = M.deg x + (1 : Multiplicative ℤ).toAdd; simp⟩
      inv := ⟨id, fun x ↦ by change M.deg x + (1 : Multiplicative ℤ).toAdd = M.deg x; simp⟩ }
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; rfl
  id_actionHomLeft := by intros; rfl
  actionHom_comp := by intros; rfl
  actionAssocIso_hom_naturality := by intros; rfl
  actionUnitIso_hom_naturality := by intros; rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom := by intros; rfl
  leftUnitor_actionHom := by intros; rfl
  rightUnitor_actionHom := by intros; rfl

/-- Sets act by the product (multiplicity spaces), keeping the grading. -/
instance : MonoidalLeftAction Type GradedSet where
  actionObj X M := ⟨X × M.carrier, fun p ↦ M.deg p.2⟩
  actionHomLeft f _ := ⟨fun p ↦ (f p.1, p.2), fun _ ↦ rfl⟩
  actionHomRight _ _ _ f := ⟨fun p ↦ (p.1, f.1 p.2), fun p ↦ f.2 p.2⟩
  actionAssocIso _ _ _ :=
    { hom := ⟨fun p ↦ (p.1.1, p.1.2, p.2), fun _ ↦ rfl⟩
      inv := ⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun _ ↦ rfl⟩ }
  actionUnitIso _ :=
    { hom := ⟨fun p ↦ p.2, fun _ ↦ rfl⟩
      inv := ⟨fun x ↦ (PUnit.unit, x), fun _ ↦ rfl⟩ }
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; rfl
  id_actionHomLeft := by intros; rfl
  actionHom_comp := by intros; rfl
  actionAssocIso_hom_naturality := by intros; rfl
  actionUnitIso_hom_naturality := by intros; rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom := by intros; rfl
  leftUnitor_actionHom := by intros; rfl
  rightUnitor_actionHom := by intros; rfl

instance (c : ZD) : (MonoidalLeftAction.actionLeft GradedSet c).LeftLinear Type where
  μₗ _ _ := ⟨id, fun _ ↦ rfl⟩
  μₗ_naturality_left := by intros; rfl
  μₗ_naturality_right := by intros; rfl
  μₗ_associativity := by intros; rfl
  μₗ_unitality := by intros; rfl
  δₗ _ _ := ⟨id, fun _ ↦ rfl⟩
  δₗ_naturality_left := by intros; rfl
  δₗ_naturality_right := by intros; rfl
  δₗ_associativity := by intros; rfl
  δₗ_unitality_inv := by intros; rfl
  μₗ_comp_δₗ := by intros; rfl
  δₗ_comp_μₗ := by intros; rfl

/-- The fibre functor of `Rep 𝔾_m` at the trivial torsor (one-point fibres). -/
def fibre : ZD ⥤ Type := Discrete.functor fun _ ↦ PUnit

instance : (fibre).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ :=
        { hom := TypeCat.ofHom fun _ ↦ PUnit.unit
          inv := TypeCat.ofHom fun _ ↦ (PUnit.unit, PUnit.unit) } }

/-- `⊕_λ δ_λ ⊗ k²`, the set `ℤ × Bool` graded by the first factor. -/
abbrev lattice2 : GradedSet := ⟨ℤ × Bool, Prod.fst⟩

/-- Flip the multiplicity label when `n ≠ 0`. -/
def twist (n : ℤ) (s : Bool) : Bool := if n = 0 then s else !s

theorem twist_twist (n : ℤ) (s : Bool) : twist n (twist n s) = s := by
  unfold twist; split_ifs <;> simp

/-- `α_n : (m, s) ↦ (m + n, s)` followed by the swap of `Bool` for `n ≠ 0`. -/
def swapTranslate (c : ZD) : c ⊙ₗ lattice2 ≅ fibre.obj c ⊙ₗ lattice2 where
  hom := ⟨fun p : ℤ × Bool ↦ (PUnit.unit, (p.1 + c.as.toAdd, twist c.as.toAdd p.2)),
    fun _ ↦ rfl⟩
  inv := ⟨fun p : PUnit × (ℤ × Bool) ↦ (p.2.1 - c.as.toAdd, twist c.as.toAdd p.2.2), fun p ↦ by
    change p.2.1 - c.as.toAdd + c.as.toAdd = p.2.1
    ring⟩
  hom_inv_id := GradedSet.hom_ext (funext fun p : ℤ × Bool ↦
    Prod.ext (add_sub_cancel_right _ _) (twist_twist _ _))
  inv_hom_id := GradedSet.hom_ext (funext fun p : PUnit × (ℤ × Bool) ↦
    Prod.ext rfl (Prod.ext (sub_add_cancel _ _) (twist_twist _ _)))

/-- `swapTranslate` is natural in `c` (the field `iso_naturality` holds). -/
theorem swapTranslate_naturality {c c' : ZD} (f : c ⟶ c') :
    f ⊵ₗ lattice2 ≫ (swapTranslate c').hom = (swapTranslate c).hom ≫ fibre.map f ⊵ₗ lattice2 := by
  obtain ⟨c⟩ := c
  obtain ⟨c'⟩ := c'
  obtain rfl : c = c' := Discrete.eq_of_hom f
  rfl

/-- `swapTranslate` is the unitors at `c = 1` (the field `iso_unit` holds). -/
theorem swapTranslate_unit : (swapTranslate (𝟙_ ZD)).hom =
    (λₗ[ZD] lattice2).hom ≫ (λₗ[Type] lattice2).inv ≫ Functor.LaxMonoidal.ε fibre ⊵ₗ lattice2 :=
  GradedSet.hom_ext (funext fun p : ℤ × Bool ↦ by
    change (PUnit.unit, (p.1 + (1 : Multiplicative ℤ).toAdd, twist _ p.2)) = (PUnit.unit, p)
    simp [twist])

/-- No Hecke eigenobject has the swap-twisted translations `α_n` as its isomorphisms, although
they are natural and unital (`swapTranslate_naturality`, `swapTranslate_unit`): the tensor
compatibility fails at `(1, 1)` (`α_2` swaps, `α_1 ∘ α_1` does not). -/
theorem not_eigen_swapTranslate (E : HeckeEigenobject GradedSet fibre) (h : E.obj = lattice2)
    (hα : ∀ c, cast (by rw [h]) (E.iso c) = swapTranslate c) : False := by
  cases E with | mk M α _ hT _ => ?_
  dsimp only at h hα
  subst h
  obtain rfl : α = swapTranslate := funext fun c ↦ by simpa only [cast_eq] using hα c
  have := congrArg (fun f : _ ⟶ _ ↦ (f.1 ((0 : ℤ), false)).2.2)
    (hT ⟨Multiplicative.ofAdd 1⟩ ⟨Multiplicative.ofAdd 1⟩)
  exact absurd this (by decide)

end RenormalizedSanity
