import Canon.Skein.QuantumTorus
import Canon.Lemmas.ComplementaryLemmas.Skein.QuantumTorusPresentation
import Canon.Lemmas.SharedLemmasB.TwistedGroupAlgebra
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.Lemmas.Skein.QuantumTorusThreading
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Canon.Lemmas.Skein.QuantumTorusCentralGenerators
import Canon.Lemmas.Skein.QuantumTorusSymmetric
import Canon.Lemmas.Skein.QuantumTorusCenter
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the quantum torus

Values and properties of `Skein.detForm`, `Skein.QuantumTorus`, its generators `e`, the involution
`sigma`, the symmetric part and the symmetric elements `threaded`.
-/

namespace Skein

namespace QuantumTorusTest

open _root_.Skein.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-! ### The determinant form -/

/-- The determinant form on the standard basis: `det [[1, 0], [0, 1]] = 1`. -/
theorem detForm_one_zero_zero_one : detForm (1, 0) (0, 1) = 1 := by decide

/-- The determinant form on the standard basis in the other order. -/
theorem detForm_zero_one_one_zero : detForm (0, 1) (1, 0) = -1 := by decide

/-- A value of the determinant form: `2 * 7 - 3 * 5 = -1`. -/
theorem detForm_two_three_five_seven : detForm (2, 3) (5, 7) = -1 := by decide

/-- The determinant form is Mathlib's determinant of the matrix with rows `(p, q)`, `(r, s)`. -/
theorem detForm_eq_det (p q r s : ℤ) : detForm (p, q) (r, s) = Matrix.det !![p, q; r, s] := by
  rw [Matrix.det_fin_two_of]
  rfl

/-- The determinant form is alternating. -/
theorem detForm_alternating (a : ℤ × ℤ) : detForm a a = 0 :=
  detForm_self a

/-- The determinant form is skew-symmetric. -/
theorem detForm_skew (a b : ℤ × ℤ) : detForm b a = -detForm a b :=
  detForm_swap a b

/-- The determinant form is not symmetric. -/
theorem detForm_not_symmetric : ¬∀ a b : ℤ × ℤ, detForm a b = detForm b a := fun h =>
  absurd (h (1, 0) (0, 1)) (by decide)

/-! ### The quantum torus and its generators -/

/-- The multiplication rule of the rank two quantum torus:
`e (p, q) * e (r, s) = A ^ (p * s - q * r) • e (p + r, q + s)`. -/
theorem e_mul_e_det (A : Rˣ) (p q r s : ℤ) :
    e A detForm (p, q) * e A detForm (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • e A detForm (p + r, q + s) := by
  rw [e_mul_e]
  rfl

/-- The multiplication rule over the complex numbers with a nonzero parameter `t`. -/
theorem e_mul_e_complex (t : ℂ) (ht : t ≠ 0) (p q r s : ℤ) :
    e (Units.mk0 t ht) detForm (p, q) * e (Units.mk0 t ht) detForm (r, s) =
      (t ^ (p * s - q * r)) • e (Units.mk0 t ht) detForm (p + r, q + s) := by
  rw [e_mul_e_det]
  simp

/-- `l * m = A • e (1, 1)` for `l = e (1, 0)` and `m = e (0, 1)`. -/
theorem l_mul_m_eq (A : Rˣ) :
    e A detForm (1, 0) * e A detForm (0, 1) = (A : R) • e A detForm (1, 1) := by
  rw [e_mul_e_det]
  simp

/-- `m * l = A⁻¹ • e (1, 1)` for `l = e (1, 0)` and `m = e (0, 1)`. -/
theorem m_mul_l_eq (A : Rˣ) :
    e A detForm (0, 1) * e A detForm (1, 0) = ((A⁻¹ : Rˣ) : R) • e A detForm (1, 1) := by
  rw [e_mul_e_det]
  simp

/-- The relation `l * m = A ^ 2 • (m * l)` of the rank two quantum torus. -/
theorem l_mul_m_eq_sq_smul (A : Rˣ) :
    e A detForm (1, 0) * e A detForm (0, 1) =
      ((A : R) ^ 2) • (e A detForm (0, 1) * e A detForm (1, 0)) := by
  rw [QuantumTorus.l_mul_m]
  norm_cast

/-- `e (p, r) = A ^ (-(p * r)) • l ^ p * m ^ r`, with `l = e (1, 0)` and `m = e (0, 1)` taken as
units. -/
theorem e_eq_smul_l_zpow_mul_m_zpow (A : Rˣ) (p r : ℤ) :
    e A detForm (p, r) = ((A ^ (-(p * r)) : Rˣ) : R) •
      ((eUnit A detForm (1, 0) ^ p * eUnit A detForm (0, 1) ^ r : (QuantumTorus R A detForm)ˣ) :
        QuantumTorus R A detForm) :=
  e_eq_smul_zpow_mul_zpow p r

/-- The generator at `0` is the unit of the algebra. -/
theorem e_zero_eq_one (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : e q ω (0 : Λ) = 1 :=
  e_zero

/-- The generators are linearly independent. -/
theorem e_linearIndependent (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    LinearIndependent R (e q ω : Λ → QuantumTorus R q ω) :=
  linearIndependent_e

/-- The generators span the quantum torus. -/
theorem e_span (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    Submodule.span R (Set.range (e q ω : Λ → QuantumTorus R q ω)) = ⊤ :=
  span_e

/-- Every generator is invertible. -/
theorem e_isUnit (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) : IsUnit (e q ω a) :=
  isUnit_e a

/-- Over `ℚ` with parameter `2` the rank two quantum torus is not commutative. -/
theorem l_mul_m_ne_m_mul_l_rat :
    e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) * e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (0, 1) ≠
      e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (0, 1) *
        e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) :=
  l_mul_m_ne (by norm_num)

/-- For the parameter `1` the quantum torus is commutative. -/
theorem mul_comm_of_one (ω : Λ →+ Λ →+ ℤ) (x y : QuantumTorus R 1 ω) : x * y = y * x :=
  mul_comm_of_symm (fun a b => by simp) x y

/-- For the zero form the quantum torus is Mathlib's group algebra of `Λ`. -/
theorem equiv_addMonoidAlgebra (q : Rˣ) :
    ∃ φ : QuantumTorus R q (0 : Λ →+ Λ →+ ℤ) ≃ₐ[R] AddMonoidAlgebra R Λ,
      ∀ a, φ (e q 0 a) = AddMonoidAlgebra.single a 1 :=
  ⟨equivAddMonoidAlgebra q Λ, equivAddMonoidAlgebra_e⟩

/-- The universal property: a family `f` with `f a * f b = q ^ ω a b • f (a + b)` and `f 0 = 1`
extends uniquely to an algebra map. -/
theorem existsUnique_lift {B : Type*} [Ring B] [Algebra R B] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (f : Λ → B)
    (hmul : ∀ a b, f a * f b = ((q ^ ω a b : Rˣ) : R) • f (a + b)) (hone : f 0 = 1) :
    ∃! φ : QuantumTorus R q ω →ₐ[R] B, ∀ a, φ (e q ω a) = f a :=
  ⟨lift f hmul hone, lift_e f hmul hone, fun _ hψ =>
    algHom_ext fun a => (hψ a).trans (lift_e f hmul hone a).symm⟩

/-- The rank two quantum torus is the algebra generated by two invertible elements `l`, `m`
subject to `l * m = A ^ 2 • (m * l)`. -/
theorem existsUnique_liftLM {B : Type*} [Ring B] [Algebra R B] (A : Rˣ) (L M : Bˣ)
    (h : (L : B) * M = ((A : R) ^ 2) • ((M : B) * L)) :
    ∃! φ : QuantumTorus R A detForm →ₐ[R] B,
      φ (e A detForm (1, 0)) = L ∧ φ (e A detForm (0, 1)) = M := by
  have h' : (L : B) * M = ((A ^ (2 : ℤ) : Rˣ) : R) • ((M : B) * L) := by
    rw [h]
    norm_cast
  exact ⟨liftLM L M h', ⟨liftLM_l L M h', liftLM_m L M h'⟩, fun ψ hψ =>
    algHom_ext_lm (hψ.1.trans (liftLM_l L M h').symm) (hψ.2.trans (liftLM_m L M h').symm)⟩

/-! ### The other quantum tori of the library -/

/-- The quantum torus of a bilinear form over the integers is the same algebra, and its monomials are
the generators. -/
theorem exists_equiv_bilinForm (q : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (ω : Λ →+ Λ →+ ℤ)
    (h : ∀ a b, B a b = ω a b) :
    ∃ φ : QuantumTorus R q ω ≃ₐ[R] LinearMap.BilinForm.QuantumTorus R q B,
      ∀ a, φ (e q ω a) = LinearMap.BilinForm.QuantumTorus.monomial R q B a :=
  ⟨SharedLemmasB.quantumTorusEquiv q h, SharedLemmasB.quantumTorusEquiv_e q h⟩

/-- The quantum torus presented by two units `l`, `m` with `l * m = A ^ 2 • (m * l)` is the one of
rank two, and its normalised monomials `A ^ (-(p * r)) • l ^ p * m ^ r` are the generators. -/
theorem exists_equiv_rieffelGen (A : Rˣ) :
    ∃ φ : _root_.QuantumTorus R A ≃ₐ[R] QuantumTorus R A detForm,
      ∀ p r, φ (_root_.QuantumTorus.rieffelGen A p r) = e A detForm (p, r) :=
  ⟨ComplementaryLemmas.QuantumTorusPresentation.equiv A,
    ComplementaryLemmas.QuantumTorusPresentation.equiv_rieffelGen A⟩

/-! ### The involution -/

/-- The involution sends `e a` to `e (-a)`. -/
theorem sigma_e_eq (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) : sigma q ω (e q ω a) = e q ω (-a) :=
  sigma_e a

/-- `sigma` is an involution. -/
theorem sigma_sigma (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (x : QuantumTorus R q ω) :
    sigma q ω (sigma q ω x) = x := by
  have h : ((sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω).comp
      (sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω)) = AlgHom.id R _ :=
    algHom_ext fun a => by simp [sigma_e]
  exact congrArg (fun f => f x) h

/-- In the rank two quantum torus `sigma` inverts `l = e (1, 0)`. -/
theorem sigma_l_mul_l (A : Rˣ) :
    sigma A detForm (e A detForm (1, 0)) * e A detForm (1, 0) = 1 := by
  rw [sigma_e, e_mul_e, ← e_zero (q := A) (ω := detForm)]
  simp only [detForm_apply, Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, zero_mul, sub_self,
    zpow_zero, Units.val_one, one_smul]
  rfl

/-- `sigma` is not the identity: over `ℤ`, for `Λ = ℤ` with the zero form, it moves `e 1`. -/
theorem sigma_e_one_ne :
    sigma (1 : ℤˣ) (0 : ℤ →+ ℤ →+ ℤ) (e 1 0 1) ≠ e 1 0 1 := by
  rw [sigma_e]
  exact fun h => absurd (e_injective h) (by decide)

/-! ### The symmetric part -/

/-- Membership in the symmetric part means being fixed by `sigma`. -/
theorem mem_symmetricSubalgebra_iff (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (x : QuantumTorus R q ω) :
    x ∈ symmetricSubalgebra q ω ↔ sigma q ω x = x :=
  mem_symmetricSubalgebra

/-- The elements `e a + e (-a)` lie in the symmetric part. -/
theorem e_add_e_neg_mem (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    e q ω a + e q ω (-a) ∈ symmetricSubalgebra q ω :=
  e_add_e_neg_mem_symmetricSubalgebra a

/-- A generator that is not fixed: over `ℤ`, for `Λ = ℤ` with the zero form, `e 1` does not lie
in the symmetric part. -/
theorem e_one_not_mem_symmetricSubalgebra :
    e (1 : ℤˣ) (0 : ℤ →+ ℤ →+ ℤ) 1 ∉ symmetricSubalgebra (1 : ℤˣ) (0 : ℤ →+ ℤ →+ ℤ) := by
  rw [mem_symmetricSubalgebra]
  exact sigma_e_one_ne

/-- In the rank two quantum torus over a nontrivial ring, `l = e (1, 0)` is not symmetric. -/
theorem l_not_mem_symmetricSubalgebra [Nontrivial R] (A : Rˣ) :
    e A detForm (1, 0) ∉ symmetricSubalgebra A detForm := by
  rw [mem_symmetricSubalgebra, sigma_e]
  exact fun h => absurd (e_injective h) (by decide)

/-- If `Λ` has no element of order two, the symmetric part is spanned by `1` and the elements
`e a + e (-a)`. -/
theorem symmetricSubalgebra_span (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (h2 : ∀ a : Λ, a + a = 0 → a = 0) :
    Subalgebra.toSubmodule (symmetricSubalgebra q ω) =
      Submodule.span R (insert 1 (Set.range fun a => e q ω a + e q ω (-a))) := by
  simpa only [coe_threaded] using symmetricSubalgebra_toSubmodule (q := q) (ω := ω) h2

/-- Over the complex numbers the symmetric part of the rank two quantum torus is spanned by the
elements `e (p, q) + e (-p, -q)`. -/
theorem symmetricSubalgebra_span_complex (t : ℂ) (ht : t ≠ 0) :
    Subalgebra.toSubmodule (symmetricSubalgebra (Units.mk0 t ht) detForm) =
      Submodule.span ℂ (Set.range fun a : ℤ × ℤ =>
        e (Units.mk0 t ht) detForm a + e (Units.mk0 t ht) detForm (-a)) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  simp only [← coe_threaded]
  refine symmetricSubalgebra_toSubmodule_of_invertible fun a h => ?_
  have h1 : a.1 + a.1 = 0 := congrArg Prod.fst h
  have h2 : a.2 + a.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (show a.1 = 0 by omega) (show a.2 = 0 by omega)

/-! ### The symmetric elements -/

/-- The underlying element of `threaded q ω a`. -/
theorem threaded_coe (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    (threaded q ω a : QuantumTorus R q ω) = e q ω a + e q ω (-a) :=
  coe_threaded a

/-- The symmetric element at `0` is `2`. -/
theorem threaded_zero_eq_two (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : threaded q ω (0 : Λ) = 2 :=
  threaded_zero

/-- The symmetric elements at `a` and `-a` agree. -/
theorem threaded_neg_eq (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    threaded q ω (-a) = threaded q ω a :=
  threaded_neg a

/-- Multiplying the symmetric element at `a` by the generator `e a`, when `ω a a = 0`. -/
theorem threaded_mul_e (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) (h : ω a a = 0) :
    (threaded q ω a : QuantumTorus R q ω) * e q ω a = e q ω (a + a) + 1 := by
  rw [coe_threaded, add_mul, e_mul_e, e_mul_e, h, neg_add_cancel, e_zero]
  simp [h]

/-- The product-to-sum formula in rank two:
`(a, b)_T * (c, d)_T = A ^ (a * d - b * c) • (a + c, b + d)_T + A ^ (b * c - a * d) • (a - c, b - d)_T`. -/
theorem threaded_mul_threaded_det (A : Rˣ) (a b c d : ℤ) :
    threaded A detForm (a, b) * threaded A detForm (c, d) =
      ((A ^ (a * d - b * c) : Rˣ) : R) • threaded A detForm (a + c, b + d) +
        ((A ^ (b * c - a * d) : Rˣ) : R) • threaded A detForm (a - c, b - d) := by
  rw [threaded_mul_threaded, detForm_apply]
  simp only [neg_sub]
  rfl

/-- The product of the symmetric elements at `(1, 0)` and `(0, 1)`:
`(1, 0)_T * (0, 1)_T = A • (1, 1)_T + A⁻¹ • (1, -1)_T`. -/
theorem threaded_one_zero_mul_zero_one (A : Rˣ) :
    threaded A detForm (1, 0) * threaded A detForm (0, 1) =
      (A : R) • threaded A detForm (1, 1) + ((A⁻¹ : Rˣ) : R) • threaded A detForm (1, -1) := by
  rw [threaded_mul_threaded_det]
  simp

/-- Chebyshev threading in rank two: `(n * p, n * r)_T` is the Chebyshev polynomial `C n`
(with `C 0 = 2`, `C 1 = X`) evaluated at `(p, r)_T`. -/
theorem threaded_chebyshev (A : Rˣ) (p r n : ℤ) :
    threaded A detForm (n * p, n * r) =
      Polynomial.aeval (threaded A detForm (p, r)) (Polynomial.Chebyshev.C R n) := by
  rw [← threaded_zsmul (p, r) (detForm_self _) n]
  simp

/-- The square of a symmetric element in rank two: `(p, r)_T ^ 2 = (2 * p, 2 * r)_T + 2`. -/
theorem threaded_sq (A : Rˣ) (p r : ℤ) :
    threaded A detForm (p, r) ^ 2 = threaded A detForm (2 * p, 2 * r) + 2 := by
  rw [threaded_chebyshev, Polynomial.Chebyshev.C_two, map_sub, map_pow, Polynomial.aeval_X,
    map_ofNat, sub_add_cancel]

/-! ### Relations among the generators -/

/-- The product of three generators, bracketed either way:
`e a * e b * e c = q ^ (ω a b + ω a c + ω b c) • e (a + b + c)`. -/
theorem e_mul_e_mul_e (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a b c : Λ) :
    e q ω a * e q ω b * e q ω c = ((q ^ (ω a b + ω a c + ω b c) : Rˣ) : R) • e q ω (a + b + c) ∧
      e q ω a * (e q ω b * e q ω c) =
        ((q ^ (ω a b + ω a c + ω b c) : Rˣ) : R) • e q ω (a + b + c) := by
  constructor
  · rw [e_mul_e, smul_mul_assoc, e_mul_e, zpow_smul_zpow_smul, map_add, AddMonoidHom.add_apply]
    congr 3
    ring
  · rw [e_mul_e b c, mul_smul_comm, e_mul_e, zpow_smul_zpow_smul, map_add, ← add_assoc a b c,
      show ω b c + (ω a b + ω a c) = ω a b + ω a c + ω b c by ring]

/-- For a skew-symmetric form two generators commute up to `q ^ (2 * ω a b)`. -/
theorem e_mul_e_comm_of_skew (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (hω : ∀ a b, ω b a = -ω a b) (a b : Λ) :
    e q ω a * e q ω b = ((q ^ (2 * ω a b) : Rˣ) : R) • (e q ω b * e q ω a) := by
  rw [e_mul_e_comm, hω a b]
  congr 3
  ring

/-- For `ω a a = 0` the generator at `-a` is a two-sided inverse of the generator at `a`. -/
theorem e_mul_e_neg_eq_one (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) (h : ω a a = 0) :
    e q ω a * e q ω (-a) = 1 ∧ e q ω (-a) * e q ω a = 1 := by
  rw [e_mul_e_neg, e_neg_mul_e, h]
  simp

/-- Power rule of the monomials: for `ω a a = 0` the `n`-th power of the generator at `a` is the
generator at `n • a`, with no power of `q`. -/
theorem e_pow_eq_e_nsmul (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) (h : ω a a = 0) (n : ℕ) :
    e q ω a ^ n = e q ω (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, e_zero]
  | succ n ih =>
    rw [pow_succ, ih, e_mul_e, map_nsmul, AddMonoidHom.coe_smul, Pi.smul_apply, h, smul_zero,
      zpow_zero, Units.val_one, one_smul, succ_nsmul]

/-- Over a nontrivial ring distinct lattice points give distinct generators. -/
theorem e_injective_of_nontrivial [Nontrivial R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    Function.Injective (e q ω : Λ → QuantumTorus R q ω) :=
  e_injective

/-- Over a nontrivial ring no generator vanishes. -/
theorem e_ne_zero_of_nontrivial [Nontrivial R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    e q ω a ≠ 0 :=
  e_ne_zero a

/-- Two generators commute exactly when `q ^ (ω a b - ω b a) = 1`. -/
theorem commute_e_iff_zpow_eq_one (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a b : Λ) :
    Commute (e q ω a) (e q ω b) ↔ q ^ (ω a b - ω b a) = 1 :=
  commute_e_iff a b

/-! ### The centre -/

/-- A generator is central exactly when it commutes with every generator. -/
theorem e_mem_center_iff_zpow_eq_one (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    e q ω a ∈ Subalgebra.center R (QuantumTorus R q ω) ↔ ∀ b, q ^ (ω a b - ω b a) = 1 :=
  e_mem_center_iff a

/-- Over a domain, for a skew-symmetric form and `N` the order of `q ^ 2`, the centre is spanned
by the generators `e a` with `N ∣ ω a b` for all `b`. -/
theorem center_span_of_skew [IsDomain R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
    (hω : ∀ a b, ω b a = -ω a b) :
    Subalgebra.toSubmodule (Subalgebra.center R (QuantumTorus R q ω)) =
      Submodule.span R (e q ω '' {a | ∀ b, (orderOf (q ^ 2) : ℤ) ∣ ω a b}) :=
  center_toSubmodule_of_skew hω

/-- In rank two over a domain, with `N` the order of `A ^ 2`, the centre is spanned by the
generators `e (N * p, N * r)`. -/
theorem center_rank_two [IsDomain R] (A : Rˣ) :
    Subalgebra.toSubmodule (Subalgebra.center R (QuantumTorus R A detForm)) =
      Submodule.span R (Set.range fun a : ℤ × ℤ =>
        e A detForm ((orderOf (A ^ 2) : ℤ) * a.1, (orderOf (A ^ 2) : ℤ) * a.2)) := by
  rw [center_toSubmodule_of_skew detForm_swap]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := ha (0, 1)
    obtain ⟨l, hl⟩ := ha (1, 0)
    rw [detForm_apply] at hk hl
    simp only [mul_one, mul_zero, sub_zero, zero_sub] at hk hl
    refine ⟨(k, -l), ?_⟩
    show e A detForm ((orderOf (A ^ 2) : ℤ) * k, (orderOf (A ^ 2) : ℤ) * -l) = e A detForm a
    rw [← hk, mul_neg, ← hl, neg_neg]
  · rintro ⟨a, rfl⟩
    refine ⟨_, fun b => ?_, rfl⟩
    rw [detForm_apply]
    exact ⟨a.1 * b.2 - a.2 * b.1, by ring⟩

/-- Over `ZMod 7` with `A = 3` the square `A ^ 2 = 2` has order three, and the centre of the rank
two quantum torus is spanned by the generators `e (3 * p, 3 * r)`. -/
theorem center_rank_two_zmod_seven (A : (ZMod 7)ˣ) (hA : (A : ZMod 7) = 3) :
    Subalgebra.toSubmodule (Subalgebra.center (ZMod 7) (QuantumTorus (ZMod 7) A detForm)) =
      Submodule.span (ZMod 7) (Set.range fun a : ℤ × ℤ => e A detForm (3 * a.1, 3 * a.2)) := by
  have h3 : orderOf (A ^ 2) = 3 := by
    have hA3 : A = (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) := Units.ext hA
    subst hA3
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [center_rank_two, h3]
  rfl

/-! ### The involution, continued -/

/-- `sigma` is the only algebra map sending each `e a` to `e (-a)`. -/
theorem sigma_unique_algHom (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
    (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω) (hf : ∀ a, f (e q ω a) = e q ω (-a))
    (x : QuantumTorus R q ω) : f x = sigma q ω x :=
  congrArg (fun g => g x) (sigma_unique f hf)

/-- When `2` is invertible the quantum torus is the direct sum of its symmetric part and the
eigenspace of `sigma` for the eigenvalue `-1`. -/
theorem isCompl_symmetricSubalgebra_eigenspace [Invertible (2 : R)] (q : Rˣ)
    (ω : Λ →+ Λ →+ ℤ) :
    IsCompl (Subalgebra.toSubmodule (symmetricSubalgebra q ω))
      (Module.End.eigenspace (sigma q ω).toLinearMap (-1)) :=
  isCompl_symmetric_antisymmetric

/-- The eigenvalue `-1` occurs: in rank two over a nontrivial ring `sigma` negates the nonzero
element `e (1, 0) - e (-1, 0)`. -/
theorem sigma_sub_eq_neg [Nontrivial R] (A : Rˣ) :
    sigma A detForm (e A detForm (1, 0) - e A detForm (-1, 0)) =
        -(e A detForm (1, 0) - e A detForm (-1, 0)) ∧
      e A detForm (1, 0) - e A detForm (-1, 0) ≠ 0 := by
  constructor
  · rw [map_sub, sigma_e, sigma_e, neg_sub]
    rfl
  · rw [sub_ne_zero]
    exact fun h => absurd (e_injective h) (by decide)

/-- A degenerate case: if every element of `Λ` is its own negative, `sigma` is the identity and
the symmetric part is everything. -/
theorem symmetricSubalgebra_eq_top_of_neg_eq_self (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
    (h : ∀ a : Λ, -a = a) : symmetricSubalgebra q ω = ⊤ := by
  have hid : (sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω) = AlgHom.id R _ :=
    algHom_ext fun a => by simp [sigma_e, h]
  rw [eq_top_iff]
  intro x _
  rw [mem_symmetricSubalgebra]
  exact congrArg (fun g => g x) hid

/-! ### The symmetric part, continued -/

/-- Over a nontrivial ring a generator `e a` is symmetric exactly when `-a = a`. -/
theorem e_mem_symmetricSubalgebra_iff [Nontrivial R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    e q ω a ∈ symmetricSubalgebra q ω ↔ -a = a := by
  rw [mem_symmetricSubalgebra, sigma_e]
  exact ⟨fun h => e_injective h, fun h => by rw [h]⟩

/-- In rank two, when `2` is invertible, the elements `e (p, r) + e (-p, -r)` with `p > 0`, or
`p = 0` and `r ≥ 0`, form a basis of the symmetric part. -/
theorem exists_basis_threaded_halfPlane [Invertible (2 : R)] (A : Rˣ) :
    ∃ b : Module.Basis {a : ℤ × ℤ // 0 < a.1 ∨ (a.1 = 0 ∧ 0 ≤ a.2)} R
        (symmetricSubalgebra A detForm),
      ∀ a, b a = threaded A detForm a := by
  refine ⟨threadedBasis {a : ℤ × ℤ | 0 < a.1 ∨ (a.1 = 0 ∧ 0 ≤ a.2)} ?_ ?_,
    fun a => threadedBasis_apply _ _ _ a⟩
  · intro a
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg]
    omega
  · intro a ha ha'
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at ha ha'
    exact Prod.ext (show a.1 = 0 by omega) (show a.2 = 0 by omega)

/-- The symmetric part of the rank two quantum torus over `ℚ` with parameter `2` is not
commutative. -/
theorem threaded_mul_threaded_ne_rat :
    threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) *
        threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (0, 1) ≠
      threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (0, 1) *
        threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) := by
  intro h
  have h1 := congrArg (fun x : symmetricSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) detForm =>
    (basis (Units.mk0 (2 : ℚ) two_ne_zero) detForm).repr
      (x : QuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) detForm) (1, 1)) h
  simp only [Subalgebra.coe_mul, coe_threaded, mul_add, add_mul, e_mul_e, map_add, map_smul,
    repr_e, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    detForm_apply] at h1
  norm_num at h1

/-- Over a domain, when `A` is not a root of unity, the centre of the symmetric part of the rank
two quantum torus is the ground ring: only the multiples of `1` commute with every symmetric
element.  Under the theorem of Frohman and Gelca this is the statement of Bullock and Przytycki
that the skein algebra of the torus has trivial centre. -/
theorem center_symmetricSubalgebra_rank_two [IsDomain R] (A : Rˣ)
    (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1) :
    Subalgebra.center R (symmetricSubalgebra (R := R) A detForm) = ⊥ :=
  center_symmetricSubalgebra_detForm_eq_bot A hA

/-- An element of the rank two quantum torus that commutes with every symmetric element
`e b + e (-b)` is a multiple of `1`, when `A` is not a root of unity: the symmetric part has
trivial centralizer in the whole quantum torus. -/
theorem eq_algebraMap_of_commute_threaded_rank_two [IsDomain R] (A : Rˣ)
    (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1) (x : QuantumTorus R A detForm)
    (hx : ∀ b, x * (e A detForm b + e A detForm (-b)) = (e A detForm b + e A detForm (-b)) * x) :
    ∃ r : R, x = algebraMap R (QuantumTorus R A detForm) r :=
  eq_algebraMap_of_commute_threaded A detForm (fun a b => detForm_swap b a) hA
    exists_detForm_ne_zero x hx

/-! ### Representations -/

/-- For the parameter `1` the quantum torus has the augmentation `e a ↦ 1`. -/
theorem exists_augmentation (ω : Λ →+ Λ →+ ℤ) :
    ∃ ε : QuantumTorus R 1 ω →ₐ[R] R, ∀ a, ε (e 1 ω a) = 1 :=
  ⟨lift (fun _ => 1) (fun a b => by simp) rfl, fun a => lift_e _ _ _ a⟩

/-- A representation at a root of unity: over `ZMod 7` with `A = 3`, so that `A ^ 2 = 2` has
order three, the rank two quantum torus acts on a space of dimension three, `l = e (1, 0)` by the
cyclic shift and `m = e (0, 1)` by the diagonal matrix with entries `1`, `2`, `4`. -/
theorem exists_clock_shift_representation (A : (ZMod 7)ˣ) (hA : (A : ZMod 7) = 3) :
    ∃ ρ : QuantumTorus (ZMod 7) A detForm →ₐ[ZMod 7] Matrix (Fin 3) (Fin 3) (ZMod 7),
      ρ (e A detForm (1, 0)) = !![0, 1, 0; 0, 0, 1; 1, 0, 0] ∧
        ρ (e A detForm (0, 1)) = !![1, 0, 0; 0, 2, 0; 0, 0, 4] := by
  let L : (Matrix (Fin 3) (Fin 3) (ZMod 7))ˣ :=
    ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0], by decide, by decide⟩
  let M : (Matrix (Fin 3) (Fin 3) (ZMod 7))ˣ :=
    ⟨!![1, 0, 0; 0, 2, 0; 0, 0, 4], !![1, 0, 0; 0, 4, 0; 0, 0, 2], by decide, by decide⟩
  have h : (L : Matrix (Fin 3) (Fin 3) (ZMod 7)) * M =
      ((A ^ (2 : ℤ) : (ZMod 7)ˣ) : ZMod 7) • ((M : Matrix (Fin 3) (Fin 3) (ZMod 7)) * L) := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hA]
    decide
  exact ⟨liftLM L M h, liftLM_l L M h, liftLM_m L M h⟩

end QuantumTorusTest

end Skein
