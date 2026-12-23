import Canon.RingTheory.WeylAlgebra.QTorusRatM
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Complex.Basic

open Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace QTorusRatM.Sanity

/-- The monomial `a(M) Lᵏ` of `T̃ = QTorusRatM R t`. -/
def mono (R : Type*) [CommRing R] [IsDomain R] (t : Rˣ) (k : ℤ) (a : FractionRing R[X]) :
    QTorusRatM R t :=
  SkewMonoidAlgebra.single (Multiplicative.ofAdd k) a

/-- The variable `M`, as an element of `R(M) = FractionRing R[X]`. -/
def Mvar (R : Type*) [CommRing R] : FractionRing R[X] :=
  algebraMap R[X] (FractionRing R[X]) X

/-- The unit of `T̃` is the monomial `1 · L⁰`. -/
theorem one_eq_mono {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) :
    (1 : QTorusRatM R t) = mono R t 0 1 :=
  rfl

/-- OW10 (T1, Le p. 3): `a(M) Lᵏ · b(M) Lˡ = a(M) b(t^{2k} M) L^{k+l}`, for every `k, l, a, b`. -/
theorem mono_mul_mono {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) (k l : ℤ)
    (a b : FractionRing R[X]) :
    mono R t k a * mono R t l b =
      mono R t (k + l) (a * QTorusRatM.shift R t (Multiplicative.ofAdd k) b) := by
  let _ : MulSemiringAction (Multiplicative ℤ) (FractionRing R[X]) :=
    MulSemiringAction.compHom (FractionRing R[X]) (QTorusRatM.shift R t)
  exact SkewMonoidAlgebra.single_mul_single

/-- The shift at `L⁰` is the identity of `R(M)`. -/
theorem shift_ofAdd_zero {R : Type*} [CommRing R] (t : Rˣ) (b : FractionRing R[X]) :
    QTorusRatM.shift R t (Multiplicative.ofAdd 0) b = b := by
  rw [ofAdd_zero, map_one]
  rfl

/-- Multiplying by a monomial of degree zero on the left multiplies the coefficient. -/
theorem mono_zero_mul_mono {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) (l : ℤ)
    (a b : FractionRing R[X]) : mono R t 0 a * mono R t l b = mono R t l (a * b) := by
  rw [mono_mul_mono, zero_add, shift_ofAdd_zero]

/-- OW9: the shift at `L` sends `M` to `t² M`. -/
theorem shift_ofAdd_one_Mvar {R : Type*} [CommRing R] (t : Rˣ) :
    QTorusRatM.shift R t (Multiplicative.ofAdd 1) (Mvar R) =
      algebraMap R[X] (FractionRing R[X]) (C ((t : R) ^ 2) * X) := by
  simp [QTorusRatM.shift, Mvar]

/-- OW11 (T2, Le p. 2, read in `T̃`): `L M = t² M L`. -/
theorem mono_one_mul_mono_Mvar {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) :
    mono R t 1 1 * mono R t 0 (Mvar R) =
      mono R t 0 (algebraMap R[X] (FractionRing R[X]) (C ((t : R) ^ 2))) *
        (mono R t 0 (Mvar R) * mono R t 1 1) := by
  simp only [mono_mul_mono, shift_ofAdd_zero, shift_ofAdd_one_Mvar, one_mul, mul_one, zero_add,
    add_zero]
  rw [map_mul]
  rfl

/-- OW12 (T3): `L · L⁻¹ = 1`. -/
theorem mono_one_mul_mono_neg_one {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) :
    mono R t 1 1 * mono R t (-1) 1 = 1 := by
  simp only [mono_mul_mono, map_one, mul_one, add_neg_cancel]
  rfl

/-- OW13 (T4), the inverse: for `p ≠ 0` in `R[M]`, `p⁻¹ L⁰` is a two-sided inverse of `p L⁰`. -/
theorem mono_zero_mul_inv {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) {p : R[X]}
    (hp : p ≠ 0) :
    mono R t 0 (algebraMap R[X] (FractionRing R[X]) p) *
        mono R t 0 (algebraMap R[X] (FractionRing R[X]) p)⁻¹ = 1 ∧
      mono R t 0 (algebraMap R[X] (FractionRing R[X]) p)⁻¹ *
        mono R t 0 (algebraMap R[X] (FractionRing R[X]) p) = 1 := by
  have ha : algebraMap R[X] (FractionRing R[X]) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R[X] (FractionRing R[X]))).mpr hp
  rw [mono_zero_mul_mono, mono_zero_mul_mono, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
  exact ⟨rfl, rfl⟩

/-- OW13 (T4): every nonzero polynomial in `M` is a unit of `T̃`. -/
theorem isUnit_mono_zero {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ) {p : R[X]}
    (hp : p ≠ 0) : IsUnit (mono R t 0 (algebraMap R[X] (FractionRing R[X]) p)) :=
  ⟨⟨_, _, (mono_zero_mul_inv t hp).1, (mono_zero_mul_inv t hp).2⟩, rfl⟩

/-- OW14 (T5): if `t² ≠ 1` then `L M ≠ M L`. -/
theorem mono_one_mul_mono_Mvar_ne {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ)
    (ht : (t : R) ^ 2 ≠ 1) :
    mono R t 1 1 * mono R t 0 (Mvar R) ≠ mono R t 0 (Mvar R) * mono R t 1 1 := by
  simp only [mono_mul_mono, shift_ofAdd_zero, shift_ofAdd_one_Mvar, one_mul, mul_one, zero_add,
    add_zero]
  intro h
  have h1 : algebraMap R[X] (FractionRing R[X]) (C ((t : R) ^ 2) * X) = Mvar R :=
    SkewMonoidAlgebra.single_injective _ h
  have h2 : C ((t : R) ^ 2) * X = X := IsFractionRing.injective R[X] (FractionRing R[X]) h1
  have h3 : (C ((t : R) ^ 2) * X).coeff 1 = (X : R[X]).coeff 1 := by rw [h2]
  simp only [coeff_C_mul, coeff_X_one, mul_one] at h3
  exact ht h3

/-- The print's `t`: the unit `T` of `ℂ[T;T⁻¹]`. -/
def tC : (ℂ[T;T⁻¹])ˣ := (LaurentPolynomial.isUnit_T 1).unit

theorem tC_sq : (tC : ℂ[T;T⁻¹]) ^ 2 = LaurentPolynomial.T 2 := by
  change LaurentPolynomial.T 1 ^ 2 = _
  simp

/-- `T² ≠ 1` in `ℂ[T;T⁻¹]`, so that T5 applies at the model. -/
theorem tC_sq_ne_one : (tC : ℂ[T;T⁻¹]) ^ 2 ≠ 1 := by
  rw [tC_sq, ← LaurentPolynomial.T_zero]
  intro h
  have h2 : (LaurentPolynomial.T 2 : ℂ[T;T⁻¹]).coeff 2 =
      (LaurentPolynomial.T 0 : ℂ[T;T⁻¹]).coeff 2 := by rw [h]
  rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at h2
  simp at h2

/-- OW15, OW9 at the model: the shift at `L` sends `M` to `T² M`. -/
theorem tC_shift_ofAdd_one_Mvar :
    QTorusRatM.shift ℂ[T;T⁻¹] tC (Multiplicative.ofAdd 1) (Mvar ℂ[T;T⁻¹]) =
      algebraMap ℂ[T;T⁻¹][X] (FractionRing ℂ[T;T⁻¹][X]) (C (LaurentPolynomial.T 2) * X) := by
  rw [shift_ofAdd_one_Mvar, tC_sq]

/-- OW15, T1 at the model. -/
theorem tC_mono_mul_mono (k l : ℤ) (a b : FractionRing ℂ[T;T⁻¹][X]) :
    mono ℂ[T;T⁻¹] tC k a * mono ℂ[T;T⁻¹] tC l b =
      mono ℂ[T;T⁻¹] tC (k + l) (a * QTorusRatM.shift ℂ[T;T⁻¹] tC (Multiplicative.ofAdd k) b) :=
  mono_mul_mono tC k l a b

/-- OW15, T2 at the model: `L M = T² M L`. -/
theorem tC_mono_one_mul_mono_Mvar :
    mono ℂ[T;T⁻¹] tC 1 1 * mono ℂ[T;T⁻¹] tC 0 (Mvar ℂ[T;T⁻¹]) =
      mono ℂ[T;T⁻¹] tC 0
          (algebraMap ℂ[T;T⁻¹][X] (FractionRing ℂ[T;T⁻¹][X]) (C (LaurentPolynomial.T 2))) *
        (mono ℂ[T;T⁻¹] tC 0 (Mvar ℂ[T;T⁻¹]) * mono ℂ[T;T⁻¹] tC 1 1) := by
  rw [mono_one_mul_mono_Mvar, tC_sq]

/-- OW15, T3 at the model: `L · L⁻¹ = 1`. -/
theorem tC_mono_one_mul_mono_neg_one : mono ℂ[T;T⁻¹] tC 1 1 * mono ℂ[T;T⁻¹] tC (-1) 1 = 1 :=
  mono_one_mul_mono_neg_one tC

/-- OW15, T4 at the model: `M` is a unit of `T̃`. -/
theorem tC_isUnit_mono_Mvar : IsUnit (mono ℂ[T;T⁻¹] tC 0 (Mvar ℂ[T;T⁻¹])) :=
  isUnit_mono_zero tC X_ne_zero

/-- OW15, T5 at the model: `L M ≠ M L`. -/
theorem tC_mono_one_mul_mono_Mvar_ne :
    mono ℂ[T;T⁻¹] tC 1 1 * mono ℂ[T;T⁻¹] tC 0 (Mvar ℂ[T;T⁻¹]) ≠
      mono ℂ[T;T⁻¹] tC 0 (Mvar ℂ[T;T⁻¹]) * mono ℂ[T;T⁻¹] tC 1 1 :=
  mono_one_mul_mono_Mvar_ne tC tC_sq_ne_one

end QTorusRatM.Sanity
