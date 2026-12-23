/-
Tests of the extension ring by square roots of cyclotomic values.
-/
import Canon.QuantumGroup.CyclotomicSqrtExtension
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Tests of `CyclotomicSqrtExtension`

Values of `φ_n(v²)` for `n = 1, 2, 3`, the defining equations, the universal property, the
injectivity of `A → Ã`, integrality, elements that are not in `A`, and the property
`Ã ∩ Frac A = A` behind the stability principle of the source.
-/

noncomputable section

namespace CyclotomicSqrtExtension

open Polynomial LaurentPolynomial

theorem qCyclotomic_one : qCyclotomic 1 = (T 2 : LaurentPolynomial ℤ) - 1 := by
  simp [qCyclotomic]

theorem qCyclotomic_two : qCyclotomic 2 = (T 2 : LaurentPolynomial ℤ) + 1 := by
  simp [qCyclotomic]

theorem qCyclotomic_three : qCyclotomic 3 = (T 4 : LaurentPolynomial ℤ) + T 2 + 1 := by
  rw [qCyclotomic, show ((3 : ℕ+) : ℕ) = 3 from rfl, cyclotomic_three]
  simp [T_pow]

/-- The relation has `s_n²` as its only non-constant term. -/
theorem rel_one :
    rel 1 = MvPolynomial.X 1 ^ 2 - MvPolynomial.C ((T 2 : LaurentPolynomial ℤ) - 1) := by
  rw [rel, qCyclotomic_one]

theorem sqrtCyclotomic_sq (n : ℕ+) :
    sqrtCyclotomic n ^ 2 =
      algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension (qCyclotomic n) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range rel)) (rel n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨n, rfl⟩)
  rw [rel, map_sub, map_pow, sub_eq_zero] at h
  rw [sqrtCyclotomic, h]
  rfl

/-- The generators generate: algebra maps out of `Ã` agree once they agree on every `s_n`. -/
theorem algHom_ext {B : Type*} [CommRing B] [Algebra (LaurentPolynomial ℤ) B]
    (f g : CyclotomicSqrtExtension →ₐ[LaurentPolynomial ℤ] B)
    (h : ∀ n, f (sqrtCyclotomic n) = g (sqrtCyclotomic n)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  exact MvPolynomial.algHom_ext h

/-- An algebra map out of `Ã` is a choice of a square root of every `φ_n(q)`. -/
theorem exists_algHom {B : Type*} [CommRing B] [Algebra (LaurentPolynomial ℤ) B]
    (r : ℕ+ → B) (hr : ∀ n, r n ^ 2 = algebraMap (LaurentPolynomial ℤ) B (qCyclotomic n)) :
    ∃ f : CyclotomicSqrtExtension →ₐ[LaurentPolynomial ℤ] B, ∀ n, f (sqrtCyclotomic n) = r n := by
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval r) ?_, fun n => ?_⟩
  · intro a ha
    have hle : Ideal.span (Set.range rel) ≤ RingHom.ker (MvPolynomial.aeval r) := by
      rw [Ideal.span_le]
      rintro _ ⟨n, rfl⟩
      simp [rel, hr]
    exact hle ha
  · exact MvPolynomial.aeval_X r n

theorem qCyclotomic_ne_zero (n : ℕ+) : qCyclotomic n ≠ 0 := by
  rw [qCyclotomic, ← aeval_X_left_apply (cyclotomic n ℤ)]
  intro h
  have hT : (T 2 : LaurentPolynomial ℤ) = Polynomial.toLaurent (X ^ 2) := by
    simp [Polynomial.toLaurent_X_pow]
  rw [aeval_X_left_apply, hT, ← Polynomial.toLaurentAlg_apply, aeval_algHom_apply,
    Polynomial.toLaurentAlg_apply, ← map_zero Polynomial.toLaurent,
    Polynomial.toLaurent_inj] at h
  have hc : aeval (X ^ 2 : ℤ[X]) (cyclotomic n ℤ) = expand ℤ 2 (cyclotomic n ℤ) := by
    rw [← comp_eq_aeval, expand_eq_comp_X_pow]
  rw [hc, expand_eq_zero (by norm_num)] at h
  exact cyclotomic_ne_zero n ℤ h

/-- An algebraic closure of the fractions of `A`, where square roots can be chosen. -/
abbrev Closure : Type := AlgebraicClosure (FractionRing (LaurentPolynomial ℤ))

theorem injective_algebraMap_closure :
    Function.Injective (algebraMap (LaurentPolynomial ℤ) Closure) := by
  rw [IsScalarTower.algebraMap_eq (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    Closure, RingHom.coe_comp]
  exact (algebraMap (FractionRing (LaurentPolynomial ℤ)) Closure).injective.comp
    (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))

theorem exists_algHom_closure :
    ∃ f g : CyclotomicSqrtExtension →ₐ[LaurentPolynomial ℤ] Closure,
      ∀ n, f (sqrtCyclotomic n) ≠ 0 ∧ g (sqrtCyclotomic n) = -f (sqrtCyclotomic n) := by
  choose r hr using fun n : ℕ+ => IsAlgClosed.exists_pow_nat_eq
    (algebraMap (LaurentPolynomial ℤ) Closure (qCyclotomic n)) (n := 2) two_pos
  obtain ⟨f, hf⟩ := exists_algHom r hr
  obtain ⟨g, hg⟩ := exists_algHom (fun n => -r n) fun n => by rw [neg_sq, hr]
  refine ⟨f, g, fun n => ⟨?_, by rw [hg, hf]⟩⟩
  rw [hf]
  intro h0
  have h := hr n
  rw [h0, zero_pow two_ne_zero] at h
  exact qCyclotomic_ne_zero n (injective_algebraMap_closure (by rw [map_zero, h]))

/-- `A` is a subring of `Ã`. -/
theorem injective_algebraMap :
    Function.Injective (algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension) := by
  obtain ⟨f, -⟩ := exists_algHom_closure
  intro a b h
  exact injective_algebraMap_closure (by rw [← f.commutes, ← f.commutes, h])

/-- No adjoined square root lies in `A`. -/
theorem sqrtCyclotomic_ne_algebraMap (n : ℕ+) (a : LaurentPolynomial ℤ) :
    sqrtCyclotomic n ≠ algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension a := by
  obtain ⟨f, g, h⟩ := exists_algHom_closure
  intro he
  obtain ⟨h0, hg⟩ := h n
  rw [he, AlgHom.commutes, AlgHom.commutes] at hg
  rw [he, AlgHom.commutes] at h0
  have hA : a = -a := injective_algebraMap_closure (by rw [map_neg]; exact hg)
  have ha : a = 0 := by
    ext i
    have hi := congrArg (fun p : LaurentPolynomial ℤ => p.coeff i) hA
    simp at hi
    simp; omega
  exact h0 (by rw [ha, map_zero])

/-- The roots are independent: the product of two different ones does not lie in `A`. -/
theorem sqrtCyclotomic_mul_ne_algebraMap {m n : ℕ+} (hmn : m ≠ n) (a : LaurentPolynomial ℤ) :
    sqrtCyclotomic m * sqrtCyclotomic n ≠
      algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension a := by
  classical
  obtain ⟨f, f', h⟩ := exists_algHom_closure
  obtain ⟨g, hg⟩ := exists_algHom
    (fun l => if l = m then -f (sqrtCyclotomic l) else f (sqrtCyclotomic l)) fun l => by
      split <;> simp only [neg_sq, ← map_pow, sqrtCyclotomic_sq, AlgHom.commutes]
  intro he
  have hf' : f (sqrtCyclotomic m) * f (sqrtCyclotomic n) =
      algebraMap (LaurentPolynomial ℤ) Closure a := by
    rw [← map_mul, he, f.commutes]
  have hg' : -f (sqrtCyclotomic m) * f (sqrtCyclotomic n) =
      algebraMap (LaurentPolynomial ℤ) Closure a := by
    have := congrArg g he
    rwa [map_mul, hg, hg, if_pos rfl, if_neg hmn.symm, g.commutes] at this
  have h0 : f (sqrtCyclotomic m) * f (sqrtCyclotomic n) = 0 := by
    rw [neg_mul, ← hf', neg_eq_iff_add_eq_zero, ← two_mul] at hg'
    refine (mul_eq_zero.1 hg').resolve_left fun h2 => two_ne_zero (α := ℤ) ?_
    have h3 := injective_algebraMap_closure (a₁ := 2) (a₂ := 0) (by rw [map_ofNat, map_zero, h2])
    have h4 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h3
    rwa [map_ofNat, map_zero] at h4
  rcases mul_eq_zero.1 h0 with h' | h'
  exacts [(h m).1 h', (h n).1 h']

/-- Distinct indices give distinct square roots. -/
theorem sqrtCyclotomic_one_ne_two : sqrtCyclotomic 1 ≠ sqrtCyclotomic 2 := by
  intro h
  have h' := injective_algebraMap
    (show algebraMap _ CyclotomicSqrtExtension (qCyclotomic 1) =
      algebraMap _ CyclotomicSqrtExtension (qCyclotomic 2) by
      rw [← sqrtCyclotomic_sq, ← sqrtCyclotomic_sq, h])
  rw [qCyclotomic_one, qCyclotomic_two, sub_eq_add_neg] at h'
  have h'' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) (add_left_cancel h')
  simp at h''

theorem isIntegral_sqrtCyclotomic (n : ℕ+) :
    IsIntegral (LaurentPolynomial ℤ) (sqrtCyclotomic n) :=
  ⟨X ^ 2 - Polynomial.C (qCyclotomic n), monic_X_pow_sub_C _ two_ne_zero, by
    simp [sqrtCyclotomic_sq n]⟩

theorem isIntegral (x : CyclotomicSqrtExtension) : IsIntegral (LaurentPolynomial ℤ) x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a => exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact IsIntegral.add (A := CyclotomicSqrtExtension) hp hq
  | mul_X p n hp =>
    rw [map_mul]
    exact IsIntegral.mul (A := CyclotomicSqrtExtension) hp (isIntegral_sqrtCyclotomic n)

/-- The fact behind the stability principle: an element of `Ã` whose value is a fraction of
`A` has its value in `A`, since `A` is integrally closed. -/
theorem mem_range_of_eq_fraction
    (f : CyclotomicSqrtExtension →ₐ[LaurentPolynomial ℤ] Closure) (x : CyclotomicSqrtExtension)
    (z : FractionRing (LaurentPolynomial ℤ)) (h : f x = algebraMap _ Closure z) :
    ∃ a, z = algebraMap (LaurentPolynomial ℤ) _ a := by
  have : IsIntegrallyClosed (LaurentPolynomial ℤ) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (X : ℤ[X]))
      (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have hz : IsIntegral (LaurentPolynomial ℤ) z := by
    rw [← isIntegral_algebraMap_iff (algebraMap (FractionRing (LaurentPolynomial ℤ))
      Closure).injective, ← h]
    exact (isIntegral x).map f
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  exact ⟨a, ha.symm⟩

end CyclotomicSqrtExtension

end
