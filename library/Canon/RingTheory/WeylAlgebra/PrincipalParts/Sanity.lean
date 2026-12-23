import Canon.RingTheory.WeylAlgebra.PrincipalParts
import Canon.AlgebraicGeometry.DModule.Basic

/-!
# Tests for the module of principal parts

The actions of `x` and `∂` on monomials, the classes that vanish, and the comparison with
`WeylAlgebra.DeltaModule`, which is `D/Dx`, over a field of characteristic zero.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace WeylAlgebra.PrincipalPartsTests

universe u

variable (R : Type u) [CommRing R]

theorem action_X : principalPartsAction R (X 0) = principalPartsX R := by
  simp [principalPartsAction, lift, X]

theorem action_D : principalPartsAction R (D 0) = principalPartsD R := by
  simp [principalPartsAction, lift, D]

/-- The variable multiplies representatives. -/
theorem x_smul (f : R[T;T⁻¹]) :
    (X 0 : WeylAlgebra R (Fin 1)) • principalPart R f = principalPart R (T 1 * f) := by
  show principalPartsAction R (X 0) (Submodule.Quotient.mk f) = _
  rw [action_X]
  rfl

/-- The vector field differentiates monomials, negative exponents included. -/
theorem d_smul_monomial (n : ℤ) :
    (D 0 : WeylAlgebra R (Fin 1)) • principalPart R (T n) =
      principalPart R (n • T (n - 1)) := by
  show principalPartsAction R (D 0) (Submodule.Quotient.mk (T n)) = _
  rw [action_D, ← LaurentPolynomial.derivative_TB]
  rfl

/-- The class of a polynomial is zero. -/
theorem monomial_eq_zero (n : ℕ) : principalPart R (T (n : ℤ)) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero (polynomialPart R) (x := T (n : ℤ))).2 ?_
  exact ⟨Polynomial.X ^ n, by simp [Polynomial.toLaurentAlg_apply]⟩

/-- The class of a negative power is not zero. -/
theorem monomial_ne_zero [Nontrivial R] (n : ℕ) : principalPart R (T (-(n + 1 : ℤ))) ≠ 0 := by
  intro h
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero (polynomialPart R)).1 h
  have := congrArg (fun f : R[T;T⁻¹] => f.coeff (-(n + 1 : ℤ))) hp
  simp only [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply] at this
  have hneg : ∀ q : Polynomial R, (Polynomial.toLaurent q).coeff (-(n + 1 : ℤ)) = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg (by omega)]
  rw [hneg p, ← one_mul (T (-(n + 1 : ℤ)))] at this
  rw [← map_one (LaurentPolynomial.C : R →+* R[T;T⁻¹]), ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  exact zero_ne_one this

/-- The variable kills the class of `x⁻¹`. -/
theorem x_smul_generator : (X 0 : WeylAlgebra R (Fin 1)) • principalPart R (T (-1)) = 0 := by
  rw [x_smul, ← LaurentPolynomial.T_add]
  simpa using monomial_eq_zero R 0

/-- A scalar of the Weyl algebra multiplies representatives. -/
theorem algebraMap_smul (c : R) (f : R[T;T⁻¹]) :
    algebraMap R (WeylAlgebra R (Fin 1)) c • principalPart R f = principalPart R (c • f) := by
  show principalPartsAction R (algebraMap R _ c) (Submodule.Quotient.mk f) = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]
  rfl

variable (k : Type u) [Field k]

/-- The map from `D/Dx` sending the generator to the class of `x⁻¹`. -/
def fromDelta : DeltaModule k (Fin 1) →ₗ[WeylAlgebra k (Fin 1)] principalParts k :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ _ (principalPart k (T (-1)))) <| by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact x_smul_generator k

theorem fromDelta_mk (w : WeylAlgebra k (Fin 1)) :
    fromDelta k (Submodule.Quotient.mk w) = w • principalPart k (T (-1)) := rfl

/-- In characteristic zero the class of `x⁻¹` generates. -/
theorem fromDelta_surjective [CharZero k] : Function.Surjective (fromDelta k) := by
  have hgen : ∀ n : ℕ, principalPart k (T (-(n + 1 : ℤ))) ∈ LinearMap.range (fromDelta k) := by
    intro n
    induction n with
    | zero => exact ⟨Submodule.Quotient.mk 1, by rw [fromDelta_mk, one_smul]; norm_num⟩
    | succ n ih =>
      have h : ((-(n + 1 : ℤ) : ℤ) : k) ≠ 0 := by exact_mod_cast (by omega : (-(n + 1 : ℤ)) ≠ 0)
      have key := Submodule.smul_mem _ (D 0) ih
      rw [d_smul_monomial] at key
      have key2 := Submodule.smul_mem _
        (algebraMap k (WeylAlgebra k (Fin 1)) ((-(n + 1 : ℤ) : ℤ) : k)⁻¹) key
      rw [algebraMap_smul, ← Int.cast_smul_eq_zsmul k, smul_smul, inv_mul_cancel₀ h, one_smul]
        at key2
      convert key2 using 3
      push_cast; ring
  intro y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (polynomialPart k) y
  show principalPart k f ∈ LinearMap.range (fromDelta k)
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | C_mul_T m c =>
    rw [← LaurentPolynomial.smul_eq_C_mul, ← algebraMap_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases m with m | m
    · rw [Int.ofNat_eq_natCast, monomial_eq_zero]
      exact Submodule.zero_mem _
    · rw [show Int.negSucc m = -(m + 1 : ℤ) from Int.negSucc_eq m]
      exact hgen m

/-- Every element of `D/Dx` is a combination of the derivatives of the generator. -/
theorem delta_spanned (w : WeylAlgebra k (Fin 1)) :
    (Submodule.Quotient.mk w : DeltaModule k (Fin 1)) ∈
      Submodule.span k (Set.range fun n : ℕ => (D 0 ^ n : WeylAlgebra k (Fin 1)) • delta k (Fin 1)) := by
  set S := Submodule.span k
    (Set.range fun n : ℕ => (D 0 ^ n : WeylAlgebra k (Fin 1)) • delta k (Fin 1))
  have hd : ∀ v ∈ S, (D 0 : WeylAlgebra k (Fin 1)) • v ∈ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact Submodule.subset_span ⟨n + 1, by
        show (D 0 ^ (n + 1) : WeylAlgebra k (Fin 1)) • delta k (Fin 1) = _
        rw [pow_succ', mul_smul]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact S.smul_mem c hx
  have hgen : ∀ n : ℕ, (X 0 : WeylAlgebra k (Fin 1)) • (D 0 ^ n : WeylAlgebra k (Fin 1)) •
      delta k (Fin 1) ∈ S := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_smul, delta, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_range_self 0))]
      exact S.zero_mem
    | succ n ih =>
      have h : (X 0 * D 0 : WeylAlgebra k (Fin 1)) = D 0 * X 0 - 1 := by
        have := RingQuot.mkAlgHom_rel k (Rel.DXSelf (R := k) (0 : Fin 1))
        simp only [map_mul, map_add, map_one] at this
        rw [eq_sub_iff_add_eq]
        exact this.symm
      rw [pow_succ', mul_smul, ← mul_smul (X 0) (D 0), h, sub_smul, one_smul, mul_smul]
      exact S.sub_mem (hd _ ih) (Submodule.subset_span ⟨n, rfl⟩)
  have hx : ∀ v ∈ S, (X 0 : WeylAlgebra k (Fin 1)) • v ∈ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hgen n
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact S.smul_mem c hx
  have hall : ∀ a : FreeAlgebra k (Fin 1 ⊕ Fin 1), ∀ v ∈ S,
      (RingQuot.mkAlgHom k (Rel k (Fin 1)) a : WeylAlgebra k (Fin 1)) • v ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c => intro v hv; rw [AlgHom.commutes, _root_.algebraMap_smul]; exact S.smul_mem c hv
    | grade1 j =>
      intro v hv
      rcases j with i | i <;> rw [Subsingleton.elim i 0]
      · exact hx v hv
      · exact hd v hv
    | mul a b ha hb => intro v hv; rw [map_mul, mul_smul]; exact ha _ (hb v hv)
    | add a b ha hb => intro v hv; rw [map_add, add_smul]; exact S.add_mem (ha v hv) (hb v hv)
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k (Fin 1)) w
  have h := hall a _ (Submodule.subset_span ⟨0, rfl⟩)
  simpa [delta, ← Submodule.Quotient.mk_smul] using h

/-- Over a field of characteristic zero the principal parts are `D/Dx`. -/
theorem fromDelta_bijective [CharZero k] : Function.Bijective (fromDelta k) := by
  refine ⟨?_, fromDelta_surjective k⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (delta_spanned k w)
  -- the derivatives of `x⁻¹` are non-zero multiples of the distinct negative powers
  have hiter : ∀ n : ℕ, ∃ a : k, a ≠ 0 ∧
      (D 0 ^ n : WeylAlgebra k (Fin 1)) • principalPart k (T (-1)) =
        principalPart k (a • T (-(n + 1 : ℤ))) := by
    intro n
    induction n with
    | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, one_smul, one_smul]; norm_num⟩
    | succ n ih =>
      obtain ⟨a, ha, e⟩ := ih
      refine ⟨a * ((-(n + 1 : ℤ) : ℤ) : k), mul_ne_zero ha
        (by exact_mod_cast (by omega : (-(n + 1 : ℤ)) ≠ 0)), ?_⟩
      rw [pow_succ', mul_smul, e, ← algebraMap_smul, ← mul_smul, ← Algebra.commutes, mul_smul,
        d_smul_monomial, algebraMap_smul, ← Int.cast_smul_eq_zsmul k, smul_smul]
      congr 4
  choose a ha e using hiter
  rw [← hc, Finsupp.sum, map_sum] at hz
  have hz' : principalPart k (∑ n ∈ c.support, (c n * a n) • T (-(n + 1 : ℤ))) = 0 := by
    rw [← hz]
    show (polynomialPart k).mkQ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← _root_.algebraMap_smul (WeylAlgebra k (Fin 1)) (c n), map_smul, map_smul, map_smul,
      show fromDelta k (delta k (Fin 1)) = principalPart k (T (-1)) from by
        rw [delta, fromDelta_mk, one_smul],
      e, algebraMap_smul, smul_smul]
    rfl
  have hc0 : c = 0 := by
    ext n
    by_contra hn
    obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero (polynomialPart k)).1 hz'
    have hneg : ∀ q : Polynomial k, (Polynomial.toLaurent q).coeff (-(n + 1 : ℤ)) = 0 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]
      | monomial m a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
          ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, if_neg (by omega)]
    have := congrArg (fun f : k[T;T⁻¹] => f.coeff (-(n + 1 : ℤ))) hp
    simp only [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply, hneg,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, LaurentPolynomial.smul_eq_C_mul,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at this
    rw [Finset.sum_eq_single n
      (fun m _ hm => Finsupp.single_eq_of_ne (by omega))
      (fun h => absurd (Finsupp.notMem_support_iff.1 h) hn), Finsupp.single_eq_same] at this
    exact mul_ne_zero hn (ha n) this.symm
  rw [← hc, hc0, Finsupp.sum_zero_index]

end WeylAlgebra.PrincipalPartsTests

end
