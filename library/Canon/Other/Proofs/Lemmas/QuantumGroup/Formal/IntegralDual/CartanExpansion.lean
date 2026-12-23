import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanBinomial
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Exponentials and monomials in Cartan elements

An exponential `exp (ℏ ∑ f_i z_i)` of commuting elements of `U_ℏ` is the sum of the monomials
`z ^ λ` with the coefficients `ℏ ^ |λ| ∏ f_i ^ λ_i / λ_i!`, and the even Cartan monomials times
their factors `(q; q)_κ` are combinations over `ℤ[v, v⁻¹]` of such exponentials.

## Main results

* `Canon.FormalQuantumGroup.exists_mk_expSeries_sub_sum`: the expansion modulo a power of `ℏ`.
* `Canon.FormalQuantumGroup.prod_pochhammer_smul_evenCartanMonomial`: the combination.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped LaurentPolynomial
open LaurentPolynomial (T)

section Expansion

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

omit [CharZero k] in
/-- A class is the sum of the classes of its coefficients modulo a power of `ℏ`. -/
theorem exists_mk_sub_sum_coeff (u : PowerSeries (Free I k)) (N : ℕ) :
    ∃ v, mk a d u - ∑ m ∈ Finset.range N, (X : PowerSeries k) ^ m • constClass a d (coeff m u) =
      (X : PowerSeries k) ^ N • v := by
  have h : (X : PowerSeries (Free I k)) ^ N ∣
      u - ∑ m ∈ Finset.range N, X ^ m * C (coeff m u) := by
    refine X_pow_dvd_iff.2 fun j hj ↦ ?_
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single j (fun m _ hmj ↦ ?_)
      (fun hh ↦ absurd (Finset.mem_range.2 hj) hh)]
    · simp
    · rw [coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_C, if_neg (by omega)]
      · rfl
  obtain ⟨v, hv⟩ := h
  refine ⟨mk a d v, ?_⟩
  rw [← mk_X_pow_mul, ← hv, map_sub, map_sum]
  simp [mk_X_pow_mul, constClass, constSeries]

/-- Scalars come out of a product of commuting factors. -/
theorem noncommProd_smul {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (s : Finset ι)
    (c : ι → R) (x : ι → A) (h : (s : Set ι).Pairwise (Function.onFun Commute x))
    (h' : (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ c i • x i)) :
    s.noncommProd (fun i ↦ c i • x i) h' = (∏ i ∈ s, c i) • s.noncommProd x h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Finset.prod_insert hi,
      ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))), smul_mul_smul_comm]

variable [Fintype I] [DecidableEq I]

/-- The exponential of a combination of commuting elements in their monomials, modulo a power of
the parameter. -/
theorem exists_mk_expSeries_sub_sum (z : I → Free I k)
    (hz : ∀ i j, Commute (constClass a d (z i)) (constClass a d (z j))) (f : I → k) (N : ℕ) :
    ∃ v, mk a d (expSeries (k := k) (∑ i, f i • z i)) -
      ∑ m ∈ Finset.range N, ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset I) m,
        ((X : PowerSeries k) ^ m * C (∏ i, f i ^ l i / (l i).factorial)) •
          Finset.univ.noncommProd (fun i ↦ constClass a d (z i) ^ l i)
            (fun i _ j _ _ ↦ (hz i j).pow_pow _ _) = (X : PowerSeries k) ^ N • v := by
  obtain ⟨v, hv⟩ := exists_mk_sub_sum_coeff (a := a) (d := d)
    (expSeries (k := k) (∑ i, f i • z i)) N
  refine ⟨v, ?_⟩
  rw [← hv]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show coeff m (expSeries (k := k) (∑ i, f i • z i)) =
    algebraMap ℚ k (m.factorial : ℚ)⁻¹ • (∑ i, f i • z i) ^ m by simp [expSeries],
    map_smul, map_pow, map_sum,
    Finset.sum_pow_eq_sum_piAntidiag_of_commute (s := Finset.univ) _
      (fun i _ j _ _ ↦ by
        simpa [Function.onFun] using ((hz i j).smul_left (f i)).smul_right (f j)) m,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_piAntidiag] at hl
  have hprod : Finset.univ.noncommProd (fun i ↦ constClass a d (f i • z i) ^ l i)
      (fun i _ j _ _ ↦ by
        simpa [Function.onFun, map_smul] using
          ((((hz i j).smul_left (f i)).smul_right (f j)).pow_pow (l i) (l j))) =
      (∏ i, f i ^ l i) • Finset.univ.noncommProd (fun i ↦ constClass a d (z i) ^ l i)
        (fun i _ j _ _ ↦ (hz i j).pow_pow _ _) := by
    refine (Finset.noncommProd_congr rfl (fun i _ ↦ by rw [map_smul, smul_pow]) _).trans
      (noncommProd_smul Finset.univ (fun i ↦ f i ^ l i) (fun i ↦ constClass a d (z i) ^ l i)
        (fun i _ j _ _ ↦ (hz i j).pow_pow _ _) fun i _ j _ _ ↦
          (((hz i j).pow_pow (l i) (l j)).smul_left _).smul_right _)
  rw [hprod, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul,
    mul_smul, ← algebraMap_smul (PowerSeries k) (algebraMap ℚ k (m.factorial : ℚ)⁻¹ * _ * _)]
  congr 2
  rw [show algebraMap k (PowerSeries k) = (C : k →+* PowerSeries k) from rfl]
  congr 1
  have h := Nat.multinomial_spec Finset.univ l
  rw [hl.1] at h
  have hne : ∀ i, ((l i).factorial : k) ≠ 0 := fun i ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [map_inv₀, map_natCast, Finset.prod_div_distrib, div_eq_iff
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ hne i), ← h, Nat.cast_mul, Nat.cast_prod]
  have hm : ((∏ i, ((l i).factorial : k)) * (Nat.multinomial Finset.univ l : k)) ≠ 0 := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, h]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [mul_assoc, mul_div_assoc, div_self hm, mul_one]

end Expansion

variable {I : Type*} [Fintype I] [DecidableEq I] {a : I → I → ℤ} {d : I → ℂˣ} {n : I → ℕ}

/-- The exponents `f_i - ⌊κ_i / 2⌋`. -/
def evenExponent (κ f : I → ℕ) (i : I) : ℤ := (f i : ℤ) - (κ i / 2 : ℕ)

/-- The coefficient of an exponential in a scaled even Cartan monomial. -/
def evenCoefficient (n κ f : I → ℕ) : ℤ[T;T⁻¹] := ∏ i, (binomialPoly (n i) (κ i)).coeff (f i)

omit [DecidableEq I] in
/-- The exponentials of the combinations of the rows multiply by adding the exponents. -/
theorem mk_expSeries_cartanRow_mul (M : Matrix I I ℂ) (g g' : I → ℤ) :
    mk a d (expSeries (k := ℂ) (∑ i, (g i : ℂ) • cartanRow M i)) *
        mk a d (expSeries (k := ℂ) (∑ i, (g' i : ℂ) • cartanRow M i)) =
      mk a d (expSeries (k := ℂ) (∑ i, ((g + g') i : ℂ) • cartanRow M i)) := by
  rw [← map_mul]
  refine mk_congr ?_
  have hc : Commute (∑ i, (g i : ℂ) • constClass a d (cartanRow M i))
      (∑ i, (g' i : ℂ) • constClass a d (cartanRow M i)) := by
    classical
    exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      ((commute_constClass_cartanRow a d M i j).smul_left _).smul_right _
  rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Int.cast_add, add_smul,
    Finset.sum_add_distrib]
  exact (expSeries_add_of_commute (k := ℂ) hc).symm

/-- The exponentials of the combinations of the rows, on the group algebra of the exponents. -/
def cartanExponential (a : I → I → ℤ) (d : I → ℂˣ) (M : Matrix I I ℂ) :
    AddMonoidAlgebra (PowerSeries ℂ) (I → ℤ) →ₐ[PowerSeries ℂ] FormalQuantumGroup a d :=
  AddMonoidAlgebra.lift (PowerSeries ℂ) (FormalQuantumGroup a d) (I → ℤ)
    { toFun := fun g ↦ mk a d (expSeries (k := ℂ) (∑ i, (g.toAdd i : ℂ) • cartanRow M i))
      map_one' := by simp [expSeries_zero_eq_one]
      map_mul' := fun g g' ↦ by rw [toAdd_mul, mk_expSeries_cartanRow_mul] }

omit [DecidableEq I] in
/-- The value at a monomial. -/
theorem cartanExponential_single (M : Matrix I I ℂ) (g : I → ℤ) (c : PowerSeries ℂ) :
    cartanExponential a d M (AddMonoidAlgebra.single g c) =
      c • mk a d (expSeries (k := ℂ) (∑ i, (g i : ℂ) • cartanRow M i)) :=
  AddMonoidAlgebra.lift_single _ _ _

/-- The scaled even Cartan monomials as combinations of exponentials. -/
theorem prod_pochhammer_smul_evenCartanMonomial (hn : ∀ i, (d i : ℂ) = n i) (hn0 : ∀ i, n i ≠ 0)
    (M : Matrix I I ℂ) (κ : I → ℕ) :
    (∏ i, formalParameterHom (qPochhammer (T (2 * n i : ℤ)) (κ i))) • evenCartanMonomial a d M κ =
      ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
        formalParameterHom (evenCoefficient n κ f) •
          mk a d (expSeries (k := ℂ) (∑ i, (evenExponent κ f i : ℂ) • cartanRow M i)) := by
  let P : I → AddMonoidAlgebra (PowerSeries ℂ) (I → ℤ) := fun i ↦
    ∑ b ∈ Finset.range (κ i + 1), AddMonoidAlgebra.single (Pi.single i ((b : ℤ) - (κ i / 2 : ℕ)))
      (formalParameterHom ((binomialPoly (n i) (κ i)).coeff b))
  have hP : ∀ i, formalParameterHom (qPochhammer (T (2 * n i : ℤ)) (κ i)) •
      mk a d (evenCartanSeries (d i : ℂ) (cartanRow M i) (κ i)) = cartanExponential a d M
        (P i) := by
    intro i
    rw [← mk_scalarSeries_mul, hn i,
      pochhammer_smul_evenCartanSeries (n i) (κ i) (hn0 i) (cartanRow M i), map_sum]
    simp only [P, map_sum, cartanExponential_single, mk_scalarSeries_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same]
  rw [evenCartanMonomial, ← noncommProd_smul Finset.univ
    (fun i ↦ formalParameterHom (qPochhammer (T (2 * n i : ℤ)) (κ i)))
    (fun i ↦ mk a d (evenCartanSeries (d i : ℂ) (cartanRow M i) (κ i)))
    (fun i _ j _ _ ↦ commute_mk_evenCartanSeries a d M i j (κ i) (κ j)) fun i _ j _ _ ↦
    ((commute_mk_evenCartanSeries a d M i j (κ i) (κ j)).smul_left _).smul_right _]
  refine (Finset.noncommProd_congr rfl (fun i _ ↦ hP i) _).trans ?_
  rw [← Finset.map_noncommProd (s := Finset.univ) P
    (fun i _ j _ _ ↦ Commute.all _ _), Finset.noncommProd_eq_prod, Finset.prod_univ_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [AddMonoidAlgebra.prod_single, cartanExponential_single,
    Finset.univ_sum_single fun i ↦ (f i : ℤ) - (κ i / 2 : ℕ), evenCoefficient, map_prod]
  rfl

end Canon.FormalQuantumGroup

end
