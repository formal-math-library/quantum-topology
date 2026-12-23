import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio

/-!
# The even monomials of the integral form

For an element `y` above the logarithm of a square of a Cartan element, `evenCartanSeries c y n` is
`exp (-⌊n/2⌋ y) ∏ (1 - exp (y + c (j - ⌊(n-1)/2⌋))) / (1 - exp (c (j + 1)))` over `j < n`. With
`c = d i` and `y = d i H i` it is the element `Q^ev` of the `i`-th coordinate, with `y` the element
of a fundamental weight the one of the simply connected form. With the divided PBW monomials they
give the two families `F^(m) K_m Q^ev E^(n)` that are orthogonal for the clasp form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.4, 5.5 and 5.8.

## Main definitions

* `Canon.FormalQuantumGroup.evenCartanSeries`: the binomial of one exponential.
* `Canon.FormalQuantumGroup.evenCartanMonomial`: their products.
* `Canon.FormalQuantumGroup.evenMonomial`, `evenDualMonomial`: the two families.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Series

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A]
  [Ring B] [Algebra k B]

/-- The series `∏ (exp (c (j + 1)) - 1) / ℏ` over `j < n`, which is `± (q; q)_n / ℏ ^ n` for
`q = exp (c ℏ)`. -/
def pochhammerQuotient (c : k) (n : ℕ) : PowerSeries k :=
  ∏ j ∈ Finset.range n, divX (QuantumGroup.formalExp (c * (j + 1)) : PowerSeries k)

/-- The binomial `exp (-⌊n/2⌋ y) ∏ (exp (y + c (j - ⌊(n-1)/2⌋)) - 1) / (exp (c (j + 1)) - 1)`
over `j < n`. -/
def evenCartanSeries (c : k) (y : A) (n : ℕ) : PowerSeries A :=
  scalarSeries (pochhammerQuotient c n)⁻¹ * expSeries (k := k) (-((n / 2 : ℕ) : k) • y) *
    (List.ofFn fun j : Fin n ↦
      divX (expSeries (k := k) (y + (c * ((j : k) - ((n - 1) / 2 : ℕ))) • (1 : A)))).prod

omit [CharZero k] in
/-- The quotient has constant term `c ^ n n!`. -/
theorem constantCoeff_pochhammerQuotient (c : k) (n : ℕ) :
    constantCoeff (pochhammerQuotient c n) = ∏ j ∈ Finset.range n, c * (j + 1) := by
  simp [pochhammerQuotient, divX, QuantumGroup.formalExp, coeff_rescale, map_prod]

/-- The quotient has non-zero constant term. -/
theorem constantCoeff_pochhammerQuotient_ne_zero {c : k} (hc : c ≠ 0) (n : ℕ) :
    constantCoeff (pochhammerQuotient c n) ≠ 0 := by
  rw [constantCoeff_pochhammerQuotient]
  exact Finset.prod_ne_zero_iff.2 fun j _ ↦ mul_ne_zero hc (Nat.cast_add_one_ne_zero j)

omit [CharZero k] in
/-- An element commuting with the exponent commutes with all coefficients of the exponential. -/
theorem commute_C_expSeries {z x : A} (h : Commute z x) :
    Commute (PowerSeries.C z) (expSeries (k := k) x) :=
  PowerSeries.ext fun m ↦ by
    simp [expSeries, coeff_C_mul, coeff_mul_C, (h.pow_right m).eq]

omit [CharZero k] [Algebra ℚ k] in
/-- Quotients by `ℏ` keep commuting with constants. -/
theorem commute_C_divX {z : A} {u : PowerSeries A} (h : Commute (PowerSeries.C z) u) :
    Commute (PowerSeries.C z) (divX u) :=
  PowerSeries.ext fun m ↦ by
    simpa [divX, coeff_C_mul, coeff_mul_C] using congrArg (coeff (m + 1)) h.eq

omit [CharZero k] in
/-- An element commuting with `y` commutes with all coefficients of the binomial of `y`. -/
theorem commute_C_evenCartanSeries {z y : A} (h : Commute z y) (c : k) (n : ℕ) :
    Commute (PowerSeries.C z) (evenCartanSeries c y n) := by
  refine ((Commute.mul_right ?_ (commute_C_expSeries (h.smul_right _)))).mul_right
    (Commute.list_prod_right _ _ fun u hu ↦ ?_)
  · exact (scalarSeries_commute _ _).symm
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact commute_C_divX (commute_C_expSeries (h.add_right ((Commute.one_right z).smul_right _)))

omit [CharZero k] in
/-- The binomials of commuting elements commute. -/
theorem commute_evenCartanSeries {y z : A} (h : Commute y z) (c c' : k) (m n : ℕ) :
    Commute (evenCartanSeries c y m) (evenCartanSeries c' z n) := by
  refine HAdic.commute_of_coeff fun i j ↦ ?_
  have h1 : Commute (coeff i (evenCartanSeries c y m)) z := by
    have := congrArg (coeff i) (commute_C_evenCartanSeries h.symm c m).eq
    rw [coeff_C_mul, coeff_mul_C] at this
    exact this.symm
  have h2 := congrArg (coeff j) (commute_C_evenCartanSeries h1 c' n).eq
  rwa [coeff_C_mul, coeff_mul_C] at h2

omit [CharZero k] in
/-- Algebra maps carry binomials to binomials. -/
theorem mapAlgHom_evenCartanSeries (g : A →ₐ[k] B) (c : k) (y : A) (n : ℕ) :
    mapAlgHom g (evenCartanSeries c y n) = evenCartanSeries c (g y) n := by
  have hdiv : ∀ u : PowerSeries A, mapAlgHom g (divX u) = divX (mapAlgHom g u) := fun u ↦ by
    ext m; simp [mapAlgHom_apply, divX]
  simp [evenCartanSeries, map_list_prod, List.map_ofFn, Function.comp_def, hdiv,
    mapAlgHom_scalarSeries, mapAlgHom_expSeries_apply]

end Series

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

/-- The element `∑ M i j H j` of the free algebra for a row of a matrix. -/
def cartanRow (M : Matrix I I k) (i : I) : Free I k :=
  ∑ j, M i j • freeH j

omit [DecidableEq I] [CharZero k] in
/-- The rows of a matrix give commuting classes. -/
theorem commute_constClass_cartanRow (a : I → I → ℤ) (d : I → kˣ) (M : Matrix I I k) (i j : I) :
    Commute (constClass a d (cartanRow M i)) (constClass a d (cartanRow M j)) := by
  simp only [cartanRow, map_sum, map_smul]
  exact Commute.sum_left _ _ _ fun l _ ↦ Commute.sum_right _ _ _ fun l' _ ↦
    ((commute_constClass_H l l').smul_left _).smul_right _

omit [DecidableEq I] [CharZero k] in
/-- The binomials of the rows of a matrix commute in `U_ℏ`. -/
theorem commute_mk_evenCartanSeries (a : I → I → ℤ) (d : I → kˣ) (M : Matrix I I k) (i j : I)
    (m n : ℕ) :
    Commute (mk a d (evenCartanSeries (d i : k) (cartanRow M i) m))
      (mk a d (evenCartanSeries (d j : k) (cartanRow M j) n)) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  refine mk_congr ?_
  rw [map_mul, map_mul, mapAlgHom_evenCartanSeries, mapAlgHom_evenCartanSeries]
  exact commute_evenCartanSeries (commute_constClass_cartanRow a d M i j) _ _ _ _

/-- The product over `i` of the binomials with `c = d i` of the rows of a matrix. -/
def evenCartanMonomial (a : I → I → ℤ) (d : I → kˣ) (M : Matrix I I k) (κ : I → ℕ) :
    FormalQuantumGroup a d :=
  Finset.univ.noncommProd (fun i ↦ mk a d (evenCartanSeries (d i : k) (cartanRow M i) (κ i)))
    fun i _ j _ _ ↦ commute_mk_evenCartanSeries a d M i j _ _

variable (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- The element `F^(m) K_m Q^ev(κ) E^(n)` of the basis of the even part of the integral form. -/
def evenMonomial (J : PBWIndex w) : FormalQuantumGroup D.a d :=
  pbwMonomial D d w J.1 0 0 *
    evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : k)) J.2.1 *
    pbwMonomial D d w 0 0 J.2.2

/-- The element `F^(n) K_n Q̆^ev(κ) E^(m)` of the simply connected form, paired by the clasp form
with `evenMonomial` of the same index only. -/
def evenDualMonomial (J : PBWIndex w) : FormalQuantumGroup D.a d :=
  pbwMonomial D d w J.2.2 0 0 * evenCartanMonomial D.a d (gramMatrix D.a d)⁻¹ J.2.1 *
    pbwMonomial D d w 0 0 J.1

end Canon.FormalQuantumGroup

end
