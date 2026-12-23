import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing

/-!
# The values of the even binomials

With `Q = exp (c ℏ)` for a natural number `c ≥ 1`, the binomial `evenCartanSeries c y n` takes at
`y = z c` the value `Q ^ (-⌊n/2⌋ z)` times a Gaussian binomial: an element of `ℤ[v, v⁻¹]`, zero at
the first `n` of the points `0, -1, 1, -2, …` and a unit at the next one. Two neighbouring
binomials differ by one factor.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.4 and Appendix B.3.

## Main statements

* `Canon.FormalQuantumGroup.evenBinomial_value_mem`, `evenBinomial_value_eq_zero`,
  `evenBinomial_value_isUnit`: the values.
* `Canon.FormalQuantumGroup.evenCartanSeries_odd`, `evenCartanSeries_even`: the recursions.
-/

noncomputable section

open scoped LaurentPolynomial
open PowerSeries
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

section Series

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {B : Type*} [CommRing B] [Algebra k B]

/-- The product `∏ (exp (c (j + 1)) - 1)` over `j < n`. -/
def pochhammerSeries (c : k) (n : ℕ) : PowerSeries k :=
  ∏ j ∈ Finset.range n, ((QuantumGroup.formalExp (c * (j + 1)) : PowerSeries k) - 1)

omit [CharZero k] in
/-- An exponential minus one is `ℏ` times its quotient. -/
theorem X_mul_divX_expSeries (x : B) :
    X * divX (expSeries (k := k) x) = expSeries (k := k) x - 1 := by
  rw [← X_mul_divX (u := expSeries (k := k) x - 1) (by simp [expSeries])]
  congr 1
  ext m
  simp [divX, coeff_one]

omit [CharZero k] in
/-- The quotient times a power of `ℏ`. -/
theorem pochhammerSeries_eq (c : k) (n : ℕ) :
    pochhammerSeries c n = X ^ n * pochhammerQuotient c n := by
  rw [pochhammerSeries, pochhammerQuotient, ← Finset.card_range n, ← Finset.prod_const,
    Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← X_mul_divX (u := (QuantumGroup.formalExp (c * ((j : k) + 1)) : PowerSeries k) - 1)
    (by simp [QuantumGroup.formalExp, coeff_rescale, -coeff_zero_eq_constantCoeff])]
  congr 1
  ext m
  simp [divX, coeff_one]

/-- The product does not vanish. -/
theorem pochhammerSeries_ne_zero {c : k} (hc : c ≠ 0) (n : ℕ) : pochhammerSeries c n ≠ 0 := by
  rw [pochhammerSeries_eq]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) fun h ↦
    constantCoeff_pochhammerQuotient_ne_zero hc n (by rw [h, map_zero])

/-- A binomial times its denominator. -/
theorem scalarSeries_mul_evenCartanSeries {c : k} (hc : c ≠ 0) (y : B) (n : ℕ) :
    scalarSeries (pochhammerSeries c n) * evenCartanSeries c y n =
      expSeries (k := k) (-((n / 2 : ℕ) : k) • y) *
        ∏ j ∈ Finset.range n,
          (expSeries (k := k) (y + (c * ((j : k) - ((n - 1) / 2 : ℕ))) • (1 : B)) - 1) := by
  have hu : pochhammerSeries c n * (pochhammerQuotient c n)⁻¹ = X ^ n := by
    rw [pochhammerSeries_eq, mul_assoc,
      PowerSeries.mul_inv_cancel _ (constantCoeff_pochhammerQuotient_ne_zero hc n), mul_one]
  have hX : scalarSeries (A := B) (X : PowerSeries k) = X := by simp [scalarSeries]
  rw [evenCartanSeries, mul_assoc (scalarSeries _), ← mul_assoc, ← map_mul, hu, map_pow, hX,
    mul_left_comm, List.prod_ofFn,
    Fin.prod_univ_eq_prod_range
      (fun j ↦ divX (expSeries (k := k) (y + (c * ((j : k) - ((n - 1) / 2 : ℕ))) • (1 : B)))) n,
    ← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ X_mul_divX_expSeries _)

variable [IsDomain B] {c : k} (hc : c ≠ 0) (y : B) (m : ℕ)

include hc

/-- The factor of `Q^ev (2 m + 1)` over `Q^ev (2 m)`. -/
theorem evenCartanSeries_odd :
    scalarSeries ((QuantumGroup.formalExp (c * ((2 * m : ℕ) + 1)) : PowerSeries k) - 1) *
        evenCartanSeries c y (2 * m + 1) =
      (expSeries (k := k) (y + (c * (-(m : k))) • (1 : B)) - 1) *
        evenCartanSeries c y (2 * m) := by
  refine mul_left_cancel₀ (a := scalarSeries (A := B) (pochhammerSeries c (2 * m))) ?_ ?_
  · exact fun h ↦ pochhammerSeries_ne_zero hc _ (PowerSeries.map_injective _
      (RingHom.injective _) (h.trans (map_zero _).symm))
  rw [← mul_assoc, ← map_mul, show pochhammerSeries c (2 * m) *
      ((QuantumGroup.formalExp (c * ((2 * m : ℕ) + 1)) : PowerSeries k) - 1) =
        pochhammerSeries c (2 * m + 1) from (Finset.prod_range_succ _ _).symm,
    mul_left_comm, scalarSeries_mul_evenCartanSeries hc, scalarSeries_mul_evenCartanSeries hc,
    Finset.prod_range_succ', show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
    show (2 * m + 1 - 1) / 2 = m by omega, mul_left_comm (expSeries _ - 1),
    mul_comm (expSeries _ - 1) (∏ _ ∈ _, _)]
  congr 2
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    rw [show (2 * m - 1) / 2 = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    ring_nf
  · push_cast
    rw [zero_sub]

/-- The factor of `Q^ev (2 m + 2)` over `Q^ev (2 m + 1)`. -/
theorem evenCartanSeries_even :
    scalarSeries ((QuantumGroup.formalExp (c * ((2 * m + 1 : ℕ) + 1)) : PowerSeries k) - 1) *
        evenCartanSeries c y (2 * m + 1 + 1) =
      expSeries (k := k) (-y) *
        ((expSeries (k := k) (y + (c * ((m : k) + 1)) • (1 : B)) - 1) *
          evenCartanSeries c y (2 * m + 1)) := by
  refine mul_left_cancel₀ (a := scalarSeries (A := B) (pochhammerSeries c (2 * m + 1))) ?_ ?_
  · exact fun h ↦ pochhammerSeries_ne_zero hc _ (PowerSeries.map_injective _
      (RingHom.injective _) (h.trans (map_zero _).symm))
  rw [← mul_assoc, ← map_mul, show pochhammerSeries c (2 * m + 1) *
      ((QuantumGroup.formalExp (c * ((2 * m + 1 : ℕ) + 1)) : PowerSeries k) - 1) =
        pochhammerSeries c (2 * m + 1 + 1) from (Finset.prod_range_succ _ _).symm,
    scalarSeries_mul_evenCartanSeries hc,
    show scalarSeries (A := B) (pochhammerSeries c (2 * m + 1)) * (expSeries (k := k) (-y) *
        ((expSeries (k := k) (y + (c * ((m : k) + 1)) • (1 : B)) - 1) *
          evenCartanSeries c y (2 * m + 1))) = expSeries (k := k) (-y) *
        ((expSeries (k := k) (y + (c * ((m : k) + 1)) • (1 : B)) - 1) *
          (scalarSeries (A := B) (pochhammerSeries c (2 * m + 1)) *
            evenCartanSeries c y (2 * m + 1))) by ring,
    scalarSeries_mul_evenCartanSeries hc, Finset.prod_range_succ _ (2 * m + 1),
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 - 1) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega]
  rw [show (-((m + 1 : ℕ) : k)) • y = -y + -(m : k) • y by push_cast; module,
    expSeries_add_of_commute (Commute.all _ _),
    show (((2 * m + 1 : ℕ) : k) - (m : k)) = (m : k) + 1 by push_cast; ring]
  ring

end Series

section Values

/-- `exp (m ℏ)` lies in `ℤ[v, v⁻¹]`. -/
theorem formalExp_intCast_mem (m : ℤ) :
    (QuantumGroup.formalExp (m : ℂ) : PowerSeries ℂ) ∈ formalParameterHom.range := by
  refine ⟨T (2 * m), ?_⟩
  rw [formalParameterHom, LaurentPolynomial.eval₂_T, ← QuantumGroup.formalExp_intCast_mul]
  congr 2
  rw [Int.cast_mul, eq_ratCast]
  push_cast
  ring

variable (e : ℕ)

/-- The power `exp (e z ℏ)` of `Q`. -/
abbrev qPower (z : ℤ) : PowerSeries ℂ := (QuantumGroup.formalExp ((e * z : ℤ) : ℂ) : PowerSeries ℂ)

/-- The powers of `Q` multiply. -/
theorem qPower_mul (z w : ℤ) : qPower e z * qPower e w = qPower e (z + w) := by
  rw [qPower, qPower, qPower, ← Units.val_mul, ← QuantumGroup.formalExp_add, mul_add, Int.cast_add]

/-- The zeroth power of `Q` is one. -/
theorem qPower_zero : qPower e 0 = 1 := by
  ext (_ | m) <;> simp [qPower, QuantumGroup.formalExp, coeff_one,
    -coeff_zero_eq_constantCoeff]

/-- The product `∏ (Q ^ (u - j) - 1)` over `j < n`. -/
abbrev fallingSeries (n : ℕ) (u : ℤ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range n, (qPower e (u - j) - 1)

/-- The Gaussian binomials of integers lie in `ℤ[v, v⁻¹]`. -/
theorem exists_gaussian : ∀ (n : ℕ) (u : ℤ),
    ∃ a ∈ formalParameterHom.range, pochhammerSeries (e : ℂ) n * a = fallingSeries e n u := by
  intro n
  induction n with
  | zero => exact fun u ↦ ⟨1, one_mem _, by simp [pochhammerSeries, fallingSeries]⟩
  | succ n ih =>
    intro u
    have key : ∀ u : ℤ, fallingSeries e (n + 1) (u + 1) - fallingSeries e (n + 1) u =
        fallingSeries e n u * (qPower e (u - n) * (qPower e (n + 1) - 1)) := fun u ↦ by
      rw [fallingSeries, fallingSeries, Finset.prod_range_succ', Finset.prod_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub,
        fallingSeries]
      rw [mul_sub (qPower e (u - n)), qPower_mul, mul_one,
        show u - n + (n + 1) = u + 1 by ring]
      ring
    have hden : pochhammerSeries (e : ℂ) (n + 1) =
        pochhammerSeries (e : ℂ) n * (qPower e (n + 1) - 1) := by
      rw [pochhammerSeries, Finset.prod_range_succ]
      simp [pochhammerSeries, qPower]
    induction u using Int.induction_on with
    | zero =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, fallingSeries, Finset.prod_range_succ']
      simp [qPower_zero]
    | succ u hu =>
      obtain ⟨a, ha, h⟩ := hu
      obtain ⟨b, hb, h'⟩ := ih u
      refine ⟨a + qPower e (u - n) * b, add_mem ha (mul_mem (formalExp_intCast_mem _) hb), ?_⟩
      rw [mul_add, h, hden]
      linear_combination (qPower e (u - n) * (qPower e (n + 1) - 1)) * h' - key u
    | pred u hu =>
      obtain ⟨a, ha, h⟩ := hu
      obtain ⟨b, hb, h'⟩ := ih (-(u : ℤ) - 1)
      refine ⟨a - qPower e (-(u : ℤ) - 1 - n) * b,
        sub_mem ha (mul_mem (formalExp_intCast_mem _) hb), ?_⟩
      have hk := key (-(u : ℤ) - 1)
      rw [sub_add_cancel] at hk
      rw [mul_sub, h, hden]
      linear_combination hk - (qPower e (-(u : ℤ) - 1 - n) * (qPower e (n + 1) - 1)) * h'

/-- The value of the binomial at `y = z e`. -/
abbrev evenBinomialValue (n : ℕ) (z : ℤ) : PowerSeries ℂ :=
  evenCartanSeries (e : ℂ) ((z : ℂ) * e) n

/-- A value times its denominator. -/
theorem pochhammer_mul_value (he : e ≠ 0) (n : ℕ) (z : ℤ) :
    pochhammerSeries (e : ℂ) n * evenBinomialValue e n z =
      qPower e (-((n / 2 : ℕ) * z)) * fallingSeries e n (z + (n / 2 : ℕ)) := by
  have hS : ∀ s : PowerSeries ℂ, scalarSeries (A := ℂ) s = s := fun s ↦ by
    ext m; simp [scalarSeries]
  have hE : ∀ x : ℂ, expSeries (k := ℂ) x =
      (QuantumGroup.formalExp x : PowerSeries ℂ) := fun x ↦ by
    ext m; simp [expSeries, QuantumGroup.formalExp, coeff_rescale, mul_comm]
  have h := scalarSeries_mul_evenCartanSeries (k := ℂ) (Nat.cast_ne_zero.2 he) ((z : ℂ) * e) n
  rw [hS] at h
  rw [evenBinomialValue, h, ← Finset.prod_range_reflect]
  congr 1
  · rw [hE]
    congr 2
    rw [smul_eq_mul]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    rw [hE]
    congr 3
    rw [Nat.cast_sub (by omega : j ≤ n - 1), smul_eq_mul, mul_one]
    have hb : ((n / 2 : ℕ) : ℂ) + ((n - 1) / 2 : ℕ) = (n - 1 : ℕ) := by
      exact_mod_cast show n / 2 + (n - 1) / 2 = n - 1 by omega
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    linear_combination -(e : ℂ) * hb

variable {e} (he : e ≠ 0)
include he

/-- The values are integral. -/
theorem evenBinomial_value_mem (n : ℕ) (z : ℤ) :
    evenBinomialValue e n z ∈ formalParameterHom.range := by
  obtain ⟨a, ha, h⟩ := exists_gaussian e n (z + (n / 2 : ℕ))
  have : evenBinomialValue e n z = qPower e (-((n / 2 : ℕ) * z)) * a := by
    refine mul_left_cancel₀ (pochhammerSeries_ne_zero (Nat.cast_ne_zero.2 he) n) ?_
    rw [pochhammer_mul_value e he, ← h]
    ring
  rw [this]
  exact mul_mem (formalExp_intCast_mem _) ha

/-- The points `0, -1, 1, -2, …` of the interpolation. -/
abbrev samplePoint (n : ℕ) : ℤ :=
  if Even n then (n / 2 : ℕ) else -((n / 2 : ℕ) + 1)

/-- A value at an earlier point vanishes. -/
theorem evenBinomial_value_eq_zero {n l : ℕ} (hl : l < n) :
    evenBinomialValue e n (samplePoint l) = 0 := by
  refine (mul_eq_zero.1 ((pochhammer_mul_value e he n _).trans ?_)).resolve_left
    (pochhammerSeries_ne_zero (Nat.cast_ne_zero.2 he) n)
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (samplePoint l + (n / 2 : ℕ)).toNat)
    (Finset.mem_range.2 ?_) ?_)
  · unfold samplePoint; split_ifs with h <;> rw [Nat.even_iff] at h <;> omega
  · rw [Int.toNat_of_nonneg (by
      unfold samplePoint; split_ifs with h <;> rw [Nat.even_iff] at h <;> omega), sub_self,
      qPower_zero, sub_self]

/-- The value at the next point is a unit. -/
theorem evenBinomial_value_isUnit (n : ℕ) :
    ∃ b ∈ formalParameterHom.range, evenBinomialValue e n (samplePoint n) * b = 1 := by
  have hne := pochhammerSeries_ne_zero (c := (e : ℂ)) (Nat.cast_ne_zero.2 he) n
  suffices ∃ u b, u ∈ formalParameterHom.range ∧ b ∈ formalParameterHom.range ∧ u * b = 1 ∧
      fallingSeries e n (samplePoint n + (n / 2 : ℕ)) = pochhammerSeries (e : ℂ) n * u by
    obtain ⟨u, b, -, hb, hub, h⟩ := this
    refine ⟨qPower e ((n / 2 : ℕ) * samplePoint n) * b,
      mul_mem (formalExp_intCast_mem _) hb, ?_⟩
    have hv : evenBinomialValue e n (samplePoint n) =
        qPower e (-((n / 2 : ℕ) * samplePoint n)) * u := by
      refine mul_left_cancel₀ hne ?_
      rw [pochhammer_mul_value e he, h]
      ring
    rw [hv, mul_mul_mul_comm, qPower_mul, neg_add_cancel, qPower_zero, hub, one_mul]
  unfold samplePoint
  split_ifs with h
  · refine ⟨1, 1, one_mem _, one_mem _, one_mul 1, ?_⟩
    rw [mul_one, pochhammerSeries, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    have := Nat.even_iff.1 h
    rw [show ((n / 2 : ℕ) : ℤ) + (n / 2 : ℕ) - j = ((n - 1 - j : ℕ) : ℤ) + 1 by omega]
    simp [qPower]
  · refine ⟨∏ j ∈ Finset.range n, -qPower e (-((j : ℤ) + 1)),
      ∏ j ∈ Finset.range n, -qPower e ((j : ℤ) + 1),
      prod_mem fun j _ ↦ neg_mem (formalExp_intCast_mem _),
      prod_mem fun j _ ↦ neg_mem (formalExp_intCast_mem _), ?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [neg_mul_neg, qPower_mul, neg_add_cancel, qPower_zero]
    · rw [pochhammerSeries, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show -(((n / 2 : ℕ) : ℤ) + 1) + (n / 2 : ℕ) - j = -((j : ℤ) + 1) by ring,
        show (QuantumGroup.formalExp ((e : ℂ) * ((j : ℂ) + 1)) : PowerSeries ℂ) =
          qPower e ((j : ℤ) + 1) by simp [qPower], mul_neg, sub_mul, qPower_mul, add_neg_cancel,
        qPower_zero, one_mul, neg_sub]

end Values

end Canon.FormalQuantumGroup

end
