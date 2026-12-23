import Canon.Skein.SolidTorusCurve
import Canon.Lemmas.Skein.SolidTorusCurve
import Mathlib.Tactic.NormNum

/-!
# Tests for the elements `x_{p,q}` of the skein module of the solid torus

The elements `Skein.solidTorusX R A p q` are defined through the elements
`Skein.solidTorusY R A p q`, given by two starting values and a recurrence.  The tests check:

* the starting values of `y_{p,q}`, the recurrence for every integer `p`, upward and downward,
  and that these determine the `y_{p,q}`;
* Lemma 3 of the source: `x_{p,q}` is the class of the curve `(p, q)_T` of the torus;
* values: `x_{0,q}` is a multiple of the empty link, `x_{1,q}` is the longitude with `q` twists,
  `x_{0,0} = 2`, `x_{2,0} = α² - 2`, and `x_{-p,-q} = x_{p,q}`;
* the action of the curves of the torus on the `x_{p,q}`, a product-to-sum formula;
* what fails: `x_{1,0}` is not a multiple of the empty link, and with the factor `(-A⁻³)^q`
  for `y_{1,q}`, as we read the source, the starting value would be a different one.
-/

namespace Skein

open QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The starting value `y_{0,q} = (-A²)^q + (-A⁻²)^q`, a multiple of the empty link. -/
theorem solidTorusY_zero (q : ℤ) :
    solidTorusY R A 0 q
      = ((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • SolidTorusSkein.mk R A 1 := by
  rw [solidTorusY, if_pos le_rfl, Int.toNat_zero, longitudeRecurrence]

/-- The starting value `y_{1,q} = (-A⁻²)^q (1, 0)`. -/
theorem solidTorusY_one (q : ℤ) :
    solidTorusY R A 1 q
      = (((-A⁻¹ ^ 2) ^ q : Rˣ) : R) • SolidTorusSkein.mk R A (threaded A detForm (1, 0)) := by
  rw [solidTorusY, if_pos zero_le_one, Int.toNat_one, longitudeRecurrence]

/-- Lemma 3 of the source, for the `y_{p,q}`: `y_{p,q}` is `A^(pq)` times the class of the curve
`(p, q)_T` of the torus, pushed into the solid torus. -/
theorem solidTorusY_eq_smul_mk_threaded (p q : ℤ) :
    solidTorusY R A p q
      = ((A ^ (p * q) : Rˣ) : R) • SolidTorusSkein.mk R A (threaded A detForm (p, q)) := by
  rw [solidTorusY]
  split_ifs with hp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [Int.toNat_natCast]
    refine eq_of_nat_three_term (fun x => threaded A detForm (1, 0) • x) _
      (fun n : ℕ => ((A ^ ((n : ℤ) * q) : Rˣ) : R) •
        solidTorusClass R A (threaded A detForm ((n : ℤ), q)))
      (fun n => rfl) (fun n => ?_) ?_ ?_ n
    · have h := weighted_class_recurrence R A ((n : ℤ) + 2) q
      rw [show (n : ℤ) + 2 - 1 = n + 1 by ring, show (n : ℤ) + 2 - 2 = n by ring] at h
      exact_mod_cast h
    · have h := weighted_class_zero R A q
      rw [solidTorusClass_apply, solidTorusClass_apply] at h
      exact_mod_cast h.symm
    · have h := weighted_class_one R A q
      rw [solidTorusClass_apply, solidTorusClass_apply] at h
      exact_mod_cast h.symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ 1 - p by omega)
    have hp' : p = 1 - (n : ℤ) := by omega
    rw [hn, Int.toNat_natCast, hp']
    refine eq_of_nat_three_term (fun x => threaded A detForm (1, 0) • x) _
      (fun n : ℕ => ((A ^ ((1 - (n : ℤ)) * q) : Rˣ) : R) •
        solidTorusClass R A (threaded A detForm (1 - (n : ℤ), q)))
      (fun n => rfl) (fun n => ?_) ?_ ?_ n
    · have h := weighted_class_recurrence R A (1 - (n : ℤ)) q
      rw [show 1 - (n : ℤ) - 1 = 1 - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show 1 - (n : ℤ) - 2 = 1 - ((n + 2 : ℕ) : ℤ) by push_cast; ring] at h
      rw [h]
      abel
    · have h := weighted_class_one R A q
      rw [solidTorusClass_apply, solidTorusClass_apply] at h
      rw [Nat.cast_zero, sub_zero]
      exact h.symm
    · have h := weighted_class_zero R A q
      rw [solidTorusClass_apply, solidTorusClass_apply] at h
      rw [Nat.cast_one, sub_self]
      exact h.symm

/-- The recurrence `y_{p,q} = α · y_{p-1,q} - y_{p-2,q}`, for every integer `p`. -/
theorem solidTorusY_recurrence (p q : ℤ) :
    solidTorusY R A p q
      = threaded A detForm (1, 0) • solidTorusY R A (p - 1) q - solidTorusY R A (p - 2) q := by
  rw [solidTorusY_eq_smul_mk_threaded, solidTorusY_eq_smul_mk_threaded,
    solidTorusY_eq_smul_mk_threaded]
  exact weighted_class_recurrence R A p q

/-- The recurrence run downward: `y_{p-2,q} = α · y_{p-1,q} - y_{p,q}`. -/
theorem solidTorusY_downward (p q : ℤ) :
    solidTorusY R A (p - 2) q
      = threaded A detForm (1, 0) • solidTorusY R A (p - 1) q - solidTorusY R A p q := by
  rw [solidTorusY_recurrence R A p q]
  abel

/-- The starting values and the recurrence determine the `y_{p,q}`: a family with the same
starting values and the same recurrence for every integer `p` is the family `y_{p,q}`. -/
theorem eq_solidTorusY_of_recurrence (q : ℤ) (y : ℤ → SolidTorusSkein R A)
    (h0 : y 0 = ((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) •
      SolidTorusSkein.mk R A 1)
    (h1 : y 1 = (((-A⁻¹ ^ 2) ^ q : Rˣ) : R) •
      SolidTorusSkein.mk R A (threaded A detForm (1, 0)))
    (hrec : ∀ p, y p = threaded A detForm (1, 0) • y (p - 1) - y (p - 2)) (p : ℤ) :
    y p = solidTorusY R A p q :=
  eq_of_three_term (fun x => threaded A detForm (1, 0) • x) y (fun p => solidTorusY R A p q)
    hrec (fun p => solidTorusY_recurrence R A p q) (by rw [h0, solidTorusY_zero])
    (by rw [h1, solidTorusY_one]) p

/-- Lemma 3 of the source: `x_{p,q}` is the class in the solid torus of the curve `(p, q)_T` of
the torus. -/
theorem solidTorusX_eq_mk_threaded (p q : ℤ) :
    solidTorusX R A p q = SolidTorusSkein.mk R A (threaded A detForm (p, q)) := by
  rw [solidTorusX, solidTorusY_eq_smul_mk_threaded, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The curves `(0, q)_T` are multiples of the empty link: `x_{0,q} = (-A²)^q + (-A⁻²)^q`. -/
theorem solidTorusX_zero_left (q : ℤ) :
    solidTorusX R A 0 q
      = ((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • SolidTorusSkein.mk R A 1 := by
  rw [solidTorusX, solidTorusY_zero, zero_mul, neg_zero, zpow_zero, Units.val_one, one_smul]

/-- The meridian `(0, 1)` bounds a disc: `x_{0,1} = -(A² + A⁻²)` times the empty link. -/
theorem solidTorusX_zero_one :
    solidTorusX R A 0 1
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • SolidTorusSkein.mk R A 1 := by
  rw [solidTorusX_zero_left, zpow_one, zpow_one]
  congr 1
  simp only [Units.val_neg, Units.val_pow_eq_pow_val]
  ring

/-- The empty curve `(0, 0)_T` is twice the empty link: `x_{0,0} = 2`. -/
theorem solidTorusX_zero_zero :
    solidTorusX R A 0 0 = (2 : R) • SolidTorusSkein.mk R A 1 := by
  rw [solidTorusX_zero_left, zpow_zero, zpow_zero, Units.val_one, one_add_one_eq_two]

/-- The curve `(1, q)` is the longitude with `q` twists: `x_{1,q} = (-A⁻³)^q α`. -/
theorem solidTorusX_one_left (q : ℤ) :
    solidTorusX R A 1 q
      = (((-A⁻¹ ^ 3) ^ q : Rˣ) : R) • SolidTorusSkein.mk R A (threaded A detForm (1, 0)) := by
  rw [solidTorusX_eq_mk_threaded, ← solidTorusClass_apply, solidTorusClass_threaded_one,
    solidTorusClass_apply]

/-- The relation `(1, 1) = -A⁻³ (1, 0)` of the solid torus: `x_{1,1} = -A⁻³ x_{1,0}`. -/
theorem solidTorusX_one_one :
    solidTorusX R A 1 1 = (-(((A⁻¹ : Rˣ) : R) ^ 3)) • solidTorusX R A 1 0 := by
  rw [solidTorusX_one_left, solidTorusX_one_left, zpow_one, zpow_zero, Units.val_one, one_smul]
  congr 1

/-- The curve `(1, 0)` is the curve `α` that goes once around the solid torus, and `x_{2,0}` is
`α² - 2`: two parallel copies of `α` less twice the empty link. -/
theorem solidTorusX_two_zero :
    solidTorusX R A 2 0
      = SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ 2)
        - (2 : R) • SolidTorusSkein.mk R A 1 := by
  have h := solidTorusY_recurrence R A 2 0
  rw [show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, solidTorusY_one,
    solidTorusY_zero, zpow_zero, zpow_zero, Units.val_one, one_smul, one_add_one_eq_two] at h
  rw [solidTorusX, h, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
    ← solidTorusClass_apply, ← solidTorusClass_mul, ← pow_two, solidTorusClass_apply]

/-- The curves `(p, q)` and `(-p, -q)` are the same: `x_{-p,-q} = x_{p,q}`. -/
theorem solidTorusX_neg (p q : ℤ) : solidTorusX R A (-p) (-q) = solidTorusX R A p q := by
  rw [solidTorusX_eq_mk_threaded, solidTorusX_eq_mk_threaded, threaded_pair_neg]

/-- The action of the curves of the torus on the `x_{p,q}`, a product-to-sum formula:
`(m, n)_T · x_{p,q} = A^(mq - np) x_{m+p,n+q} + A^(-(mq - np)) x_{m-p,n-q}`. -/
theorem threaded_smul_solidTorusX (m n p q : ℤ) :
    threaded A detForm (m, n) • solidTorusX R A p q
      = ((A ^ (m * q - n * p) : Rˣ) : R) • solidTorusX R A (m + p) (n + q)
        + ((A ^ (-(m * q - n * p)) : Rˣ) : R) • solidTorusX R A (m - p) (n - q) := by
  rw [solidTorusX_eq_mk_threaded, solidTorusX_eq_mk_threaded, solidTorusX_eq_mk_threaded,
    ← solidTorusClass_apply, ← solidTorusClass_apply, ← solidTorusClass_apply,
    ← solidTorusClass_mul, threaded_pair_mul, map_add, map_smul, map_smul]

/-- Over a nontrivial ring `x_{1,0}`, the class of the curve that goes once around the solid
torus, is not a multiple of the empty link. -/
theorem solidTorusX_one_zero_ne_smul [Nontrivial R] (c : R) :
    solidTorusX R A 1 0 ≠ c • SolidTorusSkein.mk R A 1 := by
  rw [solidTorusX_eq_mk_threaded]
  exact solidTorusClass_longitude_ne_smul R A c

/-- The factor `(-A⁻³)^q` printed in the source for `y_{1,q}` is not the one of the definition:
over the rationals at `A = 2` the element `y_{1,1}` is not `-A⁻³ (1, 0)`. -/
theorem solidTorusY_one_one_ne_printed :
    solidTorusY ℚ (Units.mk0 2 two_ne_zero) 1 1
      ≠ (-((((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ) ^ 3)) •
        SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero)
          (threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0)) := by
  rw [solidTorusY_one, zpow_one]
  intro h
  have h2 := sub_eq_zero.mpr h
  rw [← sub_smul] at h2
  have hα : SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero)
      (threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0)) ≠ 0 := by
    have h3 := solidTorusClass_longitude_ne_smul ℚ (Units.mk0 2 two_ne_zero) 0
    rwa [zero_smul] at h3
  rcases smul_eq_zero.mp h2 with h4 | h4
  · simp at h4
    norm_num at h4
  · exact hα h4

end Skein
