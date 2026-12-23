import Canon.QHolonomic.LocalizedQWeylAlgebra
import Canon.QHolonomic.QWeylAlgebra
import Canon.Lemmas.QHolonomic.FractionRingSubst
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for the localized `q`-Weyl algebra

The defining relations, the rule `E i * a = σ_i(a) * E i` for every rational function `a`, where
`σ_i` substitutes `q * Q i` for `Q i`, the representation on the field of rational functions in
which a rational function acts by multiplication and `E i` by `σ_i`, and the consequences that
the field is a subring that is not central when `r ≥ 1`.  The `q`-Weyl algebra over `ℚ[q]` maps
to the localized one.
-/

namespace QHolonomic

namespace LocalizedQWeylAlgebraSanity

open LocalizedQWeylAlgebra

variable {r : ℕ}

/-! ### The defining relations -/

/-- The generators `E i` commute with each other. -/
theorem E_mul_E (i j : Fin r) : E i * E j = E j * E i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)))))).trans (map_mul _ _ _)

/-- The generator `E i` commutes with `q`. -/
theorem E_mul_q (i : Fin r) : E i * ofField (q r) = ofField (q r) * E i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))).trans (map_mul _ _ _)

/-- The generator `E i` passes `Q j` at the cost of the factor `q ^ δ i j`. -/
theorem E_mul_Q (i j : Fin r) :
    E i * ofField (Q j) = ofField (q r) ^ (if i = j then 1 else 0) * ofField (Q j) * E i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩))))))).trans
      (by simp only [map_mul, map_pow]; rfl)

/-- `E i * Q i = q * Q i * E i`. -/
theorem E_mul_Q_self (i : Fin r) : E i * ofField (Q i) = ofField (q r * Q i) * E i := by
  rw [E_mul_Q, if_pos rfl, pow_one, map_mul]

/-- `E i` commutes with `Q j` for `j ≠ i`. -/
theorem E_mul_Q_of_ne {i j : Fin r} (h : i ≠ j) : E i * ofField (Q j) = ofField (Q j) * E i := by
  rw [E_mul_Q, if_neg h, pow_zero, one_mul]

/-- In the algebra with one generator, `E * Q = q * Q * E`. -/
theorem E_mul_Q_one :
    E (0 : Fin 1) * ofField (Q 0) = ofField (q 1) * ofField (Q 0) * E 0 := by
  rw [E_mul_Q_self, map_mul]

/-- In the algebra with two generators, `E₀` commutes with `Q₁`. -/
theorem E_zero_mul_Q_one : E (0 : Fin 2) * ofField (Q 1) = ofField (Q 1) * E 0 :=
  E_mul_Q_of_ne (by decide)

/-- In the algebra with two generators, `E₀` commutes with `E₁`. -/
theorem E_zero_mul_E_one : E (0 : Fin 2) * E 1 = E 1 * E 0 :=
  E_mul_E 0 1

/-- In the algebra with one generator, `E` commutes with `q`. -/
theorem E_mul_q_one : E (0 : Fin 1) * ofField (q 1) = ofField (q 1) * E 0 :=
  E_mul_q 0

/-! ### The field of rational functions -/

/-- The indeterminate `q` is not zero. -/
theorem q_ne_zero (r : ℕ) : q r ≠ 0 :=
  MvPolynomial.algebraMap_fractionRing_X_ne_zero none

/-- The indeterminate `Q i` is not zero. -/
theorem Q_ne_zero (i : Fin r) : Q i ≠ 0 :=
  MvPolynomial.algebraMap_fractionRing_X_ne_zero (some i)

/-- The indeterminate `q` is not `1`. -/
theorem q_ne_one (r : ℕ) : q r ≠ 1 :=
  MvPolynomial.algebraMap_fractionRing_X_ne_one none

/-! ### The rule for passing a rational function, and the representation -/

/-- The endomorphism `σ_i` of the field of rational functions that substitutes `q * Q i` for
`Q i` and fixes `q` and the other `Q j`. -/
noncomputable def shift (i : Fin r) : RatField r →+* RatField r :=
  MvPolynomial.fractionRingScale (Pi.single i 1)

/-- `σ_i` fixes `q`. -/
theorem shift_q (i : Fin r) : shift i (q r) = q r :=
  MvPolynomial.fractionRingScale_none _

/-- `σ_i` multiplies `Q i` by `q` and fixes the other `Q j`. -/
theorem shift_Q (i j : Fin r) : shift i (Q j) = q r ^ (if i = j then 1 else 0) * Q j := by
  unfold shift Q
  rw [MvPolynomial.fractionRingScale_some, Pi.single_apply]
  simp only [eq_comm]
  rfl

/-- The endomorphisms `σ_i` commute with each other. -/
theorem shift_comm (i j : Fin r) (a : RatField r) : shift i (shift j a) = shift j (shift i a) := by
  unfold shift
  rw [MvPolynomial.fractionRingScale_fractionRingScale,
    MvPolynomial.fractionRingScale_fractionRingScale, add_comm]

/-- The representation of the localized `q`-Weyl algebra on the field of rational functions: a
rational function acts by multiplication and `E i` acts by `σ_i`. -/
noncomputable def toEnd : LocalizedQWeylAlgebra r →ₐ[ℚ] Module.End ℚ (RatField r) :=
  lift (Algebra.lmul ℚ (RatField r)).toRingHom (fun i => (shift i).toRatAlgHom.toLinearMap) (by
    rintro x y (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_one]
    · simp only [map_add, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      ext a
      exact shift_comm i j _
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
      ext a
      simp [shift_q]
    · simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
      ext a
      by_cases hij : i = j <;> simp [shift_Q, hij, mul_assoc])

/-- In the representation, a rational function acts by multiplication. -/
theorem toEnd_ofField (a x : RatField r) : toEnd (ofField a) x = a * x := by
  unfold toEnd
  rw [lift_ofField]
  rfl

/-- In the representation, `E i` acts by `σ_i`. -/
theorem toEnd_E (i : Fin r) (x : RatField r) : toEnd (E i) x = shift i x := by
  unfold toEnd
  rw [lift_E]
  rfl

/-- The field of rational functions is a subring of the localized `q`-Weyl algebra. -/
theorem ofField_injective (r : ℕ) :
    Function.Injective (ofField : RatField r → LocalizedQWeylAlgebra r) := fun a b h => by
  have h1 := congrArg (fun x => toEnd x 1) h
  simpa [toEnd_ofField] using h1

/-- The field of rational functions is not central when `r ≥ 1`: `E i` does not commute with
`Q i`. -/
theorem E_mul_Q_self_ne (i : Fin r) : E i * ofField (Q i) ≠ ofField (Q i) * E i := fun h => by
  have h1 := congrArg (fun x => toEnd x 1) h
  simp only [map_mul, Module.End.mul_apply, toEnd_ofField, toEnd_E, mul_one, map_one, shift_Q,
    if_true, pow_one] at h1
  have h2 : (q r - 1) * Q i = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact q_ne_one r (sub_eq_zero.1 h3)
  · exact Q_ne_zero i h3

/-- The generator `E i` is not a rational function. -/
theorem E_ne_ofField (i : Fin r) (a : RatField r) : E i ≠ ofField a := fun h =>
  E_mul_Q_self_ne i (by rw [h, ← map_mul, ← map_mul, mul_comm])

/-- The generator `E i` is not zero. -/
theorem E_ne_zero (i : Fin r) : E i ≠ 0 := fun h =>
  E_ne_ofField i 0 (h.trans (map_zero _).symm)

/-- A rational number, as a constant rational function, goes to the scalar of the algebra. -/
theorem ofField_algebraMap_C (c : ℚ) :
    ofField (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) (MvPolynomial.C c)) =
      algebraMap ℚ (LocalizedQWeylAlgebra r) c :=
  congrArg (fun f : ℚ →+* LocalizedQWeylAlgebra r => f c)
    (Subsingleton.elim ((ofField.comp (algebraMap (MvPolynomial (Option (Fin r)) ℚ)
      (RatField r))).comp MvPolynomial.C) (algebraMap ℚ (LocalizedQWeylAlgebra r)))

/-- The rule `E i * p = σ_i(p) * E i` for a polynomial `p` in `q` and the `Q j`. -/
theorem E_mul_ofField_algebraMap (i : Fin r) (p : MvPolynomial (Option (Fin r)) ℚ) :
    E i * ofField (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) p) =
      ofField (shift i (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) p)) * E i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : shift i (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r)
        (MvPolynomial.C c)) = algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r)
        (MvPolynomial.C c) := MvPolynomial.fractionRingScale_C _ c
    rw [h, ofField_algebraMap_C]
    exact (Algebra.commutes c (E i)).symm
  | add p p' hp hp' => simp only [map_add, mul_add, add_mul, hp, hp']
  | mul_X p x hp =>
    simp only [map_mul]
    rw [← mul_assoc, hp, mul_assoc, mul_assoc]
    congr 1
    rcases x with _ | j
    · exact (E_mul_q i).trans (by rw [show algebraMap (MvPolynomial (Option (Fin r)) ℚ)
        (RatField r) (MvPolynomial.X none) = q r from rfl, shift_q])
    · exact (E_mul_Q i j).trans (by rw [show algebraMap (MvPolynomial (Option (Fin r)) ℚ)
        (RatField r) (MvPolynomial.X (some j)) = Q j from rfl, shift_Q, map_mul, map_pow])

/-- The rule `E i * a = σ_i(a) * E i` for every rational function `a`: the generator `E i`
passes a rational function at the cost of the substitution of `q * Q i` for `Q i`. -/
theorem E_mul_ofField (i : Fin r) (a : RatField r) :
    E i * ofField a = ofField (shift i a) * E i := by
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin r)) ℚ) a
  have hs0 : algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have h1 : ofField (shift i (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) s)⁻¹) *
      E i = E i * ofField (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) s)⁻¹ := by
    have h2 : E i = E i * ofField (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) s) *
        ofField (algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) s)⁻¹ := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, mul_one]
    conv_lhs => rw [h2]
    rw [E_mul_ofField_algebraMap, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hs0, map_one, map_one, one_mul]
  rw [div_eq_mul_inv, map_mul, ← mul_assoc, E_mul_ofField_algebraMap, mul_assoc, ← h1,
    ← mul_assoc, ← map_mul, ← map_mul]

/-- The powers of `E i` shift `Q i` by the powers of `q`: `E i ^ n * Q i = q ^ n * Q i * E i ^ n`.
In the action on functions of `n`, where `E i` is the shift `n ↦ n + 1`, this is the action of
`Q i` by multiplication by `q ^ n`. -/
theorem E_pow_mul_Q_self (i : Fin r) (n : ℕ) :
    E i ^ n * ofField (Q i) = ofField (q r ^ n * Q i) * E i ^ n := by
  have hq : Commute (E i) (ofField (q r)) := E_mul_q i
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (hq.pow_left n).eq
    calc E i ^ (n + 1) * ofField (Q i) = E i ^ n * (E i * ofField (Q i)) := by
          rw [pow_succ, mul_assoc]
      _ = E i ^ n * (ofField (q r) * ofField (Q i) * E i) := by rw [E_mul_Q_self, map_mul]
      _ = E i ^ n * ofField (q r) * ofField (Q i) * E i := by simp only [mul_assoc]
      _ = ofField (q r) * (E i ^ n * ofField (Q i)) * E i := by rw [h1]; simp only [mul_assoc]
      _ = ofField (q r ^ (n + 1) * Q i) * E i ^ (n + 1) := by
          rw [ih, ← mul_assoc (ofField (q r)), ← map_mul, ← mul_assoc (q r), ← pow_succ',
            mul_assoc, ← pow_succ]

/-- The elements `1` and `E i` are linearly independent over the field of rational functions,
acting on the left: `a + b * E i = 0` forces `a = 0` and `b = 0`. -/
theorem eq_zero_of_ofField_add_ofField_mul_E (i : Fin r) (a b : RatField r)
    (h : ofField a + ofField b * E i = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (fun x => toEnd x 1) h
  have h2 := congrArg (fun x => toEnd x (Q i)) h
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, toEnd_ofField, toEnd_E,
    map_one, mul_one, map_zero, LinearMap.zero_apply, shift_Q, if_true, pow_one] at h1 h2
  have h3 : b * ((q r - 1) * Q i) = 0 := by
    have h4 : a = -b := eq_neg_of_add_eq_zero_left h1
    rw [h4] at h2
    rw [← h2]
    ring
  have hb : b = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd (sub_eq_zero.1 h6) (q_ne_one r)
      · exact absurd h6 (Q_ne_zero i)
  exact ⟨by rw [hb, add_zero] at h1; exact h1, hb⟩

/-- Every nonzero rational function is invertible in the localized `q`-Weyl algebra: the nonzero
polynomials in `q` and the `Q j` have been made invertible. -/
theorem isUnit_ofField {a : RatField r} (ha : a ≠ 0) : IsUnit (ofField a) :=
  (IsUnit.mk0 a ha).map ofField

/-- The localized `q`-Weyl algebra is not commutative. -/
theorem exists_mul_ne_mul : ∃ x y : LocalizedQWeylAlgebra 1, x * y ≠ y * x :=
  ⟨E 0, ofField (Q 0), E_mul_Q_self_ne 0⟩

/-- The localized `q`-Weyl algebra is generated as a ring by the rational numbers, the rational
functions and the `E i`: a property that holds for these and is preserved by sums and products
holds for every element. -/
theorem induction_on {C : LocalizedQWeylAlgebra r → Prop} (x : LocalizedQWeylAlgebra r)
    (scalar : ∀ c : ℚ, C (algebraMap ℚ (LocalizedQWeylAlgebra r) c))
    (field : ∀ a, C (ofField a)) (gen : ∀ i, C (E i))
    (add : ∀ x y, C x → C y → C (x + y)) (mul : ∀ x y, C x → C y → C (x * y)) : C x := by
  have hs : Function.Surjective (fun y : FreeAlgebra ℚ (RatField r ⊕ Fin r) =>
      (RingQuot.mkAlgHom ℚ (Rel r) y : LocalizedQWeylAlgebra r)) :=
    RingQuot.mkAlgHom_surjective ℚ (Rel r)
  obtain ⟨y, rfl⟩ := hs x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    have h : (RingQuot.mkAlgHom ℚ (Rel r) (algebraMap ℚ _ c) : LocalizedQWeylAlgebra r) =
        algebraMap ℚ (LocalizedQWeylAlgebra r) c := AlgHom.commutes _ c
    exact (congrArg C h).mpr (scalar c)
  | grade1 z =>
    rcases z with a | i
    · exact field a
    · exact gen i
  | add y y' hy hy' =>
    have h : (RingQuot.mkAlgHom ℚ (Rel r) (y + y') : LocalizedQWeylAlgebra r) =
        (RingQuot.mkAlgHom ℚ (Rel r) y : LocalizedQWeylAlgebra r) +
          (RingQuot.mkAlgHom ℚ (Rel r) y' : LocalizedQWeylAlgebra r) := map_add _ _ _
    exact (congrArg C h).mpr (add _ _ hy hy')
  | mul y y' hy hy' =>
    have h : (RingQuot.mkAlgHom ℚ (Rel r) (y * y') : LocalizedQWeylAlgebra r) =
        (RingQuot.mkAlgHom ℚ (Rel r) y : LocalizedQWeylAlgebra r) *
          (RingQuot.mkAlgHom ℚ (Rel r) y' : LocalizedQWeylAlgebra r) := map_mul _ _ _
    exact (congrArg C h).mpr (mul _ _ hy hy')

/-- A polynomial in `q` alone is central in the localized `q`-Weyl algebra. -/
theorem ofField_aeval_q_mul (p : Polynomial ℚ) (x : LocalizedQWeylAlgebra r) :
    ofField (Polynomial.aeval (q r) p) * x = x * ofField (Polynomial.aeval (q r) p) := by
  induction x using induction_on with
  | scalar c => exact (Algebra.commutes c (ofField (Polynomial.aeval (q r) p))).symm
  | field a =>
    exact ((map_mul ofField _ _).symm.trans (congrArg ofField (mul_comm _ _))).trans
      (map_mul ofField _ _)
  | gen i =>
    have h : shift i (Polynomial.aeval (q r) p) = Polynomial.aeval (q r) p := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, shift_q]
      congr 1
      exact Subsingleton.elim _ _
    exact ((E_mul_ofField i _).trans (by rw [h])).symm
  | add y y' hy hy' => rw [mul_add, add_mul, hy, hy']
  | mul y y' hy hy' => rw [← mul_assoc, hy, mul_assoc, hy', mul_assoc]

/-- The `q`-Weyl algebra over `ℚ[q]` maps to the localized `q`-Weyl algebra: there is a ring
homomorphism that sends the generators `Q i` and `E i` to `Q i` and `E i`, and a polynomial in
`q` to itself. -/
theorem exists_ringHom_qWeylAlgebra (r : ℕ) :
    ∃ φ : QWeylAlgebra (Polynomial ℚ) Polynomial.X (Fin r) →+* LocalizedQWeylAlgebra r,
      (∀ i, φ (QWeylAlgebra.Q Polynomial.X i) = ofField (Q i)) ∧
      (∀ i, φ (QWeylAlgebra.E Polynomial.X i) = E i) ∧
      ∀ p : Polynomial ℚ, φ (algebraMap (Polynomial ℚ) _ p) =
        ofField (Polynomial.aeval (q r) p) := by
  let _ : Algebra (Polynomial ℚ) (LocalizedQWeylAlgebra r) :=
    (ofField.comp (Polynomial.aeval (q r)).toRingHom).toAlgebra' fun p x =>
      ofField_aeval_q_mul p x
  have hsmul : ∀ (p : Polynomial ℚ) (x : LocalizedQWeylAlgebra r),
      p • x = ofField (Polynomial.aeval (q r) p) * x := fun p x => rfl
  refine ⟨(QWeylAlgebra.lift (q := (Polynomial.X : Polynomial ℚ))
    (Sum.elim (fun i => ofField (Q i)) E) ?_).toRingHom, fun i => ?_, fun i => ?_, fun p => ?_⟩
  · rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, hsmul,
        Polynomial.aeval_X]
      rw [E_mul_Q_self, map_mul, mul_assoc]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      exact (E_mul_Q_of_ne (Ne.symm hij)).symm
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      rw [← map_mul, ← map_mul, mul_comm]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      exact E_mul_E i j
  · exact QWeylAlgebra.lift_Q _ _ i
  · exact QWeylAlgebra.lift_E _ _ i
  · exact AlgHom.commutes _ p

end LocalizedQWeylAlgebraSanity

end QHolonomic
