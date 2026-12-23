import Canon.Skein.NonSemisimple.UnrolledModule


open Complex

namespace QuantumSl2

theorem oddQPow_add (N : ℕ) (k : ℤ) (x y : ℂ) :
    oddQPow N k (x + y) = oddQPow N k x * oddQPow N k y := by
  simp only [oddQPow]; rw [← exp_add]; congr 1; ring

theorem oddQPow_neg (N : ℕ) (k : ℤ) (x : ℂ) : oddQPow N k (-x) = (oddQPow N k x)⁻¹ := by
  simp only [oddQPow]; rw [← exp_neg]; congr 1; ring

theorem oddQPow_sub (N : ℕ) (k : ℤ) (x y : ℂ) :
    oddQPow N k (x - y) = oddQPow N k x * (oddQPow N k y)⁻¹ := by
  rw [sub_eq_add_neg, oddQPow_add, oddQPow_neg]

theorem oddQPow_ne_zero (N : ℕ) (k : ℤ) (x : ℂ) : oddQPow N k x ≠ 0 := exp_ne_zero _

theorem oddQPow_natCast (N : ℕ) (k : ℤ) (m : ℕ) : oddQPow N k m = oddQPow N k 1 ^ m := by
  simp only [oddQPow]; rw [← exp_nat_mul]; congr 1; ring

theorem oddQPow_two_mul (N : ℕ) (k : ℤ) (x : ℂ) : oddQPow N k (2 * x) = oddQPow N k x ^ 2 := by
  rw [two_mul, oddQPow_add, sq]

theorem oddQPow_natCast_self (N : ℕ) (k : ℤ) : oddQPow N k N = 1 := by
  rcases eq_or_ne (N : ℂ) 0 with hr | hr
  · simp only [oddQPow, hr, div_zero, exp_zero]
  · have e1 : 2 * (Real.pi : ℂ) * I * k * N / N = k * (2 * Real.pi * I) := by
      rw [div_eq_iff hr]; ring
    rw [oddQPow, e1, exp_int_mul_two_pi_mul_I]

theorem oddQPow_div_intCast (N : ℕ) {k : ℤ} (hk : k ≠ 0) (α : ℂ) :
    oddQPow N k (α / k) = exp (2 * Real.pi * I * α / N) := by
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [oddQPow]; congr 1; field_simp

theorem oddQ_val (N : ℕ) (k : ℤ) : ((oddQ N k : ℂˣ) : ℂ) = oddQPow N k 1 := rfl

theorem ne_zero_of_oddQPow_sub_inv_ne_zero {N : ℕ} {k : ℤ}
    (h : oddQPow N k 1 - (oddQPow N k 1)⁻¹ ≠ 0) : k ≠ 0 := by
  rintro rfl
  apply h
  simp [oddQPow]

theorem oddECoeff_succ_sub (N : ℕ) (k : ℤ) (μ : ℂ) (m : ℕ) :
    oddECoeff N k μ (m + 1) - oddECoeff N k μ m =
      (oddQPow N k (μ - 2 * m) - oddQPow N k (-(μ - 2 * m))) /
        (oddQPow N k 1 - oddQPow N k (-1)) := by
  have hne := oddQPow_ne_zero N k
  rcases eq_or_ne (oddQPow N k 1 - oddQPow N k (-1)) 0 with hD | hD
  · simp only [oddECoeff, hD, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, sub_self]
  · rw [oddECoeff, oddECoeff, ← sub_div, div_eq_div_iff (pow_ne_zero 2 hD) hD]
    simp only [oddQPow_neg, oddQPow_add, oddQPow_sub, oddQPow_natCast, oddQPow_two_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem oddECoeff_eq_neg_printed (N : ℕ) (k : ℤ) (α : ℂ) (i : ℕ) :
    oddECoeff N k (α / k + N - 1) i =
      -((((oddQ N k : ℂˣ) : ℂ) ^ i - (((oddQ N k : ℂˣ) : ℂ) ^ i)⁻¹) /
          (((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) *
        ((((oddQ N k : ℂˣ) : ℂ) ^ i * exp (-(2 * Real.pi * I * α / N)) -
            (((oddQ N k : ℂˣ) : ℂ) ^ i)⁻¹ * exp (2 * Real.pi * I * α / N)) /
          (((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹))) := by
  rw [oddQ_val]
  have hQ := oddQPow_ne_zero N k 1
  have he : exp (2 * Real.pi * I * α / N) ≠ 0 := exp_ne_zero _
  rcases eq_or_ne (oddQPow N k 1 - (oddQPow N k 1)⁻¹) 0 with hD | hD
  · have hD' : oddQPow N k 1 - oddQPow N k (-1) = 0 := by rw [oddQPow_neg]; exact hD
    simp [oddECoeff, hD', hD]
  · have hk := ne_zero_of_oddQPow_sub_inv_ne_zero hD
    have h1 : oddQPow N k (α / k + N - 1 - i + 1) =
        exp (2 * Real.pi * I * α / N) * (oddQPow N k 1 ^ i)⁻¹ := by
      rw [show α / (k : ℂ) + N - 1 - i + 1 = α / k + N + -(i : ℂ) by ring, oddQPow_add,
        oddQPow_add, oddQPow_div_intCast N hk, oddQPow_natCast_self, oddQPow_neg,
        oddQPow_natCast, mul_one]
    have h2 : oddQPow N k (-(α / k + N - 1 - i + 1)) =
        (exp (2 * Real.pi * I * α / N))⁻¹ * oddQPow N k 1 ^ i := by
      rw [oddQPow_neg, h1, mul_inv, inv_inv]
    rw [oddECoeff, h2, h1, oddQPow_neg, oddQPow_neg, oddQPow_natCast, exp_neg]
    have hD2 : oddQPow N k 1 ^ 2 - 1 ≠ 0 := by
      intro h
      apply hD
      field_simp
      linear_combination h
    field_simp
    ring

theorem oddTypicalAction_eF (N : ℕ) (k : ℤ) (μ : ℂ) :
    oddTypicalAction N k μ .E * oddTypicalAction N k μ .F -
        oddTypicalAction N k μ .F * oddTypicalAction N k μ .E =
      (((oddQ N k : ℂˣ) : ℂ) - (((oddQ N k)⁻¹ : ℂˣ) : ℂ))⁻¹ •
        (oddTypicalAction N k μ .K - oddTypicalAction N k μ .Kinv) := by
  have e := congrArg (oddTypicalRep N k μ)
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.eF (k := ℂ) (q := oddQ N k) (r := N)))
  simpa only [oddTypicalRep, RingQuot.liftAlgHom_mkAlgHom_apply, map_sub, map_mul, map_smul,
    FreeAlgebra.lift_ι_apply] using e

theorem oddTypicalRep_casimir (N : ℕ) (k : ℤ) (μ : ℂ) :
    oddTypicalRep N k μ
        ((Restricted.gen .E : Restricted ℂ (oddQ N k) N) * Restricted.gen .F +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)⁻¹) •
            (Restricted.gen .K : Restricted ℂ (oddQ N k) N) +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)) •
            (Restricted.gen .Kinv : Restricted ℂ (oddQ N k) N)) =
      ((oddQPow N k (μ + 1) + oddQPow N k (-(μ + 1))) /
          ((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)) •
        (1 : Module.End ℂ (Fin N → ℂ)) := by
  have hgen : ∀ g, oddTypicalRep N k μ (Restricted.gen g) = oddTypicalAction N k μ g :=
    fun g => by
      simp only [oddTypicalRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
  have hcn : oddECoeff N k μ N = 0 := by
    have h := oddQPow_natCast_self N k
    simp only [oddECoeff, oddQPow_neg, h, inv_one, sub_self, zero_mul, zero_div]
  have hEF : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .E
      (oddTypicalAction N k μ .F v) i = oddECoeff N k μ (i + 1) * v i := by
    intro v i
    change (if h : (i : ℕ) + 1 < N then oddECoeff N k μ (i + 1) *
      oddTypicalAction N k μ .F v ⟨i + 1, h⟩ else 0) = _
    split_ifs with h
    · change oddECoeff N k μ (i + 1) * (if h' : (i : ℕ) + 1 = 0 then 0
        else v ⟨(i : ℕ) + 1 - 1, _⟩) = _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, add_tsub_cancel_right,
        Fin.eta]
    · rw [show (i : ℕ) + 1 = N by have := i.isLt; omega, hcn, zero_mul]
  have hK : ∀ (v : Fin N → ℂ) (i : Fin N),
      oddTypicalAction N k μ .K v i = oddQPow N k (μ - 2 * ((i : ℕ) : ℂ)) * v i := fun _ _ => rfl
  have hKi : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .Kinv v i =
      oddQPow N k (-(μ - 2 * ((i : ℕ) : ℂ))) * v i := fun _ _ => rfl
  simp only [map_add, map_mul, map_smul, hgen, oddQ_val]
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Module.End.one_apply, hEF, hK, hKi]
  have hQ : oddQPow N k 1 ≠ 0 := oddQPow_ne_zero N k 1
  have hP : oddQPow N k μ ≠ 0 := oddQPow_ne_zero N k μ
  rcases eq_or_ne (oddQPow N k 1 - (oddQPow N k 1)⁻¹) 0 with hD | hD
  · have hD' : oddQPow N k 1 - oddQPow N k (-1) = 0 := by rw [oddQPow_neg]; exact hD
    simp [oddECoeff, hD', hD]
  · have hD2 : oddQPow N k 1 ^ 2 - 1 ≠ 0 := by
      intro h
      apply hD
      field_simp
      linear_combination h
    rw [oddECoeff]
    simp only [oddQPow_neg, oddQPow_add, oddQPow_sub, oddQPow_natCast, oddQPow_two_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem oddTypicalRep_casimir_typical (N : ℕ) (k : ℤ) (α : ℂ) :
    oddTypicalRep N k (α / k + N - 1)
        ((Restricted.gen .E : Restricted ℂ (oddQ N k) N) * Restricted.gen .F +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)⁻¹) •
            (Restricted.gen .K : Restricted ℂ (oddQ N k) N) +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)) •
            (Restricted.gen .Kinv : Restricted ℂ (oddQ N k) N)) =
      ((exp (2 * Real.pi * I * α / N) + exp (-(2 * Real.pi * I * α / N))) /
          ((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)) •
        (1 : Module.End ℂ (Fin N → ℂ)) := by
  rw [oddTypicalRep_casimir, oddQ_val]
  rcases eq_or_ne (oddQPow N k 1 - (oddQPow N k 1)⁻¹) 0 with hD | hD
  · simp [hD]
  · have hk := ne_zero_of_oddQPow_sub_inv_ne_zero hD
    rw [oddQPow_neg, show α / (k : ℂ) + N - 1 + 1 = α / k + N by ring, oddQPow_add,
      oddQPow_div_intCast N hk, oddQPow_natCast_self, mul_one, exp_neg]

namespace OddWeightModule

theorem typical_casimir_due (N : ℕ) (k : ℤ) (α : ℂ) :
    (typical N k α).ρ
        ((Restricted.gen .E : Restricted ℂ (oddQ N k) N) * Restricted.gen .F +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)⁻¹) •
            (Restricted.gen .K : Restricted ℂ (oddQ N k) N) +
          (((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)⁻¹ * ((oddQ N k : ℂˣ) : ℂ)) •
            (Restricted.gen .Kinv : Restricted ℂ (oddQ N k) N)) =
      ((exp (2 * Real.pi * I * α / N) + exp (-(2 * Real.pi * I * α / N))) /
          ((((oddQ N k : ℂˣ) : ℂ) - ((oddQ N k : ℂˣ) : ℂ)⁻¹) ^ 2)) •
        (1 : Module.End ℂ (typical N k α)) :=
  oddTypicalRep_casimir_typical N k α

end OddWeightModule

end QuantumSl2
