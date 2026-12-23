import Canon.Lemmas.GaussSum.ChirpSumValue
import Canon.Lemmas.Links3.NumberTheory.ThetaInversion
import Canon.Published2.WeylOperator
import Canon.Published3.NumberTheory.WeilRepresentation

/-!
# Tests for the Weyl operators and the Weil representation
-/

namespace Published3

open Complex Real

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- Operators on the functions on `ℤ/M` are equal if they agree at the classes of integers. -/
theorem end_ext {A B : Module.End ℂ (ZMod M → ℂ)}
    (h : ∀ (f : ZMod M → ℂ) (t : ℤ), A f t = B f t) : A = B :=
  LinearMap.ext fun f => funext fun x => by
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    exact h f t

/-- The value of the Weyl operator at the class of an integer. -/
theorem weylOperator_apply_int (a b t : ℤ) (f : ZMod M → ℂ) :
    weylOperator M a b f t =
      cexp (π * I * a * b / M) * cexp (2 * π * I * (b * t) / M) * f ((t + a : ℤ) : ZMod M) := by
  have h := ZMod.stdAddChar_coe (N := M) (b * t)
  push_cast at h
  change _ * ZMod.stdAddChar _ * f _ = _
  rw [h]
  push_cast
  ring_nf

/-- **Weyl's relation.** -/
theorem weylOperator_mul (a b a' b' : ℤ) :
    weylOperator M a b * weylOperator M a' b' =
      cexp (π * I * (a * b' - a' * b) / M) • weylOperator M (a + a') (b + b') := by
  refine end_ext fun f t => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weylOperator_apply_int, weylOperator_apply_int, weylOperator_apply_int]
  simp only [← mul_assoc, ← Complex.exp_add]
  rw [add_assoc t]
  congr 2
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  push_cast
  field_simp
  ring

/-- The Weyl operator of `(0, 0)` is the identity. -/
theorem weylOperator_zero : weylOperator M 0 0 = 1 := by
  refine end_ext fun f t => ?_
  rw [weylOperator_apply_int]
  simp

/-- The Weyl operators of `(a, b)` and `(-a, -b)` are inverse to each other. -/
theorem weylOperator_neg_mul (a b : ℤ) :
    weylOperator M (-a) (-b) * weylOperator M a b = 1 := by
  rw [weylOperator_mul, neg_add_cancel, neg_add_cancel, weylOperator_zero]
  push_cast
  rw [show (-a * b - a * -b : ℂ) = 0 by ring]
  simp

/-- **Odd `M`.**  Up to the sign `(-1) ^ (a b)` the Weyl operator of the pair `(a, b)` is that of
the point `(b, -a)` of the phase space over `ℤ/M`, whose phase is taken with the half in this
ring. -/
theorem weylOperator_eq_neg_one_zpow_mul [Invertible (2 : ZMod M)] (a b : ℤ) (f : ZMod M → ℂ)
    (x : ZMod M) :
    weylOperator M a b f x = (-1) ^ (a * b) *
      Published2.weylOperator ZMod.stdAddChar (fun _ : Unit => (b : ZMod M)) (fun _ => -a)
        (fun y => f (y ())) fun _ => x := by
  obtain ⟨k, hk⟩ := Nat.coprime_two_left.1 <| (ZMod.isUnit_iff_coprime 2 M).1 <| by
    exact_mod_cast isUnit_of_invertible (2 : ZMod M)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have h2 : ⅟(2 : ZMod M) = (k + 1 : ℤ) := by
    refine invOf_eq_right_inv ?_
    have h0 : ((2 * k + 1 : ℕ) : ZMod M) = 0 := by rw [← hk]; exact ZMod.natCast_self M
    push_cast at h0 ⊢
    linear_combination h0
  have h3 : ZMod.stdAddChar (⅟(2 : ZMod M) * (a * b : ZMod M)) =
      (-1) ^ (a * b) * cexp (π * I * a * b / M) := by
    have h := ZMod.stdAddChar_coe (N := M) ((k + 1) * (a * b))
    have hk' : (M : ℂ) = 2 * k + 1 := by exact_mod_cast hk
    push_cast at h h2
    rw [h2, h, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    rw [hk']
    ring
  have h4 : (-1 : ℂ) ^ (a * b) * (-1) ^ (a * b) = 1 := by
    rw [← mul_zpow]
    simp
  have h5 : (fun _ : Unit => (b : ZMod M)) ⬝ᵥ (fun _ => x) - ⅟(2 : ZMod M) *
      ((fun _ : Unit => (b : ZMod M)) ⬝ᵥ fun _ => -(a : ZMod M)) =
      b * x + ⅟(2 : ZMod M) * (a * b : ZMod M) := by
    simp [dotProduct]
    ring
  change cexp (π * I * a * b / M) * ZMod.stdAddChar ((b : ZMod M) * x) * f (x + a) =
    _ * (ZMod.stdAddChar (_ - _) * f (x - -a))
  rw [h5, AddChar.map_add_eq_mul, h3, sub_neg_eq_add]
  linear_combination -cexp (π * I * a * b / M) * ZMod.stdAddChar ((b : ZMod M) * x) * f (x + a) * h4

/-- For even `M` the translation multiplies the value at the class of the integer `t` by
`exp (-π i n t² / M)`. -/
theorem weilTranslation_apply_int (hM : Even M) (n t : ℤ) (f : ZMod M → ℂ) :
    weilTranslation M n f t = cexp (-(π * I * n * t ^ 2 / M)) * f t := by
  obtain ⟨m, hm⟩ := hM
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hv : (((t : ZMod M).val : ℤ) : ℂ) = ((t % M : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ht : (t : ℂ) = ((t % M : ℤ) : ℂ) + M * ((t / M : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv t M).symm
  have hm' : (M : ℂ) = m + m := by exact_mod_cast hm
  change cexp (-(π * I * n * ((t : ZMod M).val : ℂ) ^ 2 / M)) * f t = _
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2
    ⟨n * (t / M) * ((t % M) + m * (t / M)), ?_⟩
  rw [Int.cast_natCast] at hv
  rw [hv, ht]
  push_cast
  field_simp
  rw [hm']
  ring

/-- The translations add. -/
theorem weilTranslation_mul (m n : ℤ) :
    weilTranslation M m * weilTranslation M n = weilTranslation M (m + n) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change cexp _ * (cexp _ * f x) = cexp _ * f x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The translation permutes the Weyl operators. -/
theorem weilTranslation_mul_weylOperator (hM : Even M) (n a b : ℤ) :
    weilTranslation M n * weylOperator M a b =
      weylOperator M a (b + n * a) * weilTranslation M n := by
  refine end_ext fun f t => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, weilTranslation_apply_int hM,
    weylOperator_apply_int, weylOperator_apply_int, weilTranslation_apply_int hM]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  push_cast
  field_simp
  ring

/-- The value of the inversion. -/
theorem weilInversion_apply (f : ZMod M → ℂ) (x : ZMod M) :
    weilInversion M f x =
      cexp (π * I / 4) / (√M : ℝ) * ∑ y, ZMod.stdAddChar (x * y) * f y := rfl

/-- The value of the Weyl operator. -/
theorem weylOperator_apply (a b : ℤ) (f : ZMod M → ℂ) (x : ZMod M) :
    weylOperator M a b f x =
      cexp (π * I * a * b / M) * ZMod.stdAddChar ((b : ZMod M) * x) * f (x + (a : ZMod M)) := rfl

/-- The inversion permutes the Weyl operators. -/
theorem weilInversion_mul_weylOperator (a b : ℤ) :
    weilInversion M * weylOperator M a b = weylOperator M b (-a) * weilInversion M := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hψ : cexp (π * I * b * (-a : ℤ) / M) =
      cexp (π * I * a * b / M) * ZMod.stdAddChar (-(a * b) : ZMod M) := by
    have h := ZMod.stdAddChar_coe (N := M) (-(a * b))
    push_cast at h
    rw [h, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : ∑ y, ZMod.stdAddChar (x * y) * weylOperator M a b f y =
      cexp (π * I * a * b / M) * ZMod.stdAddChar (-(a * b) : ZMod M) *
        ZMod.stdAddChar (((-a : ℤ) : ZMod M) * x) *
          ∑ y, ZMod.stdAddChar ((x + (b : ZMod M)) * y) * f y := by
    rw [← Equiv.sum_comp (Equiv.addRight (a : ZMod M))
      fun y => ZMod.stdAddChar ((x + (b : ZMod M)) * y) * f y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : ZMod.stdAddChar (x * y) * ZMod.stdAddChar ((b : ZMod M) * y) =
        ZMod.stdAddChar (-(a * b) : ZMod M) * ZMod.stdAddChar (((-a : ℤ) : ZMod M) * x) *
          ZMod.stdAddChar ((x + (b : ZMod M)) * (y + (a : ZMod M))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    rw [weylOperator_apply, Equiv.coe_addRight]
    generalize cexp (π * I * a * b / M) = E
    linear_combination E * f (y + (a : ZMod M)) * h
  rw [Module.End.mul_apply, Module.End.mul_apply, weilInversion_apply, weylOperator_apply,
    weilInversion_apply, hψ, key]
  ring

/-- The square of the phase of the inversion. -/
theorem phase_mul_phase :
    cexp (π * I / 4) / (√M : ℝ) * (cexp (π * I / 4) / (√M : ℝ)) * M = I := by
  have hM : ((√M : ℝ) : ℂ) * (√M : ℝ) = M := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M), Complex.ofReal_natCast]
  have hM0 : ((√M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos M)))
  have hI : cexp (π * I / 4) * cexp (π * I / 4) = I := by
    rw [← Complex.exp_add, show (π * I / 4 + π * I / 4 : ℂ) = π / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [← hM]
  field_simp
  rw [pow_two, hI]

/-- The inversion in terms of Mathlib's discrete Fourier transform. -/
theorem weilInversion_eq_dft (f : ZMod M → ℂ) (x : ZMod M) :
    weilInversion M f x = cexp (π * I / 4) / (√M : ℝ) * ZMod.dft f (-x) := by
  rw [ZMod.dft_apply, weilInversion_apply]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_neg, neg_neg, mul_comm z, smul_eq_mul]

/-- The square of the inversion is `i` times the reflection `x ↦ -x`. -/
theorem weilInversion_weilInversion (f : ZMod M → ℂ) (x : ZMod M) :
    weilInversion M (weilInversion M f) x = I * f (-x) := by
  have h : weilInversion M f =
      (cexp (π * I / 4) / (√M : ℝ)) • ZMod.dft fun y => f (-y) := by
    rw [ZMod.dft_comp_neg]
    exact funext (weilInversion_eq_dft f)
  have hc := phase_mul_phase (M := M)
  rw [weilInversion_eq_dft, h, map_smul, ZMod.dft_dft]
  simp only [Pi.smul_apply, smul_eq_mul, neg_neg]
  linear_combination f (-x) * hc

/-- The translation is the multiplication by its value at the constant function. -/
theorem weilTranslation_eq_mul (n : ℤ) (f : ZMod M → ℂ) (x : ZMod M) :
    weilTranslation M n f x = weilTranslation M n 1 x * f x := by
  change cexp _ * f x = cexp _ * 1 * f x
  rw [mul_one]

/-- The Fourier transform of the phase of the translation, for even `M`. -/
theorem sum_stdAddChar_mul_phase (hM : Even M) (w : ZMod M) :
    ∑ y, ZMod.stdAddChar (y * w) * weilTranslation M 1 1 y =
      (√M : ℝ) * cexp (-(π * I / 4)) * weilTranslation M (-1) 1 w := by
  have h : ∀ y, ZMod.stdAddChar (y * w) * weilTranslation M 1 1 y =
      weilTranslation M 1 1 (y - w) * weilTranslation M (-1) 1 w := fun y => by
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective w
    have h1 := ZMod.stdAddChar_coe (N := M) (s * t)
    push_cast at h1
    rw [h1, ← Int.cast_sub, weilTranslation_apply_int hM, weilTranslation_apply_int hM,
      weilTranslation_apply_int hM, Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one, mul_one,
      mul_one, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∑ y, weilTranslation M 1 1 (y - w) = ∑ y, weilTranslation M 1 1 y :=
    Equiv.sum_comp (Equiv.subRight w) fun y => weilTranslation M 1 1 y
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.sum_mul, hsum,
    ← GaussSum.chirpSum_eq_sqrt_mul hM (NeZero.pos M), GaussSum.chirpSum]
  congr 1
  refine Finset.sum_bij (fun y _ => y.val) (fun y _ => Finset.mem_range.2 y.val_lt)
    (fun y _ z _ h => ZMod.val_injective M h)
    (fun t ht => ⟨t, Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 ht)⟩) fun y _ => ?_
  change cexp _ * 1 = cexp _
  rw [mul_one]
  push_cast
  ring_nf

/-- **The relation of the modular group.**  The inversion `S` and the translation `T` satisfy
`S T S = T⁻¹ S T⁻¹`, for even `M`. -/
theorem weilInversion_mul_weilTranslation_mul_weilInversion (hM : Even M) :
    weilInversion M * weilTranslation M 1 * weilInversion M =
      weilTranslation M (-1) * weilInversion M * weilTranslation M (-1) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hM0 : ((√M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos M)))
  have h : ∀ z, weilTranslation M (-1) 1 (x + z) =
      weilTranslation M (-1) 1 x * ZMod.stdAddChar (x * z) * weilTranslation M (-1) 1 z :=
    fun z => by
      obtain ⟨s, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
      have h1 := ZMod.stdAddChar_coe (N := M) (s * t)
      push_cast at h1
      rw [h1, ← Int.cast_add, weilTranslation_apply_int hM, weilTranslation_apply_int hM,
        weilTranslation_apply_int hM, Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one, mul_one,
        mul_one, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have key : ∑ y, ZMod.stdAddChar (x * y) * (weilTranslation M 1 1 y *
      ∑ z, ZMod.stdAddChar (y * z) * f z) =
        (√M : ℝ) * cexp (-(π * I / 4)) * (weilTranslation M (-1) 1 x *
          ∑ z, ZMod.stdAddChar (x * z) * (weilTranslation M (-1) 1 z * f z)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h2 := sum_stdAddChar_mul_phase hM (x + z)
    rw [h] at h2
    calc ∑ y, ZMod.stdAddChar (x * y) * (weilTranslation M 1 1 y *
          (ZMod.stdAddChar (y * z) * f z))
        = (∑ y, ZMod.stdAddChar (y * (x + z)) * weilTranslation M 1 1 y) * f z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_add, AddChar.map_add_eq_mul, mul_comm y x]
          ring
      _ = _ := by rw [h2]; ring
  have hc : cexp (π * I / 4) / (√M : ℝ) * ((√M : ℝ) * cexp (-(π * I / 4))) = 1 := by
    rw [div_mul_eq_mul_div, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      mul_one, div_self hM0]
  have e1 : (weilInversion M * weilTranslation M 1 * weilInversion M) f x =
      cexp (π * I / 4) / (√M : ℝ) * (cexp (π * I / 4) / (√M : ℝ)) *
        ∑ y, ZMod.stdAddChar (x * y) * (weilTranslation M 1 1 y *
          ∑ z, ZMod.stdAddChar (y * z) * f z) := by
    rw [Module.End.mul_apply, Module.End.mul_apply, weilInversion_apply, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [weilTranslation_eq_mul, weilInversion_apply]
    ring
  have e2 : (weilTranslation M (-1) * weilInversion M * weilTranslation M (-1)) f x =
      cexp (π * I / 4) / (√M : ℝ) * (weilTranslation M (-1) 1 x *
        ∑ z, ZMod.stdAddChar (x * z) * (weilTranslation M (-1) 1 z * f z)) := by
    rw [Module.End.mul_apply, Module.End.mul_apply, weilTranslation_eq_mul, weilInversion_apply]
    simp only [weilTranslation_eq_mul (-1) f]
    ring
  rw [e1, e2, key]
  linear_combination cexp (π * I / 4) / (√M : ℝ) * (weilTranslation M (-1) 1 x *
    ∑ z, ZMod.stdAddChar (x * z) * (weilTranslation M (-1) 1 z * f z)) * hc

/-- **Theta series.**  The theta series with the coefficients `T f`, for the operator `T` of
`τ ↦ τ + n` and even `M`, has at `τ + n` the value of the theta series with the coefficients `f` at
`τ`. -/
theorem tsum_weilTranslation (hM : Even M) (n : ℤ) (f : ZMod M → ℂ) (τ : ℂ) :
    ∑' k : ℤ, weilTranslation M n f k * cexp (π * I * k ^ 2 * (τ + n) / M) =
      ∑' k : ℤ, f k * cexp (π * I * k ^ 2 * τ / M) := by
  refine tsum_congr fun k => ?_
  rw [weilTranslation_apply_int hM, mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Theta series.**  The theta series with the coefficients `S f`, for the operator `S` of `τ ↦ -1
/ τ`, has at `-1 / τ` the value `√τ` times that of the theta series with the coefficients `f` at
`τ`. -/
theorem tsum_weilInversion (f : ZMod M → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' k : ℤ, weilInversion M f k * cexp (π * I * k ^ 2 * (-1 / τ) / M) =
      τ ^ (1 / 2 : ℂ) * ∑' k : ℤ, f k * cexp (π * I * k ^ 2 * τ / M) :=
  Links.ThetaInversion.tsum_inversion f hτ

/-- For `M = 2` the Weyl operator of `(1, 1)` is up to the sign the second Pauli matrix: its value
at `0` is `i f 1`. -/
theorem weylOperator_two (f : ZMod 2 → ℂ) : weylOperator 2 1 1 f 0 = I * f 1 := by
  have h := weylOperator_apply_int (M := 2) 1 1 0 f
  have hI : cexp (π * I / 2) = I := by
    rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
  simpa [hI] using h

/-- For `M = 2` the translation multiplies the value at `1` by `-i`. -/
theorem weilTranslation_two (f : ZMod 2 → ℂ) : weilTranslation 2 1 f 1 = -I * f 1 := by
  have h := weilTranslation_apply_int (M := 2) even_two 1 1 f
  have hI : cexp (-(π * I / 2)) = -I := by
    rw [Complex.exp_neg, mul_div_right_comm, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  simpa [hI] using h

/-- For `M = 4` the translation changes the sign of the value at `2`. -/
theorem weilTranslation_four (f : ZMod 4 → ℂ) : weilTranslation 4 1 f 2 = -f 2 := by
  have h := weilTranslation_apply_int (M := 4) ⟨2, rfl⟩ 1 2 f
  have hI : cexp (-(π * I * 1 * 2 ^ 2 / 4)) = -1 := by
    rw [show (-(π * I * 1 * 2 ^ 2 / 4) : ℂ) = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  push_cast at h
  rw [h, hI, neg_one_mul]

/-- For `M = 4` the inversion of the function that is `1` at `1` and `0` elsewhere has at `1` the
value `exp (π i / 4) i / 2`. -/
theorem weilInversion_four :
    weilInversion 4 (Pi.single 1 1) 1 = cexp (π * I / 4) * I / 2 := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  have hI : cexp (2 * π * I / 4) = I := by
    rw [show (2 * π * I / 4 : ℂ) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [weilInversion_apply, Finset.sum_eq_single 1 (fun y _ hy => by simp [hy]) (by simp)]
  push_cast at h ⊢
  simp only [mul_one] at h ⊢
  rw [h, hI, Pi.single_eq_same, h4]
  push_cast
  ring

end Published3
