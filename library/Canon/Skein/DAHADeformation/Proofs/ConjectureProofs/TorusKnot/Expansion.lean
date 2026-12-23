/-
Sequences which are Laurent polynomials in `w ^ (2 n)` up to super-exponentially small errors.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Expansions at large colours

A sequence is negligible if it decays faster than every geometric sequence. For `0 < ‖w‖ < 1` a
sequence has the expansion `H` if for each parity of `n` it differs from the Laurent polynomial
`H` of that parity at `w ^ (2 n)` by a negligible sequence. The expansion is unique, so an
identity between sequences passes to the expansions and can be evaluated where one side vanishes.

## Main definitions

* `ConjectureProofs.DAHA.IsNegligible`, `ConjectureProofs.DAHA.IsLaurentFunction`,
  `ConjectureProofs.DAHA.HasExpansion`.

## Main results

* `ConjectureProofs.DAHA.IsLaurentFunction.eq_zero_of_isNegligible`: uniqueness.
* `ConjectureProofs.DAHA.apply_eq_of_hasExpansion`: the consequence of the equation of `T₀`.
-/

open Filter Topology LaurentPolynomial

noncomputable section

namespace ConjectureProofs.DAHA

/-- The sequence `f` decays faster than every geometric sequence. -/
def IsNegligible (f : ℕ → ℂ) : Prop :=
  ∀ b : ℂ, Tendsto (fun n => f n * b ^ n) atTop (𝓝 0)

namespace IsNegligible

variable {f g : ℕ → ℂ}

/-- Zero is negligible. -/
theorem zero : IsNegligible 0 := fun b => by simp

/-- A sequence eventually equal to a negligible one is negligible. -/
theorem congr (hf : IsNegligible f) (h : ∀ᶠ n in atTop, f n = g n) : IsNegligible g := fun b =>
  (hf b).congr' (h.mono fun n hn => congrArg (· * b ^ n) hn)

/-- Sums of negligible sequences are negligible. -/
theorem add (hf : IsNegligible f) (hg : IsNegligible g) : IsNegligible (f + g) := fun b => by
  simpa [add_mul] using (hf b).add (hg b)

/-- A negligible sequence times a constant and a geometric sequence is negligible. -/
theorem mul_pow (hf : IsNegligible f) (c a : ℂ) :
    IsNegligible fun n => c * a ^ n * f n := fun b => by
  simpa [mul_assoc, mul_left_comm, mul_comm, ← _root_.mul_pow] using (hf (a * b)).const_mul c

/-- The negative of a negligible sequence is negligible. -/
theorem neg (hf : IsNegligible f) : IsNegligible (-f) := fun b => by simpa using (hf b).neg

/-- Differences of negligible sequences are negligible. -/
theorem sub (hf : IsNegligible f) (hg : IsNegligible g) : IsNegligible (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The shifts of a negligible sequence are negligible. -/
theorem comp_add_one (hf : IsNegligible f) : IsNegligible fun n => f (n + 1) := fun b => by
  rcases eq_or_ne b 0 with rfl | hb
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    simp [zero_pow hn.ne']
  · have h := ((tendsto_add_atTop_iff_nat 1).2 (hf b)).mul_const b⁻¹
    rw [zero_mul] at h
    refine h.congr fun n => ?_
    rw [pow_succ]
    field_simp

/-- The backward shift of a negligible sequence is negligible. -/
theorem comp_sub_one (hf : IsNegligible f) : IsNegligible fun n => f (n - 1) := fun b => by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [pow_succ, mul_assoc] using (hf b).mul_const b

end IsNegligible

/-- The function `g` on the nonzero complex numbers is a Laurent polynomial. -/
def IsLaurentFunction (g : ℂˣ → ℂ) : Prop :=
  ∃ P : ℂ[T;T⁻¹], ∀ z, g z = eval₂ (RingHom.id ℂ) z P

namespace IsLaurentFunction

variable {g h : ℂˣ → ℂ}

/-- Constants are Laurent polynomials. -/
theorem const (c : ℂ) : IsLaurentFunction fun _ => c :=
  ⟨C c, fun z => by simp⟩

/-- Powers of the variable are Laurent polynomials. -/
theorem zpow (k : ℤ) : IsLaurentFunction fun z => ((z ^ k : ℂˣ) : ℂ) :=
  ⟨T k, fun z => by simp⟩

/-- Sums of Laurent polynomials are Laurent polynomials. -/
theorem add (hg : IsLaurentFunction g) (hh : IsLaurentFunction h) :
    IsLaurentFunction fun z => g z + h z :=
  let ⟨P, hP⟩ := hg
  let ⟨Q, hQ⟩ := hh
  ⟨P + Q, fun z => by simp only [hP, hQ, map_add]⟩

/-- Products of Laurent polynomials are Laurent polynomials. -/
theorem mul (hg : IsLaurentFunction g) (hh : IsLaurentFunction h) :
    IsLaurentFunction fun z => g z * h z :=
  let ⟨P, hP⟩ := hg
  let ⟨Q, hQ⟩ := hh
  ⟨P * Q, fun z => by simp only [hP, hQ, map_mul]⟩

/-- Differences of Laurent polynomials are Laurent polynomials. -/
theorem sub (hg : IsLaurentFunction g) (hh : IsLaurentFunction h) :
    IsLaurentFunction fun z => g z - h z :=
  let ⟨P, hP⟩ := hg
  let ⟨Q, hQ⟩ := hh
  ⟨P - Q, fun z => by simp only [hP, hQ, map_sub]⟩

/-- A Laurent polynomial in a multiple of the variable is one. -/
theorem comp_mul (hg : IsLaurentFunction g) (c : ℂˣ) : IsLaurentFunction fun z => g (c * z) := by
  obtain ⟨P, hP⟩ := hg
  induction P using LaurentPolynomial.induction_on' generalizing g with
  | add p q hp hq =>
    have := (hp (g := fun z => eval₂ (RingHom.id ℂ) z p) fun _ => rfl).add
      (hq (g := fun z => eval₂ (RingHom.id ℂ) z q) fun _ => rfl)
    simpa [hP] using this
  | C_mul_T k a =>
    have := ((const (a * ((c ^ k : ℂˣ) : ℂ))).mul (zpow k))
    simpa [hP, mul_zpow, mul_assoc] using this

/-- A Laurent polynomial which is negligible along one parity of `w ^ (2 n)` vanishes. -/
theorem eq_zero_of_isNegligible (hg : IsLaurentFunction g) {w : ℂˣ} (hw : ‖(w : ℂ)‖ < 1)
    (π : ZMod 2) (h : IsNegligible fun n => if (n : ZMod 2) = π then g (w ^ (2 * n)) else 0) :
    g = 0 := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨N, Q, hQ⟩ := exists_T_pow P
  have hev : ∀ z : ℂˣ, Q.eval (z : ℂ) = g z * ((z ^ (N : ℤ) : ℂˣ) : ℂ) := fun z => by
    have := congrArg (eval₂ (RingHom.id ℂ) z) hQ
    simpa [eval₂_toLaurent, ← hP] using this
  suffices hQ0 : Q = 0 by
    funext z
    have := hev z
    rw [hQ0, Polynomial.eval_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (Units.ne_zero _)
  by_contra hQ0
  obtain ⟨Q', hfac, hQ'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ0 0
  rw [map_zero, sub_zero] at hfac hQ'
  set k := Q.rootMultiplicity 0
  refine hQ' (Polynomial.X_dvd_iff.2 ?_)
  -- the subsequence of the parity `π`
  let x : ℕ → ℂ := fun j => ((w : ℂ) ^ 2) ^ (2 * j + π.val)
  have hpar : ∀ j : ℕ, ((2 * j + π.val : ℕ) : ZMod 2) = π := fun j => by
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hidx : Tendsto (fun j => 2 * j + π.val) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero)).comp hidx
  have h1 : Tendsto (fun j => Q'.eval (x j)) atTop (𝓝 (Q'.coeff 0)) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact (Q'.continuous.tendsto 0).comp hx
  have h2 := (h (((w : ℂ) ^ 2) ^ (N : ℤ) * (((w : ℂ) ^ 2) ^ k)⁻¹)).comp hidx
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  have e := hev (w ^ (2 * (2 * j + π.val)))
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Units.val_zpow_eq_zpow_val,
    zpow_natCast, Units.val_pow_eq_pow_val, pow_mul] at e
  simp only [Function.comp_apply, hpar, if_true, x, zpow_natCast]
  rw [mul_pow, inv_pow, ← pow_mul ((w : ℂ) ^ 2) N, mul_comm N, pow_mul ((w : ℂ) ^ 2) _ N,
    ← mul_assoc, ← e, ← pow_mul ((w : ℂ) ^ 2) k, mul_comm k, pow_mul ((w : ℂ) ^ 2) _ k]
  field_simp

/-- The variable is a Laurent polynomial. -/
theorem coe : IsLaurentFunction fun z => (z : ℂ) :=
  ⟨T 1, fun z => by simp⟩

/-- The inverse of the variable is a Laurent polynomial. -/
theorem coe_inv : IsLaurentFunction fun z => ((z⁻¹ : ℂˣ) : ℂ) :=
  ⟨T (-1), fun z => by simp⟩

end IsLaurentFunction

/-- A negligible sequence times a Laurent polynomial at `w ^ (2 (n + 1))` is negligible. -/
theorem IsNegligible.mul_laurent {f : ℕ → ℂ} (hf : IsNegligible f) {g : ℂˣ → ℂ}
    (hg : IsLaurentFunction g) (w : ℂˣ) :
    IsNegligible fun n => g (w ^ (2 * (n + 1))) * f n := by
  obtain ⟨P, hP⟩ := hg
  simp only [hP]
  clear hP
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa [add_mul, Pi.add_def] using hp.add hq
  | C_mul_T k a =>
    refine (hf.mul_pow (a * (((w ^ 2) ^ k : ℂˣ) : ℂ)) (((w ^ 2) ^ k : ℂˣ) : ℂ)).congr
      (Eventually.of_forall fun n => ?_)
    simp only [eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val]
    rw [pow_mul, pow_succ ((w : ℂ) ^ 2) n, mul_zpow, ← zpow_natCast (((w : ℂ) ^ 2) ^ k),
      ← zpow_natCast ((w : ℂ) ^ 2) n, ← zpow_mul, ← zpow_mul, mul_comm (k : ℤ) (n : ℤ)]
    ring

/-- A sequence bounded by a negligible one is negligible. -/
theorem IsNegligible.mono {f g : ℕ → ℂ} (hf : IsNegligible f) (h : ∀ n, ‖g n‖ ≤ ‖f n‖) :
    IsNegligible g := fun b =>
  squeeze_zero_norm (fun n => by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
    (by simpa using (hf b).norm)

/-- The sequence `f` has the expansion `H`: for each parity it is the Laurent polynomial `H` of
that parity at `w ^ (2 n)` up to a negligible sequence. -/
def HasExpansion (w : ℂˣ) (f : ℕ → ℂ) (H : ZMod 2 → ℂˣ → ℂ) : Prop :=
  (∀ π, IsLaurentFunction (H π)) ∧ IsNegligible fun n => f n - H n (w ^ (2 * n))

namespace HasExpansion

variable {w : ℂˣ} {f g : ℕ → ℂ} {H G : ZMod 2 → ℂˣ → ℂ}

/-- The zero sequence has the zero expansion. -/
theorem zero : HasExpansion w 0 0 :=
  ⟨fun _ => IsLaurentFunction.const 0, by simpa [← Pi.zero_def] using IsNegligible.zero⟩

/-- Expansions add. -/
theorem add (hf : HasExpansion w f H) (hg : HasExpansion w g G) :
    HasExpansion w (f + g) fun π z => H π z + G π z :=
  ⟨fun π => (hf.1 π).add (hg.1 π), (hf.2.add hg.2).congr (Eventually.of_forall fun n => by
    simp only [Pi.add_apply]; ring)⟩

/-- The expansion is unique. -/
theorem unique (hw : ‖(w : ℂ)‖ < 1) (hf : HasExpansion w f H) (hg : HasExpansion w f G)
    (π : ZMod 2) (z : ℂˣ) : H π z = G π z := by
  refine sub_eq_zero.1 (congrFun (((hf.1 π).sub (hg.1 π)).eq_zero_of_isNegligible hw π
    ((hg.2.sub hf.2).mono fun n => ?_)) z)
  split_ifs with h
  · simp [h]
  · simp

/-- Expansions scale. -/
theorem const_mul (hf : HasExpansion w f H) (c : ℂ) :
    HasExpansion w (fun n => c * f n) fun π z => c * H π z :=
  ⟨fun π => (IsLaurentFunction.const c).mul (hf.1 π),
    (hf.2.mul_pow c 1).congr (Eventually.of_forall fun n => by ring)⟩

/-- Multiplication by the value of the meridian, `-(A ^ (2 n) + A ^ (-2 n))`. -/
theorem mul_meridian (hf : HasExpansion w f H) :
    HasExpansion w (fun n => -(((w ^ (2 * n) : ℂˣ) : ℂ) + (((w ^ (2 * n))⁻¹ : ℂˣ) : ℂ)) * f n)
      fun π z => -((z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ)) * H π z := by
  refine ⟨fun π => ?_, ?_⟩
  · have h := ((IsLaurentFunction.const (-1)).mul
      ((IsLaurentFunction.zpow 1).add (IsLaurentFunction.zpow (-1)))).mul (hf.1 π)
    simpa using h
  · refine ((hf.2.mul_pow (-1) ((w : ℂ) ^ 2)).add (hf.2.mul_pow (-1) (((w : ℂ) ^ 2)⁻¹))).congr
      (Eventually.of_forall fun n => ?_)
    simp only [Pi.add_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, pow_mul, inv_pow]
    ring

end HasExpansion

/-- **The consequence of the equation of `T₀`.** If `((A + A⁻¹)² - λₙ²) Gₙ` is the combination of
`Jₙ` and `Jₙ₊₁`, `Jₙ₋₁` of that equation, `λₙ = -(A ^ (2 n) + A ^ (-2 n))`, and `G`, `J` have
expansions after division by a power of the eigenvalue of the full twist, then the expansions of
`J` of the two parities agree up to a sign at `w` and `w⁻¹`. -/
theorem apply_eq_of_hasExpansion {w A : ℂˣ} (hw : ‖(w : ℂ)‖ < 1) (hA : A = w ∨ A = w⁻¹) (m : ℤ)
    {J G : ℕ → ℂ} {HJ HG : ZMod 2 → ℂˣ → ℂ}
    (c : ℕ → ℂˣ) (hc : ∀ n, c (n + 1) = c n * (-(A * A ^ (2 * n))) ^ m)
    (hJ : HasExpansion w (fun n => ((c n)⁻¹ : ℂˣ) * J n) HJ)
    (hG : HasExpansion w (fun n => ((c n)⁻¹ : ℂˣ) * G n) HG)
    (heq : ∀ n : ℕ,
      let l := fun k : ℕ => -(((A ^ (2 * k) : ℂˣ) : ℂ) + (((A ^ (2 * k))⁻¹ : ℂˣ) : ℂ))
      ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 - l (n + 1) ^ 2) *
          G (n + 1) =
        ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (((A⁻¹ : ℂˣ) : ℂ) - A) * l (n + 1) * J (n + 1) +
          ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) * l (n + 1) * (J (n + 2) + J n) -
          ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) * (l (n + 2) * J (n + 2) + l n * J n))
    (π : ZMod 2) : HJ π w = (-1) ^ m * HJ (π + 1) w⁻¹ := by
  let ell : ℂˣ → ℂ := fun z => -((z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ))
  obtain ⟨ε, hAε, hε⟩ : ∃ ε : ℤ, A = w ^ ε ∧ (ε = 1 ∨ ε = -1) := by
    rcases hA with rfl | rfl
    · exact ⟨1, (zpow_one _).symm, Or.inl rfl⟩
    · exact ⟨-1, (zpow_neg_one _).symm, Or.inr rfl⟩
  have hell : ∀ k : ℕ, ell (A ^ (2 * k)) = ell (w ^ (2 * k)) := fun k => by
    rcases hA with rfl | rfl
    · rfl
    · simp only [ell, inv_pow, inv_inv]; rw [add_comm]
  set a : ℂ := (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) with ha
  set b : ℂ := (A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3 with hb
  set d : ℂ := (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hd
  -- the ratios of consecutive powers of the eigenvalue of the twist
  let u : ℂˣ → ℂ := fun z => (((-A * z ^ ε) ^ m : ℂˣ) : ℂ)
  let v : ℂˣ → ℂ := fun z => (((-A⁻¹ * z ^ ε) ^ (-m) : ℂˣ) : ℂ)
  have hpow : ∀ k : ℕ, (w ^ k) ^ ε = A ^ k := fun k => by
    rw [hAε, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hu : ∀ n : ℕ, (c (n + 2) : ℂ) = c (n + 1) * u (w ^ (2 * (n + 1))) := fun n => by
    rw [hc (n + 1), Units.val_mul, ← hpow, neg_mul_eq_neg_mul]
  have hv : ∀ n : ℕ, (c n : ℂ) = c (n + 1) * v (w ^ (2 * (n + 1))) := fun n => by
    have e : A⁻¹ * A ^ (2 * (n + 1)) = A * A ^ (2 * n) := by
      rw [Nat.mul_succ, pow_add, pow_two, mul_left_comm, inv_mul_cancel_left, mul_comm]
    simp only [v, hpow, neg_mul, e]
    rw [← Units.val_mul, hc n, zpow_neg, neg_mul_eq_neg_mul, mul_inv_cancel_right]
  let P : ZMod 2 → ℂˣ → ℂ := fun π z =>
    d * (a ^ 2 - ell z * ell z) * HG π z -
      (d * (((A⁻¹ : ℂˣ) : ℂ) - A) * ell z * HJ π z +
        (b * ell z - a * ell (w ^ 2 * z)) * (u z * HJ (π + 1) (w ^ 2 * z)) +
        (b * ell z - a * ell ((w ^ 2)⁻¹ * z)) * (v z * HJ (π + 1) ((w ^ 2)⁻¹ * z)))
  have hellL : IsLaurentFunction ell := by
    have h := (IsLaurentFunction.const (-1)).mul
      (IsLaurentFunction.coe.add IsLaurentFunction.coe_inv)
    simpa [ell] using h
  have hpowL : ∀ (x : ℂˣ) (j : ℤ), IsLaurentFunction fun z => (((x * z ^ ε) ^ j : ℂˣ) : ℂ) :=
    fun x j => by
      have h := (IsLaurentFunction.const ((x ^ j : ℂˣ) : ℂ)).mul (IsLaurentFunction.zpow (ε * j))
      simpa [mul_zpow, ← zpow_mul] using h
  have hcst := fun x : ℂ => IsLaurentFunction.const x
  have hS := fun x : ℂˣ => ((hcst b).mul hellL).sub ((hcst a).mul (hellL.comp_mul x))
  have hP : ∀ π, IsLaurentFunction (P π) := fun π =>
    ((((hcst d).mul ((hcst (a ^ 2)).sub (hellL.mul hellL))).mul (hG.1 π)).sub
      (((((hcst (d * (((A⁻¹ : ℂˣ) : ℂ) - A))).mul hellL).mul (hJ.1 π)).add
        ((hS (w ^ 2)).mul ((hpowL (-A) m).mul ((hJ.1 (π + 1)).comp_mul (w ^ 2))))).add
        ((hS (w ^ 2)⁻¹).mul ((hpowL (-A⁻¹) (-m)).mul ((hJ.1 (π + 1)).comp_mul (w ^ 2)⁻¹)))))
  -- the identity holds along the sequence up to a negligible error
  have hneg : IsNegligible fun n : ℕ => P (n + 1 : ℕ) (w ^ (2 * (n + 1))) := by
    have eG := hG.2.comp_add_one.mul_laurent
      (((hcst (-d)).mul ((hcst (a ^ 2)).sub (hellL.mul hellL)))) w
    have e1 := hJ.2.comp_add_one.mul_laurent
      ((hcst (d * (((A⁻¹ : ℂˣ) : ℂ) - A))).mul hellL) w
    have e2 := hJ.2.comp_add_one.comp_add_one.mul_laurent ((hS (w ^ 2)).mul (hpowL (-A) m)) w
    have e0 := hJ.2.mul_laurent ((hS (w ^ 2)⁻¹).mul (hpowL (-A⁻¹) (-m))) w
    refine (((eG.add e1).add e2).add e0).congr (Eventually.of_forall fun n => ?_)
    have z2 : w ^ 2 * w ^ (2 * (n + 1)) = w ^ (2 * (n + 1 + 1)) := by
      rw [← pow_add]; ring_nf
    have z0 : (w ^ 2)⁻¹ * w ^ (2 * (n + 1)) = w ^ (2 * n) := by
      rw [Nat.mul_succ, pow_add, mul_left_comm, inv_mul_cancel, mul_one]
    have p2 : ((n + 1 : ℕ) : ZMod 2) + 1 = ((n + 1 + 1 : ℕ) : ZMod 2) := by push_cast; ring
    have p0 : ((n + 1 : ℕ) : ZMod 2) + 1 = (n : ZMod 2) := by
      push_cast
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have h := heq n
    simp only [show ∀ k : ℕ, -(((A ^ (2 * k) : ℂˣ) : ℂ) + (((A ^ (2 * k))⁻¹ : ℂˣ) : ℂ)) =
      ell (w ^ (2 * k)) from hell] at h
    simp only [Pi.add_apply, P, z2, z0, ← p0]
    rw [← p2]
    have hu' : (c (n + 1 + 1) : ℂ) = _ := hu n
    have hv' := hv n
    simp only [u, v] at hu' hv'
    simp only [u, v, Units.val_inv_eq_inv_val, hu', hv']
    rw [show n + 2 = n + 1 + 1 from rfl] at h
    simp only [Units.val_inv_eq_inv_val] at h
    set U : ℂ := (((-A * (w ^ (2 * (n + 1))) ^ ε) ^ m : ℂˣ) : ℂ)
    set V : ℂ := (((-A⁻¹ * (w ^ (2 * (n + 1))) ^ ε) ^ (-m) : ℂˣ) : ℂ)
    have hU : U ≠ 0 := Units.ne_zero _
    have hV : V ≠ 0 := Units.ne_zero _
    have hC : (c (n + 1) : ℂ) ≠ 0 := Units.ne_zero _
    generalize (A : ℂ)⁻¹ - A = K at h ⊢
    clear_value U V a b d ell
    field_simp
    linear_combination -h
  have hP0 : ∀ π, P π = 0 := fun π => (hP π).eq_zero_of_isNegligible hw π <| by
    refine ((hneg.mono (g := fun n => if ((n + 1 : ℕ) : ZMod 2) = π then
      P π (w ^ (2 * (n + 1))) else 0) fun n => ?_).comp_sub_one).congr
      ((eventually_ge_atTop 1).mono fun n hn => ?_)
    · split_ifs with h
      · rw [h]
      · simp
    · simp only [Nat.sub_add_cancel hn]
  have h := congrFun (hP0 π) w
  have hinv : (w ^ 2)⁻¹ * w = w⁻¹ := by rw [pow_two, mul_inv, inv_mul_cancel_right]
  have hvw : v w = (-1) ^ m := by
    simp only [v, ← hAε, neg_mul, inv_mul_cancel, Units.val_zpow_eq_zpow_val, Units.val_neg,
      Units.val_one]
    rw [← inv_zpow', inv_neg, inv_one]
  simp only [P, hinv, hvw, Pi.zero_apply] at h
  set s := HJ (π + 1) w⁻¹
  set t := u w * HJ (π + 1) (w ^ 2 * w)
  have hellw : ell w = -a ∧ ell w⁻¹ = -a ∧ ell (w ^ 2 * w) = -b := by
    rcases hA with rfl | rfl <;>
      simp only [ell, ha, hb, inv_inv, Units.val_mul, Units.val_pow_eq_pow_val, mul_inv,
        Units.val_inv_eq_inv_val, inv_pow] <;> refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> ring
  rw [hellw.1, hellw.2.1, hellw.2.2] at h
  have hk : a - b = d * (((A⁻¹ : ℂˣ) : ℂ) - A) := by
    simp only [ha, hb, hd, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hnorm : ∀ k : ℕ, 0 < k → ‖(A : ℂ) ^ k‖ ≠ 1 := fun k hk hn => by
    rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne'] at hn
    exact hA.elim (fun h => hw.ne (h ▸ hn)) fun h => hw.ne <| by
      rw [h, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one] at hn
      exact hn
  have hab : a * (a - b) ≠ 0 := by
    rw [hk]
    simp only [ha, hd, Units.val_inv_eq_inv_val]
    refine mul_ne_zero (fun h0 => hnorm 2 (by omega) ?_) (mul_ne_zero
      (fun h0 => hnorm 4 (by omega) ?_) fun h0 => hnorm 2 (by omega) ?_)
    · rw [show (A : ℂ) ^ 2 = -1 by field_simp at h0; linear_combination h0, norm_neg, norm_one]
    · rw [show (A : ℂ) ^ 4 = 1 by field_simp at h0; linear_combination h0, norm_one]
    · rw [show (A : ℂ) ^ 2 = 1 by field_simp at h0; linear_combination -h0, norm_one]
  refine mul_left_cancel₀ hab ?_
  linear_combination h + a * HJ π w * hk


end ConjectureProofs.DAHA

end
