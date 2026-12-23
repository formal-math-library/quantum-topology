import Canon.Lemmas.CubicCode.CurveQuotient
import Canon.Lemmas.CubicCode.GcdCertificate
import Canon.Lemmas.CubicCode.Torus
import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Quantum.CubicCode.Proofs.StabilizerCode
import Canon.Quantum.CubicCode.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The number of logical qubits of the cubic code

The code space of the cubic code on the torus of side `L` has dimension `2 ^ (2 d)`, where `d` is
the dimension of the quotient `R_L / I_L`: the two families of patterns overlap evenly and each has
rank `L ^ 3 - d`. For `L` a power of two the dimension `d` is `2 L - 1`, and for `2 ≤ L ≤ 200` it is
given by Haah's divisibility formula.
-/

namespace CubicCode

/-- The degree of the greatest common divisor on the curve for odd `m < 200`. -/
def gcdDegree (m : ℕ) : ℕ :=
  1 + 12 * (if 15 ∣ m then 1 else 0) + 60 * (if 63 ∣ m then 1 else 0)

set_option maxHeartbeats 2000000 in
/-- The check succeeds for the odd numbers below 200. -/
theorem checkGcd_two_mul_add_one {i : ℕ} (hi : i < 100) :
    checkGcd (2 * i + 1) (gcdDegree (2 * i + 1)) = true := by
  interval_cases i <;> decide +kernel

/-- For `L = 2 ^ r * m` with `m` odd and at most 200 the quotient of `(ZMod 2)[x, y, z]` by the
syndrome polynomials and the relations `X i ^ L = 1` has dimension `2 * (2 ^ r * gcdDegree m) - 1`. -/
theorem finrank_quotient_le_two_hundred {r m : ℕ} (hm : Odd m) (h : m ≤ 200) :
    Module.finrank (ZMod 2)
      (MvPolynomial (Fin 3) (ZMod 2) ⧸ (syndromeIdeal ⊔ periodIdeal (2 ^ r * m))) =
        2 * (2 ^ r * gcdDegree m) - 1 := by
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hK : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  obtain ⟨ω, hω⟩ := exists_cubeRoot (K := GaloisField 2 2) (by rw [Fintype.card_eq_nat_card, hK])
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨G, hdeg, hG, hdvd, hcomb⟩ :=
    exists_gcd_of_checkGcd hω (checkGcd_two_mul_add_one (i := i) (by omega))
  rw [← hdeg]
  exact finrank_quotient_of_gcd hω r _ ⟨i, rfl⟩ hdvd hcomb hK hG

end CubicCode

namespace Quantum

namespace CubicCode

open Module

/-- The bit at `(w, j)` of the pattern with offset lists `D` based at `v` counts the offsets `o` of
the list `D j` with `v + o = w`. -/
theorem finsetSum_single_apply {G : Type*} [DecidableEq G] [Add G] (D : Fin 2 → List G) (v w : G)
    (j : Fin 2) :
    (∑ i, ((D i).map fun o => Finsupp.single (v + o, i) (1 : ZMod 2)).sum) (w, j) =
      ((D j).map fun o => if v + o = w then (1 : ZMod 2) else 0).sum := by
  have key : ∀ (i : Fin 2) (l : List G),
      (l.map fun o => Finsupp.single (v + o, i) (1 : ZMod 2)).sum (w, j) =
        if i = j then (l.map fun o => if v + o = w then (1 : ZMod 2) else 0).sum else 0 := by
    intro i l
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, ih,
        Finsupp.single_apply, Prod.ext_iff]
      by_cases h : i = j <;> simp [h]
  rw [Finsupp.finsetSum_apply]
  simp [key]

variable (L : ℕ) [NeZero L]

omit [NeZero L] in
/-- The quotient `R_L / I_L` is the quotient of the polynomial ring by the two syndrome polynomials
and the `X i ^ L - 1`. -/
theorem finrank_torusRing_quotient :
    finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) =
      finrank (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2) ⧸
        _root_.CubicCode.syndromeIdeal ⊔ _root_.CubicCode.periodIdeal L) := by
  have h : cubicIdeal L =
      _root_.CubicCode.syndromeIdeal.map (Ideal.Quotient.mkₐ (ZMod 2) _) := by
    rw [cubicIdeal, _root_.CubicCode.syndromeIdeal, Ideal.map_span, Set.image_pair]
    rfl
  rw [h, sup_comm]
  exact (DoubleQuot.quotQuotEquivQuotSupₐ (ZMod 2) _
    _root_.CubicCode.syndromeIdeal).toLinearEquiv.finrank_eq

/-- The code space on the torus of side `L` has dimension `2` to the power twice the dimension of
`R_L / I_L`. -/
theorem finrank_codeSpace :
    finrank ℂ (codeSpace L) = 2 ^ (2 * finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L)) := by
  rw [finrank_eq_two_pow_of_mem_iff_forall_string_eq_self _ _
      (xPattern_dotProduct_zPattern (R := ZMod L))
    (codeSpace L) fun _ => Iff.rfl]
  have ha := _root_.CubicCode.finrank_span_xOffsets_add L
    (fun v => ⇑(xPattern (R := ZMod L) v)) fun v w j => finsetSum_single_apply _ v w j
  have hb := _root_.CubicCode.finrank_span_zOffsets_add L
    (fun v => ⇑(zPattern (R := ZMod L) v)) fun v w j => by
      simpa only [zPattern, zOffsets, sub_eq_add_neg, ← neg_add] using
        finsetSum_single_apply (zOffsets (R := ZMod L)) v w j
  rw [finrank_torusRing_quotient, _root_.CubicCode.periodIdeal]
  have key : ∀ {a b d : ℕ}, a + d = L ^ 3 → b + d = L ^ 3 → L ^ 3 * 2 - a - b = 2 * d := by omega
  rw [show Fintype.card (Qubit (ZMod L)) = L ^ 3 * 2 by simp]
  exact congrArg (2 ^ ·) (key ha hb)

/-- The code space is non-zero. -/
theorem codeSpace_ne_bot : codeSpace L ≠ ⊥ := by
  obtain ⟨ψ, hψ, h⟩ := exists_ne_zero_forall_string_eq_self _ _
    (xPattern_dotProduct_zPattern (R := ZMod L))
  exact fun hbot => hψ ((Submodule.eq_bot_iff _).mp hbot ψ h)

omit [NeZero L] in
/-- For `L = 2 ^ m` twice the dimension of `R_L / I_L` is `4 L - 2`. -/
theorem two_mul_finrank_quotient_two_pow (m : ℕ) :
    2 * finrank (ZMod 2) (torusRing (2 ^ m) ⧸ cubicIdeal (2 ^ m)) = 4 * 2 ^ m - 2 := by
  rw [finrank_torusRing_quotient, _root_.CubicCode.finrank_quotient_powerTwo m]
  omega

/-- For `2 ≤ L ≤ 200` twice the dimension of `R_L / I_L` is given by the divisibility formula. -/
theorem two_mul_finrank_quotient_eq_formula {L : ℕ} (h2 : 2 ≤ L) (h : L ≤ 200) :
    ((2 * finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) : ℕ) : ℤ) =
      2 * (1 - 2 * (if 2 ∣ L then 1 else 0) + 2 ^ (padicValNat 2 L + 1) *
        ((if 2 ∣ L then 1 else 0) + 12 * (if 15 ∣ L then 1 else 0) +
          60 * (if 63 ∣ L then 1 else 0))) := by
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show L ≠ 0 by omega)
  have hm0 : m ≠ 0 := Nat.ne_zero_of_lt hm.pos
  have hm2 : ¬2 ∣ m := hm.not_two_dvd_nat
  have hm200 : m ≤ 200 := (Nat.le_mul_of_pos_left m (pow_pos two_pos r)).trans h
  rw [finrank_torusRing_quotient,
    _root_.CubicCode.finrank_quotient_le_two_hundred hm hm200,
    padicValNat.mul (pow_ne_zero r two_ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm2]
  have h15 : 15 ∣ 2 ^ r * m ↔ 15 ∣ m :=
    (Nat.Coprime.pow_right r (by decide : Nat.Coprime 15 2)).dvd_mul_left
  have h63 : 63 ∣ 2 ^ r * m ↔ 63 ∣ m :=
    (Nat.Coprime.pow_right r (by decide : Nat.Coprime 63 2)).dvd_mul_left
  have hpos : 1 ≤ 2 * (2 ^ r * (1 + 12 * (if 15 ∣ m then 1 else 0) +
      60 * (if 63 ∣ m then 1 else 0))) :=
    Nat.mul_pos two_pos (Nat.mul_pos (pow_pos two_pos r) (by omega))
  simp only [h15, h63, _root_.CubicCode.gcdDegree, Nat.cast_mul, Nat.cast_sub hpos]
  rcases r with _ | r
  · simp [hm2]
    ring
  · have hd : 2 ∣ 2 ^ (r + 1) * m := (dvd_pow_self 2 r.succ_ne_zero).mul_right m
    simp [hd]
    ring

/-- The formula for the number of logical qubits of the cubic code, its values for `L ≤ 200` and
on the powers of two, and its unboundedness.

Route: the code space is the fixed space of two families of strings with even overlaps, of
dimension `2 ^ (n - rank - rank)` by `Quantum.finrank_eq_two_pow_of_mem_iff_forall_string_eq_self`;
the ranks are given by `CubicCode.finrank_span_xOffsets_add` and
`CubicCode.finrank_span_zOffsets_add`; the values at powers of two by
`CubicCode.finrank_quotient_powerTwo`, and those for `L ≤ 200` by
`CubicCode.finrank_quotient_le_two_hundred`. The source gives its table empirically; here the
quotient is computed on the curve of the two polynomials and the table is checked from that. -/
theorem numLogicalQubits_proved :
    ∃ k : ℕ → ℕ,
      (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        (∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (xTerm L v) ∧
          Commute (zTerm L u) (zTerm L v) ∧ Commute (xTerm L u) (zTerm L v)) ∧
        codeSpace L ≠ ⊥ ∧
        Module.finrank ℂ (codeSpace L) = 2 ^ k L ∧
        k L = 2 * Module.finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L)) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 200 → (k L : ℤ) =
        2 * (1 - 2 * (if 2 ∣ L then 1 else 0) + 2 ^ (padicValNat 2 L + 1) *
          ((if 2 ∣ L then 1 else 0) + 12 * (if 15 ∣ L then 1 else 0) +
            60 * (if 63 ∣ L then 1 else 0)))) ∧
      (∀ m : ℕ, 1 ≤ m → k (2 ^ m) = 4 * 2 ^ m - 2) ∧
      (∃ L L' : ℕ, 2 ≤ L ∧ 2 ≤ L' ∧ k L ≠ k L') ∧
      ∀ N : ℕ, ∃ L : ℕ, 2 ≤ L ∧ N < k L := by
  refine ⟨fun L => 2 * finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L), fun L _ _ =>
    ⟨fun u v => ⟨commute_pauliXString _ _, commute_pauliZString _ _,
      commute_pauliXString_pauliZString (xPattern_dotProduct_zPattern u v)⟩,
      codeSpace_ne_bot L, finrank_codeSpace L, rfl⟩,
    fun L h2 h => two_mul_finrank_quotient_eq_formula h2 h,
    fun m _ => two_mul_finrank_quotient_two_pow m, ⟨2 ^ 1, 2 ^ 2, ?_⟩, fun N => ?_⟩
  · simp only [two_mul_finrank_quotient_two_pow]
    norm_num
  · refine ⟨2 ^ (N + 1), Nat.le_self_pow N.succ_ne_zero 2, ?_⟩
    simp only [two_mul_finrank_quotient_two_pow]
    have := Nat.lt_two_pow_self (n := N + 1)
    omega

end CubicCode

end Quantum
