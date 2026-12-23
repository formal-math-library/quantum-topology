import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal

/-!
# The differential `E` of `sl₂` at a fourth root of unity

When `ζ² = -1` the quantum integer `[2]` vanishes, so `E` squares to zero and anticommutes with
`K`; the quantum integer `[m]` is zero exactly for even `m`.
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation.FourthRoot

open CartanDatum (typeA)

variable {k : Type*} [Field k] [CharZero k]

variable (ζ : kˣ) in
/-- The generator `E` of the specialised `sl₂`. -/
def raising : LusztigSpecialisation (typeA 1) ζ :=
  ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 1)

variable (ζ : kˣ) in
/-- The generator `K` of the specialised `sl₂`. -/
def kGen : LusztigSpecialisation (typeA 1) ζ :=
  ofForm (typeA 1) ζ (lusztigForm.K (typeA 1) (single 0 1))

variable (ζ : kˣ) in
/-- The inverse of the generator `K`. -/
def kInv : LusztigSpecialisation (typeA 1) ζ :=
  ofForm (typeA 1) ζ (lusztigForm.K (typeA 1) (-single 0 1))

variable {ζ : kˣ}

lemma kInv_mul_kGen : kInv ζ * kGen ζ = 1 := by
  rw [kInv, kGen, ← map_mul, lusztigForm.K_mul_K, neg_add_cancel, lusztigForm.K_zero, map_one]

lemma kGen_mul_kInv : kGen ζ * kInv ζ = 1 := by
  rw [kInv, kGen, ← map_mul, lusztigForm.K_mul_K, add_neg_cancel, lusztigForm.K_zero, map_one]

lemma counit_raising : Coalgebra.counit (R := k) (raising ζ) = 0 := by
  rw [raising, counit_ofForm, (rationalLaurentHom_injective (a₂ := 0)
    ((lusztigForm.rationalLaurentHom_counit _ _).trans (by
      simp [lusztigForm.dividedE, QuantumGroup.dividedE]))), map_zero]

lemma antipode_raising : HopfAlgebra.antipode k (raising ζ) = -(raising ζ * kInv ζ) := by
  rw [raising, kInv, antipode_ofForm, ← map_mul, ← map_neg]
  congr 1
  refine Subtype.ext ((lusztigForm.coe_antipode _ _).trans ?_)
  simp only [lusztigForm.dividedE, lusztigForm.K, NegMemClass.coe_neg, MulMemClass.coe_mul]
  rw [show (QuantumGroup.dividedE 0 1 : GenericQuantumGroup (typeA 1)) = QuantumGroup.E 0 by
    simp [QuantumGroup.dividedE, qFactorial, qInt, qNat], QuantumGroup.antipode_E]
  rfl

lemma raising_smul_mem {M : Type*} [AddCommGroup M] [Module k M]
    [Module (LusztigSpecialisation (typeA 1) ζ) M]
    [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) M] {μ : Fin 1 → ℤ} {v : M}
    (hv : v ∈ weightSpace (typeA 1) ζ M μ) :
    raising ζ • v ∈ weightSpace (typeA 1) ζ M (μ + 2) := by
  have h := dividedE_smul_mem_weightSpace 0 hv 1
  rwa [show (fun j => μ j + 2 * ((1 : ℕ) : ℤ)) = μ + 2 from funext fun j => by simp] at h

variable (hζ : (ζ : k) ^ 2 = -1)
include hζ

omit [CharZero k] in
lemma zpow_two_mul (a : ℤ) : ((ζ ^ (2 * a) : kˣ) : k) = (-1) ^ a := by
  rw [zpow_mul, Units.val_zpow_eq_zpow_val, zpow_ofNat, Units.val_pow_eq_pow_val, hζ]

lemma kGen_mul_raising : kGen ζ * raising ζ = -(raising ζ * kGen ζ) := by
  rw [raising, kGen, ← map_mul, lusztigForm.K_mul_dividedE, coroot_single_self, ofForm_smul,
    evalLaurent_T, map_mul,
    show ((typeA 1).d 0 : ℤ) * (2 * ((1 : ℕ) : ℤ)) = 2 * 1 by simp [typeA], zpow_two_mul hζ,
    zpow_one, neg_one_smul]

lemma kInv_mul_raising : kInv ζ * raising ζ = -(raising ζ * kInv ζ) := by
  calc kInv ζ * raising ζ = kInv ζ * (raising ζ * kGen ζ) * kInv ζ := by
        rw [mul_assoc, mul_assoc, kGen_mul_kInv, mul_one]
    _ = -(kInv ζ * (kGen ζ * raising ζ) * kInv ζ) := by
        rw [kGen_mul_raising hζ, mul_neg, neg_mul, neg_neg]
    _ = -(raising ζ * kInv ζ) := by rw [← mul_assoc (kInv ζ), kInv_mul_kGen, one_mul]

/-- The quantum integers `[2 j]` and `[2 j + 1]`. -/
lemma qBinom_one_right (j : ℕ) :
    qBinom ζ (2 * j) 1 = 0 ∧ qBinom ζ (2 * j + 1) 1 = (-1) ^ j := by
  induction j with
  | zero => simp [qBinom_zero_succ]
  | succ j ih =>
    have e : qBinom ζ (2 * (j + 1)) 1 = 0 := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, qBinom_succ_succ, ih.2, qBinom_zero_right,
        mul_one, show (((0 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) = 2 * (-(j : ℤ) - 1) + 1 by
          push_cast; ring]
      simp only [Nat.cast_zero, zero_add, zpow_add, Units.val_mul, zpow_two_mul hζ, zpow_one,
        zpow_sub₀ (by norm_num : (-1 : k) ≠ 0), zpow_neg, zpow_natCast, ← inv_pow, inv_neg,
        inv_one]
      ring
    refine ⟨e, ?_⟩
    rw [qBinom_succ_succ, e, mul_zero, zero_add, qBinom_zero_right, mul_one,
      show (((0 : ℕ) : ℤ) - ((2 * (j + 1) : ℕ) : ℤ)) = 2 * -((j + 1 : ℕ) : ℤ) by
        push_cast; ring,
      zpow_two_mul hζ, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

/-- The quantum integer `[m]` vanishes exactly for even `m`. -/
lemma qBinom_one_eq_zero_iff (m : ℕ) : qBinom ζ m 1 = 0 ↔ Even m := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · simp [(qBinom_one_right hζ j).1]
  · simp [(qBinom_one_right hζ j).2, parity_simps]

lemma raising_mul_raising : raising ζ * raising ζ = 0 := by
  have e : lusztigForm.dividedE (typeA 1) 0 1 * lusztigForm.dividedE (typeA 1) 0 1 =
      qBinom (lusztigForm.laurentQ ^ (typeA 1).d 0) 2 1 • lusztigForm.dividedE (typeA 1) 0 2 := by
    refine Subtype.ext ?_
    have := congrArg QuantumGroup.exchange
      (QuantumGroup.dividedF_mul_dividedF (D := typeA 1) (0 : Fin 1) 1 1)
    simp only [map_mul, map_smul, QuantumGroup.exchange_dividedF] at this
    simp only [MulMemClass.coe_mul, SetLike.val_smul, QuantumGroup.laurent_smul_def, map_qBinom,
      map_pow, lusztigForm.map_laurentQ]
    exact this
  rw [raising, ← map_mul, e, ofForm_smul, map_qBinom, map_pow,
    lusztigForm.evalLaurent_map_laurentQ, show (typeA 1).d 0 = 1 from rfl, pow_one,
    show (qBinom ζ 2 1 : k) = 0 from (qBinom_one_right hζ 1).1, zero_smul]

end Canon.LusztigSpecialisation.FourthRoot

end
