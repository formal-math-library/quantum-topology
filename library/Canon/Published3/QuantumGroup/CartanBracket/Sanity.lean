/-
Tests of the elements `[K_i; a]` of a quantum group.
-/
import Canon.Published3.QuantumGroup.CartanBracket
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The elements `[K_i; a]`, tested

The element `[K_i; 0]` is the commutator of `E_i` and `F_i`; moving `E_i` or `F_i` past `[K_i; a]`
changes `a` by two; the counit takes the value `[a]` at `q_i`.  For `q_i ^ 2 ≠ 1` the multiple of
`[K_i; a]` by `q_i - q_i⁻¹` is `q_i ^ a K_i - q_i ^ (-a) K_i⁻¹`.  In the restricted quantum group
`[K_i; a]` is Lusztig's binomial element `[K_i; a choose 1]`.
-/

namespace Published3.CartanBracketSanity

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- `[K_i; 0]` is the commutator of `E_i` and `F_i`. -/
theorem cartanBracket_zero (i : I) :
    cartanBracket k q R i 0 = Uq.E k q R i * Uq.F k q R i - Uq.F k q R i * Uq.E k q R i := by
  rw [Uq.E_mul_F_sub', cartanBracket, kBracket, neg_zero, zpow_zero, one_smul, one_smul]

/-- `E_i [K_i; a] = [K_i; a - 2] E_i`. -/
theorem E_mul_cartanBracket (i : I) (a : ℤ) :
    Uq.E k q R i * cartanBracket k q R i a = cartanBracket k q R i (a - 2) * Uq.E k q R i :=
  KBinomial.E_mul_kBracket (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _) (Uq.K_root_mul_E q R i) a

/-- `[K_i; a] F_i = F_i [K_i; a - 2]`. -/
theorem cartanBracket_mul_F (i : I) (a : ℤ) :
    cartanBracket k q R i a * Uq.F k q R i = Uq.F k q R i * cartanBracket k q R i (a - 2) :=
  KBinomial.kBracket_mul_F (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _) (Uq.K_root_mul_F q R i) a

/-- For `q_i ^ 2 ≠ 1` the multiple of `[K_i; a]` by `q_i - q_i⁻¹` is
`q_i ^ a K_i - q_i ^ (-a) K_i⁻¹`. -/
theorem sub_smul_cartanBracket (i : I) (a : ℤ)
    (h : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹ ≠ 0) :
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹) • cartanBracket k q R i a =
      ((q ^ C.d i : kˣ) : k) ^ a • Uq.K k q R (R.root i) -
        ((q ^ C.d i : kˣ) : k) ^ (-a) • Uq.K k q R (-R.root i) := by
  rw [cartanBracket, kBracket, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The counit sends `[K_i; a]` to the quantum integer `[a]` at `q_i`. -/
theorem counit_cartanBracket (i : I) (a : ℤ)
    (h : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹ ≠ 0) :
    Uq.counit k q R (cartanBracket k q R i a) = qInt (q ^ C.d i) a := by
  rw [cartanBracket, map_kBracket, Uq.counit_K, Uq.counit_K, kBracket, ← sub_smul, smul_smul,
    smul_eq_mul, mul_one, qInt_eq_div _ h, div_eq_inv_mul]

/-- In the restricted quantum group `[K_i; a]` is the binomial element `[K_i; a choose 1]`. -/
theorem kBinomial_one (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (i : I) (a : ℤ) :
    ∃ h : cartanBracket (RatFunc ℚ) (genericParameter ℚ) R i a ∈ Uq.lusztigForm ℤ ℚ R,
      RestrictedUq.kBinomial R B ζ i a 1 = RestrictedUq.ofLusztigForm R B ζ ⟨_, h⟩ := by
  have h := Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') a 1
  have e : kBinom (genericParameter ℚ ^ C.d i) (Uq.K _ (genericParameter ℚ) R (R.root i))
      (Uq.K _ (genericParameter ℚ) R (-R.root i)) a 1 =
      cartanBracket (RatFunc ℚ) (genericParameter ℚ) R i a := by
    simp [kBinom, cartanBracket]
  exact ⟨e ▸ h, congrArg (RestrictedUq.ofLusztigForm R B ζ) (Subtype.ext e)⟩

end Published3.CartanBracketSanity
