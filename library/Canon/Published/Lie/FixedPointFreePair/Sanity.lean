/-
Tests of the fixed-point-free pairs of automorphisms of a Lie algebra.
-/
import Canon.Published.Lie.FixedPointFreePair
import Canon.Lemmas.Links.Lie.Abelian
import Canon.Lemmas.Links.Lie.FiniteOrder
import Canon.Published.Lie.FixedPointFreePair.Witnesses.ClockShift

/-!
# Fixed-point-free pairs of automorphisms: examples and first properties

The conjugations by the clock and shift matrices are a fixed-point-free pair of automorphisms of
`sl n`, the pair of the elliptic solutions of the classical Yang-Baxter equation.  Each of the
conditions fails in an example in which the others hold.
-/

namespace Published.Lie

open LieAlgebra.SpecialLinear

section ClockShift

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {ε : Kˣ}

/-- The powers of the conjugation by the clock matrix. -/
theorem clock_pow_apply (k : ℕ) (x : sl (ZMod n) K) (i j : ZMod n) :
    (((slConj (clock n ε)).toLinearEquiv ^ k) x : Matrix (ZMod n) (ZMod n) K) i j =
      (ε ^ i.val) ^ k * (x : Matrix (ZMod n) (ZMod n) K) i j * (((ε⁻¹ : Kˣ) : K) ^ j.val) ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearEquiv.mul_apply, ih]
    have := slConj_clock_apply ε x i j
    simp only [LieEquiv.coe_toLinearEquiv] at this ⊢
    rw [this]
    ring

/-- The powers of the conjugation by the shift matrix. -/
theorem shift_pow_apply (k : ℕ) (x : sl (ZMod n) K) (i j : ZMod n) :
    (((slConj (shift K n)).toLinearEquiv ^ k) x : Matrix (ZMod n) (ZMod n) K) i j =
      (x : Matrix (ZMod n) (ZMod n) K) (i + k) (j + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearEquiv.mul_apply, ih]
    have := slConj_shift_apply x (i + k) (j + k)
    simp only [LieEquiv.coe_toLinearEquiv] at this ⊢
    rw [this, Nat.cast_succ, add_assoc, add_assoc]

/-- Conjugation by the clock matrix and by the shift matrix, for a primitive root of unity of order
`n`, are a fixed-point-free pair of automorphisms of `sl n`. -/
theorem isFixedPointFreePair_clock_shift (hε : IsPrimitiveRoot ε n) :
    IsFixedPointFreePair (slConj (clock n ε)) (slConj (shift K n)) where
  comm x := by
    have key : ∀ {η : Kˣ}, η ^ n = 1 → ∀ i : ZMod n, η ^ (i + 1).val = η ^ i.val * η :=
      fun hη i => by
        rw [← pow_succ]
        refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) hη
        simp
    have h1 := key hε.pow_eq_one
    have h2 := key (η := ε⁻¹) (by rw [inv_pow, hε.pow_eq_one, inv_one])
    ext i j
    simp only [slConj_clock_apply, slConj_shift_apply, ← Units.val_pow_eq_pow_val, h1, h2]
    simp
    field_simp
  isOfFinOrder_left := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, ?_⟩
    ext x i j
    have key : ∀ {η : Kˣ}, η ^ n = 1 → ∀ a : ℕ, ((η : K) ^ a) ^ n = 1 := fun {η} hη a => by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hη,
        one_pow, Units.val_one]
    rw [clock_pow_apply, key hε.pow_eq_one, key (by rw [inv_pow, hε.pow_eq_one, inv_one])]
    simp
  isOfFinOrder_right := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, ?_⟩
    ext x i j
    rw [shift_pow_apply]
    simp
  eq_zero x h1 h2 := by
    have hoff : ∀ i j, i ≠ j → (x : Matrix (ZMod n) (ZMod n) K) i j = 0 := fun i j hij => by
      by_contra hx
      refine hij (ZMod.val_injective n (hε.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) ?_))
      have h := slConj_clock_apply ε x i j
      rw [h1, mul_right_comm, eq_comm, mul_eq_right₀ hx] at h
      ext
      simpa [mul_inv_eq_one₀] using h
    have hdiag : ∀ k : ℕ, (x : Matrix (ZMod n) (ZMod n) K) k k =
        (x : Matrix (ZMod n) (ZMod n) K) 0 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := slConj_shift_apply x (k : ZMod n) k
        rw [h2] at h
        rw [← ih, h, Nat.cast_succ]
    have hn : (n : K) ≠ 0 :=
      ((IsPrimitiveRoot.coe_units_iff.2 hε).neZero').out
    have h0 : (x : Matrix (ZMod n) (ZMod n) K) 0 0 = 0 := by
      have h : Matrix.trace (x : Matrix (ZMod n) (ZMod n) K) = 0 := x.2
      have h' : ∀ i : ZMod n, (x : Matrix (ZMod n) (ZMod n) K) i i =
          (x : Matrix (ZMod n) (ZMod n) K) 0 0 := fun i => by
        simpa using hdiag i.val
      simpa [Matrix.trace, h', hn] using h
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [h0] using hdiag i.val
    · simpa using hoff i j hij

end ClockShift

section Properties

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  {A B : L ≃ₗ⁅R⁆ L}

/-- The order of the two automorphisms does not matter. -/
theorem isFixedPointFreePair_comm : IsFixedPointFreePair A B ↔ IsFixedPointFreePair B A :=
  ⟨fun h => ⟨fun x => (h.comm x).symm, h.isOfFinOrder_right, h.isOfFinOrder_left,
      fun x h1 h2 => h.eq_zero x h2 h1⟩,
    fun h => ⟨fun x => (h.comm x).symm, h.isOfFinOrder_right, h.isOfFinOrder_left,
      fun x h1 h2 => h.eq_zero x h2 h1⟩⟩

/-- An isomorphism of Lie algebras carries fixed-point-free pairs to fixed-point-free pairs. -/
theorem isFixedPointFreePair_conj (h : IsFixedPointFreePair A B) (e : L ≃ₗ⁅R⁆ L') :
    IsFixedPointFreePair ((e.symm.trans A).trans e) ((e.symm.trans B).trans e) := by
  have key : ∀ (C : L ≃ₗ⁅R⁆ L) (k : ℕ) (x : L'),
      (((e.symm.trans C).trans e).toLinearEquiv ^ k) x =
        e ((C.toLinearEquiv ^ k) (e.symm x)) := fun C k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun x => by simp [pow_succ, LinearEquiv.mul_apply, ih]
  have fin : ∀ C : L ≃ₗ⁅R⁆ L, IsOfFinOrder C.toLinearEquiv →
      IsOfFinOrder ((e.symm.trans C).trans e).toLinearEquiv := fun C hC => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hC
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by ext x; simp [key, h1]⟩
  refine ⟨fun x => by simp [h.comm], fin A h.isOfFinOrder_left, fin B h.isOfFinOrder_right,
    fun x h1 h2 => ?_⟩
  have h := h.eq_zero (e.symm x) (by rw [← e.symm_apply_apply (A _)]; exact congrArg _ h1)
    (by rw [← e.symm_apply_apply (B _)]; exact congrArg _ h2)
  simpa using congrArg e h

/-- The identity and the identity are not a fixed-point-free pair, unless the Lie algebra is
zero. -/
theorem isFixedPointFreePair_refl_iff :
    IsFixedPointFreePair (LieEquiv.refl : L ≃ₗ⁅R⁆ L) LieEquiv.refl ↔ Subsingleton L :=
  ⟨fun h => subsingleton_of_forall_eq 0 fun x => h.eq_zero x rfl rfl,
    fun _ => ⟨fun _ => rfl, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, Subsingleton.elim _ _⟩,
      isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩

end Properties

section Killing

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L] {A B : L ≃ₗ⁅K⁆ L}

/-- On a semisimple complex Lie algebra of finite dimension, and in particular on a simple one, two
commuting automorphisms that fix no common nonzero vector have finite order by themselves. -/
theorem isFixedPointFreePair_iff_of_isKilling :
    IsFixedPointFreePair A B ↔
      (∀ x, A (B x) = B (A x)) ∧ ∀ x, A x = x → B x = x → x = 0 :=
  ⟨fun h => ⟨h.comm, h.eq_zero⟩, fun h =>
    have h' := Links.CommutingPair.isOfFinOrder_of_forall_eq_zero h.1 h.2
    ⟨h.1, h'.1, h'.2, h.2⟩⟩

end Killing

section Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Multiplication by `2` on the abelian Lie algebra `ℚ` has infinite order. -/
theorem not_isOfFinOrder_two :
    ¬IsOfFinOrder (ofLinearEquiv (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero)).toLinearEquiv :=
  fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have key : ∀ k : ℕ, ((ofLinearEquiv (LinearEquiv.smulOfNeZero ℚ ℚ 2
        two_ne_zero)).toLinearEquiv ^ k) 1 = (2 : ℚ) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih]; simp [pow_succ']
    have h2 : (2 : ℚ) ^ n = 1 := (key n).symm.trans (by rw [h1]; rfl)
    exact absurd h2 (one_lt_pow₀ one_lt_two hn.ne').ne'

/-- Multiplication by `2` and the change of sign are not a fixed-point-free pair of automorphisms of
the abelian Lie algebra `ℚ`, since the first has infinite order. -/
theorem not_isFixedPointFreePair_two_neg :
    ¬IsFixedPointFreePair (ofLinearEquiv (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero))
      (ofLinearEquiv (LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ)) :=
  fun h => not_isOfFinOrder_two h.isOfFinOrder_left

/-- The change of sign and multiplication by `2` are not a fixed-point-free pair either. -/
theorem not_isFixedPointFreePair_neg_two :
    ¬IsFixedPointFreePair (ofLinearEquiv (LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ))
      (ofLinearEquiv (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero)) :=
  fun h => not_isOfFinOrder_two h.isOfFinOrder_right

/-- The exchange of the coordinates and the change of sign of one coordinate have finite order and
no common fixed vector in the abelian Lie algebra `ℚ × ℚ`, but they do not commute. -/
theorem not_isFixedPointFreePair_swap :
    ¬IsFixedPointFreePair (ofLinearEquiv (LinearEquiv.prodComm ℚ ℚ ℚ))
      (ofLinearEquiv ((LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ))) := fun h => by
  have h1 := h.comm (1, 0)
  norm_num at h1

end Abelian

end Published.Lie
