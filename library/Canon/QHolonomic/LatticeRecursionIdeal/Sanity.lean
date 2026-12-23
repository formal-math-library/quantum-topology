import Canon.QHolonomic.LatticeRecursionIdeal
import Canon.Lemmas.QHolonomic.Action
import Mathlib

/-!
# Tests for the recursion ideal of a discrete function on `ℕ ^ r` or `ℤ ^ r`

* The action: `Q i` multiplies the value at `n` by `χ (n i)` and `E i` shifts the `i`-th
  variable; an operator is in the recursion ideal exactly when it sends the function to zero at
  every point; the ideal is everything exactly for the zero function.
* Functions on `ℕ ^ r`: there is exactly one homomorphism `χ` with `χ 1 = q`, namely
  `n ↦ q ^ n`, and the ideal is the recursion ideal `QHolonomic.recursionIdeal` of the functions
  on `ℕ ^ r`.
* Functions on `ℤ ^ r`: there is exactly one homomorphism `χ` with `χ 1 = q`, namely
  `n ↦ q ^ n`, so `Q i` multiplies by `q ^ n i` for every integer `n i`.
* Recursions: `E - q` kills `n ↦ q ^ n • m` on `ℤ`, and over `ℤ[q, q⁻¹]` it kills `n ↦ q ^ n`;
  `Q i - 1` kills every function supported on `n i = 0`.
* The two domains differ: `E` kills the function on `ℕ` that is `m` at `0` and zero elsewhere, and
  does not kill the function on `ℤ` with the same description.
* Over `ℚ` with `q = 2`: the function `n ↦ 2 ^ n` on `ℤ` is killed by `E - 2` and not by `E - 1`;
  the function that is `1` at `3` and zero elsewhere is killed by `Q - 8` and not by `Q - 1`, and
  the function that is `1` at `-1` and zero elsewhere is killed by `Q - 1 / 2`.
-/

namespace QHolonomic.LatticeRecursionIdealTest

open LaurentPolynomial QWeylAlgebra

section General

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {N : Type*} [AddCommMonoid N]
  [One N] {M : Type*} [AddCommGroup M] [Module R M]

/-- The generator `Q i` multiplies the value at `n` by `χ (n i)`. -/
theorem latticeToEnd_Q_apply (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (i : ι) (f : (ι → N) → M) (n : ι → N) :
    latticeToEnd M q χ hχ (Q (q : R) i) f n = (χ (Multiplicative.ofAdd (n i)) : R) • f n := by
  rw [latticeToEnd, lift_Q]
  rfl

/-- The generator `E i` shifts the `i`-th variable by one. -/
theorem latticeToEnd_E_apply (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (i : ι) (f : (ι → N) → M) (n : ι → N) :
    latticeToEnd M q χ hχ (E (q : R) i) f n = f (n + Pi.single i 1) := by
  rw [latticeToEnd, lift_E]
  rfl

/-- An operator is in the recursion ideal exactly when it sends the function to a function that
vanishes at every point. -/
theorem mem_latticeRecursionIdeal_iff (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (f : (ι → N) → M) (P : QWeylAlgebra R (q : R) ι) :
    P ∈ latticeRecursionIdeal q χ hχ f ↔ ∀ n, latticeToEnd M q χ hχ P f n = 0 :=
  funext_iff

/-- The recursion ideal contains `1` exactly for the zero function. -/
theorem one_mem_latticeRecursionIdeal_iff (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (f : (ι → N) → M) :
    1 ∈ latticeRecursionIdeal q χ hχ f ↔ f = 0 := by
  change latticeToEnd M q χ hχ 1 f = 0 ↔ f = 0
  rw [map_one, Module.End.one_apply]

/-- A function supported on the points with `n i = 0` is killed by `Q i - 1`. -/
theorem Q_sub_one_mem (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (i : ι) (f : (ι → N) → M)
    (hf : ∀ n, n i ≠ 0 → f n = 0) :
    Q (q : R) i - 1 ∈ latticeRecursionIdeal q χ hχ f := by
  rw [mem_latticeRecursionIdeal_iff]
  intro n
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_Q_apply,
    Module.End.one_apply]
  by_cases hn : n i = 0
  · rw [hn, ofAdd_zero, map_one, Units.val_one, one_smul, sub_self]
  · rw [hf n hn, smul_zero, sub_zero]

end General

section Nat

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M]
  [Module R M]

/-- On `ℕ` the homomorphism is determined by `q`: it is `n ↦ q ^ n`. -/
theorem eq_powersHom (q : Rˣ) (χ : Multiplicative ℕ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) : χ = powersHom Rˣ q :=
  (Equiv.symm_apply_eq (powersHom Rˣ)).mp hχ

/-- On `ℕ` there is exactly one homomorphism `χ` with `χ 1 = q`. -/
theorem existsUnique_hom_nat (q : Rˣ) :
    ∃! χ : Multiplicative ℕ →* Rˣ, χ (Multiplicative.ofAdd 1) = q :=
  ⟨powersHom Rˣ q, pow_one q, fun χ hχ => eq_powersHom q χ hχ⟩

/-- For a function on `ℕ ^ r` the ideal is the recursion ideal of the functions on `ℕ ^ r`, in
which `Q i` multiplies by `q ^ n i`. -/
theorem latticeRecursionIdeal_nat (q : Rˣ) (χ : Multiplicative ℕ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (f : (ι → ℕ) → M) :
    latticeRecursionIdeal q χ hχ f = recursionIdeal (q : R) f := by
  have h : (latticeToEnd M q χ hχ : QWeylAlgebra R (q : R) ι →ₐ[R] _) = toEnd M (q : R) := by
    refine algHom_ext (fun i => ?_) (fun i => ?_)
    · ext g n
      rw [latticeToEnd_Q_apply, toEnd_Q_apply, eq_powersHom q χ hχ, powersHom_apply,
        toAdd_ofAdd, Units.val_pow_eq_pow_val]
    · ext g n
      rw [latticeToEnd_E_apply, toEnd_E_apply]
  ext P
  change latticeToEnd M q χ hχ P f = 0 ↔ toEnd M (q : R) P f = 0
  rw [h]

/-- On `ℕ` the operator `E` kills the function that is `m` at `0` and zero elsewhere. -/
theorem E_mem_of_nat (q : Rˣ) (χ : Multiplicative ℕ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (m : M) :
    E (q : R) () ∈ latticeRecursionIdeal q χ hχ
      (fun n : Unit → ℕ => if n () = 0 then m else 0) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro n
  rw [latticeToEnd_E_apply]
  simp

end Nat

section Int

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M]
  [Module R M]

/-- On `ℤ` the homomorphism is determined by `q`: it is `n ↦ q ^ n`. -/
theorem eq_zpowersHom (q : Rˣ) (χ : Multiplicative ℤ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) : χ = zpowersHom Rˣ q :=
  (Equiv.symm_apply_eq (zpowersHom Rˣ)).mp hχ

/-- On `ℤ` there is exactly one homomorphism `χ` with `χ 1 = q`. -/
theorem existsUnique_hom_int (q : Rˣ) :
    ∃! χ : Multiplicative ℤ →* Rˣ, χ (Multiplicative.ofAdd 1) = q :=
  ⟨zpowersHom Rˣ q, zpow_one q, fun χ hχ => eq_zpowersHom q χ hχ⟩

/-- For a function on `ℤ ^ r` the generator `Q i` multiplies the value at `n` by `q ^ n i`, for
every integer `n i`. -/
theorem latticeToEnd_Q_apply_int (q : Rˣ) (χ : Multiplicative ℤ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    latticeToEnd M q χ hχ (Q (q : R) i) f n = ((q ^ n i : Rˣ) : R) • f n := by
  rw [latticeToEnd_Q_apply, eq_zpowersHom q χ hχ, zpowersHom_apply, toAdd_ofAdd]

/-- On `ℤ` the function `n ↦ q ^ n • m` satisfies `f (n + 1) = q • f n`: the operator `E - q`
is in its recursion ideal. -/
theorem E_sub_q_mem (q : Rˣ) (χ : Multiplicative ℤ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (m : M) :
    E (q : R) () - algebraMap R _ (q : R) ∈ latticeRecursionIdeal q χ hχ
      (fun n : Unit → ℤ => ((q ^ n () : Rˣ) : R) • m) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro n
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_E_apply]
  simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same]
  rw [smul_smul, zpow_add_one, Units.val_mul, mul_comm, sub_self]

/-- On `ℤ` the operator `E` does not kill the function that is `m ≠ 0` at `0` and zero
elsewhere: its shift is `m` at `-1`. -/
theorem E_notMem_of_int (q : Rˣ) (χ : Multiplicative ℤ →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) {m : M} (hm : m ≠ 0) :
    E (q : R) () ∉ latticeRecursionIdeal q χ hχ
      (fun n : Unit → ℤ => if n () = 0 then m else 0) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro h
  have h1 := h fun _ => -1
  rw [latticeToEnd_E_apply] at h1
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  norm_num at h1
  exact hm h1

end Int

section Laurent

/-- The variable `q` of `ℤ[q, q⁻¹]` is a unit. -/
theorem exists_unit_eq_T : ∃ t : ℤ[T;T⁻¹]ˣ, (t : ℤ[T;T⁻¹]) = T 1 :=
  ⟨(isUnit_T 1).unit, rfl⟩

/-- Over `ℤ[q, q⁻¹]`, the function `n ↦ q ^ n` on `ℤ` is killed by `E - q`. -/
theorem E_sub_q_mem_laurent (t : ℤ[T;T⁻¹]ˣ) (ht : (t : ℤ[T;T⁻¹]) = T 1)
    (χ : Multiplicative ℤ →* ℤ[T;T⁻¹]ˣ) (hχ : χ (Multiplicative.ofAdd 1) = t) :
    E (t : ℤ[T;T⁻¹]) () - algebraMap ℤ[T;T⁻¹] _ (T 1) ∈
      latticeRecursionIdeal t χ hχ (fun n : Unit → ℤ => (T (n ()) : ℤ[T;T⁻¹])) := by
  have h := E_sub_q_mem t χ hχ (1 : ℤ[T;T⁻¹])
  have hf : (fun n : Unit → ℤ => ((t ^ n () : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (1 : ℤ[T;T⁻¹])) =
      fun n => T (n ()) := by
    funext n
    rw [smul_eq_mul, mul_one]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n ())
    · rw [hk, zpow_natCast, Units.val_pow_eq_pow_val, ht, T_pow, mul_one]
    · rw [hk, zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [Units.val_pow_eq_pow_val, ht, T_pow, mul_one, ← T_add, add_neg_cancel, T_zero]
  rw [hf] at h
  rw [← ht]
  exact h

end Laurent

section Rational

/-- Over `ℚ` with `q = 2`, the function `n ↦ 2 ^ n` on `ℤ` satisfies `f (n + 1) = 2 f n`: the
operator `E - 2` is in its recursion ideal. -/
theorem E_sub_two_mem_rat (χ : Multiplicative ℤ →* ℚˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) two_ne_zero) :
    E _ () - algebraMap ℚ _ 2 ∈
      latticeRecursionIdeal (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ
        (fun n : Unit → ℤ => (2 : ℚ) ^ n ()) := by
  have h := E_sub_q_mem (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ (1 : ℚ)
  have hf : (fun n : Unit → ℤ => ((Units.mk0 (2 : ℚ) two_ne_zero ^ n () : ℚˣ) : ℚ) • (1 : ℚ)) =
      fun n => (2 : ℚ) ^ n () := by
    funext n
    rw [smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [hf] at h
  exact h

/-- Over `ℚ` with `q = 2`, the function `n ↦ 2 ^ n` on `ℤ` is not killed by `E - 1`: it is not
constant. -/
theorem E_sub_one_notMem_rat (χ : Multiplicative ℤ →* ℚˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) two_ne_zero) :
    E _ () - 1 ∉
      latticeRecursionIdeal (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ
        (fun n : Unit → ℤ => (2 : ℚ) ^ n ()) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro h
  have h1 := h 0
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_E_apply] at h1
  simp only [Module.End.one_apply, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same] at h1
  norm_num at h1

/-- Over `ℚ` with `q = 2`, the operator `Q` multiplies the value at `n = 3` by `2 ^ 3`: the
function on `ℤ` that is `1` at `3` and zero elsewhere is killed by `Q - 8`. -/
theorem Q_sub_eight_mem_rat (χ : Multiplicative ℤ →* ℚˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) two_ne_zero) :
    Q _ () - algebraMap ℚ _ 8 ∈
      latticeRecursionIdeal (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ
        (fun n : Unit → ℤ => if n () = 3 then (1 : ℚ) else 0) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro n
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_Q_apply_int]
  simp only [Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n () = 3
  · rw [if_pos hn, hn, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    norm_num
  · rw [if_neg hn, mul_zero, mul_zero, sub_zero]

/-- Over `ℚ` with `q = 2`, the operator `Q` multiplies the value at `n = -1` by `2⁻¹`: the
function on `ℤ` that is `1` at `-1` and zero elsewhere is killed by `Q - 1 / 2`. -/
theorem Q_sub_half_mem_rat (χ : Multiplicative ℤ →* ℚˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) two_ne_zero) :
    Q _ () - algebraMap ℚ _ (1 / 2) ∈
      latticeRecursionIdeal (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ
        (fun n : Unit → ℤ => if n () = -1 then (1 : ℚ) else 0) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro n
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_Q_apply_int]
  simp only [Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n () = -1
  · rw [if_pos hn, hn, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    norm_num
  · rw [if_neg hn, mul_zero, mul_zero, sub_zero]

/-- Over `ℚ` with `q = 2`, the function on `ℤ` that is `1` at `3` and zero elsewhere is not
killed by `Q - 1`: at `3` the operator `Q` multiplies by `8`. -/
theorem Q_sub_one_notMem_rat (χ : Multiplicative ℤ →* ℚˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) two_ne_zero) :
    Q _ () - 1 ∉
      latticeRecursionIdeal (Units.mk0 (2 : ℚ) two_ne_zero) χ hχ
        (fun n : Unit → ℤ => if n () = 3 then (1 : ℚ) else 0) := by
  rw [mem_latticeRecursionIdeal_iff]
  intro h
  have h1 := h fun _ => 3
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, latticeToEnd_Q_apply_int,
    Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1
  simp only [Module.End.one_apply] at h1
  norm_num at h1

end Rational

end QHolonomic.LatticeRecursionIdealTest
