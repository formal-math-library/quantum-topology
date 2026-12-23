import Canon.Published.PointedBraided.CyclicCocycle
import Canon.Published.PointedBraided.ExternalProduct
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the abelian 3-cocycles of the cyclic modular categories

* With `ζ = exp(2πik/n)` the twist of the class of `j` is `exp(2πikj²/n)`.
* The graded vector spaces of the cocycle form a modular category exactly when `ζ ^ 2` has order
  `n`. For `ζ = exp(2πik/n)` and odd `n` this means that `k` is prime to `n`.
* For coprime `M` and `N` the category of `ℤ/MN` is the product of a category of `ℤ/N` and a
  category of `ℤ/M`. Multiplication by `m` on `ℤ/n` changes `ζ` into `ζ ^ (m ^ 2)`.
* For `n = 2` and `ζ = -1` the category is that of super vector spaces. The semion is not of this
  kind.
* The cocycle is that of `groupCohomology.mulAbelianCocycles₃.cyclic` with trivial associator.
-/

namespace Published.PointedBraided.CyclicCocycleSanity

open groupCohomology TensorCat TensorCat.VecG

section General

variable {A : Type*} [CommGroup A] (n : ℕ) [NeZero n] (ζ : A) (hζ : ζ ^ n = 1)

/-- The associator is trivial. -/
theorem cyclicCocycle_assoc (i j l : Multiplicative (ZMod n)) :
    (cyclicCocycle n ζ hζ).1.1 i j l = 1 :=
  rfl

/-- The braiding of the classes of the integers `i` and `j` is `ζ ^ (i * j)`. -/
theorem cyclicCocycle_braid (i j : ℤ) :
    (cyclicCocycle n ζ hζ).1.2 (.ofAdd i) (.ofAdd j) = ζ ^ (i * j) := by
  change ζ ^ ((i : ZMod n) * (j : ZMod n)).val = _
  rw [← Int.cast_mul, ← zpow_natCast, ZMod.val_intCast, ← zpow_eq_zpow_emod' _ hζ]

/-- The quadratic form is `q(j) = ζ ^ (j ^ 2)`. -/
theorem cyclicCocycle_quadratic (j : ℤ) :
    (cyclicCocycle n ζ hζ).1.2 (.ofAdd j) (.ofAdd j) = ζ ^ j ^ 2 := by
  rw [cyclicCocycle_braid, sq]

/-- The cocycle is the cyclic abelian 3-cocycle of `ζ`, whose associator is trivial since
`ζ ^ n = 1`. -/
theorem cyclicCocycle_eq_cyclic (h₁ : ζ ^ (2 * n) = 1) (h₂ : ζ ^ (n * n) = 1) :
    cyclicCocycle n ζ hζ = mulAbelianCocycles₃.cyclic ζ h₁ h₂ := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact funext fun a => funext fun b => funext fun c => (cyclicAssoc_eq_one ζ hζ a b c).symm
  · funext a b
    change ζ ^ (a.toAdd * b.toAdd).val = ζ ^ (a.toAdd.val * b.toAdd.val)
    rw [ZMod.val_mul, ← pow_eq_pow_mod _ hζ]

/-- Multiplication by `m` carries the cocycle of `ζ` to the cocycle of `ζ ^ (m ^ 2)`. -/
theorem cyclicCocycle_multiple (m i j : ℤ) (hm : (ζ ^ m ^ 2) ^ n = 1) :
    (cyclicCocycle n ζ hζ).1.2 (.ofAdd ((m * i : ℤ) : ZMod n)) (.ofAdd ((m * j : ℤ) : ZMod n)) =
      (cyclicCocycle n (ζ ^ m ^ 2) hm).1.2 (.ofAdd i) (.ofAdd j) := by
  rw [cyclicCocycle_braid, cyclicCocycle_braid, ← zpow_mul]
  congr 1
  ring

end General

section Product

variable {A : Type*} [CommGroup A] (M N : ℕ) [NeZero M] [NeZero N] (ζ : A)

/-- Along `(a, b) ↦ a * M + b * N` the cocycle of `ζ` on `ℤ/MN` is the external product of the
cocycle of `ζ ^ (M ^ 2)` on `ℤ/N` and the cocycle of `ζ ^ (N ^ 2)` on `ℤ/M`. -/
theorem cyclicCocycle_mul (hζ : ζ ^ (M * N) = 1) (hM : (ζ ^ M ^ 2) ^ N = 1)
    (hN : (ζ ^ N ^ 2) ^ M = 1) (a b a' b' : ℤ) :
    (cyclicCocycle (M * N) ζ hζ).1.2 (.ofAdd ((a * M + b * N : ℤ) : ZMod (M * N)))
        (.ofAdd ((a' * M + b' * N : ℤ) : ZMod (M * N))) =
      (externalProduct (cyclicCocycle N (ζ ^ M ^ 2) hM) (cyclicCocycle M (ζ ^ N ^ 2) hN)).1.2
        (.ofAdd a, .ofAdd b) (.ofAdd a', .ofAdd b') := by
  have hζ' : ζ ^ ((M : ℤ) * N) = 1 := by exact_mod_cast hζ
  change _ = (cyclicCocycle N (ζ ^ M ^ 2) hM).1.2 (.ofAdd a) (.ofAdd a') *
    (cyclicCocycle M (ζ ^ N ^ 2) hN).1.2 (.ofAdd b) (.ofAdd b')
  rw [cyclicCocycle_braid, cyclicCocycle_braid, cyclicCocycle_braid, ← zpow_natCast ζ (M ^ 2),
    ← zpow_natCast ζ (N ^ 2), ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← mul_one (ζ ^ (_ + _)), ← one_zpow (a * b' + b * a'), ← hζ', ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

end Product

section Modular

variable {k : Type*} [Field k] (n : ℕ) [NeZero n] (ζ : kˣ) (hζ : ζ ^ n = 1)

/-- The graded vector spaces of the cocycle form a modular category exactly when `ζ ^ 2` has
order `n`. -/
theorem isModular_cyclicCocycle_iff :
    IsModular k (twist (cyclicCocycle n ζ hζ)) ↔ orderOf (ζ ^ 2) = n := by
  rw [cyclicCocycle_eq_cyclic n ζ hζ (by rw [mul_comm, pow_mul, hζ, one_pow])
    (by rw [pow_mul, hζ, one_pow])]
  exact isModular_twist_cyclic_iff ζ _ _

include hζ in
/-- For even `n` the category is never modular. -/
theorem not_isModular_of_even (hn : Even n) : ¬ IsModular k (twist (cyclicCocycle n ζ hζ)) := by
  obtain ⟨m, hm⟩ := hn
  rw [isModular_cyclicCocycle_iff]
  intro h
  have h₁ : orderOf (ζ ^ 2) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, two_mul, ← hm, hζ]
  have := NeZero.ne n
  have := Nat.le_of_dvd (by lia) h₁
  lia

/-- The twist of the simple object of the class `j` is `ζ ^ (j ^ 2)`. -/
theorem twistScalar_cyclicCocycle (j : ℤ) :
    twistScalar k (twist (cyclicCocycle n ζ hζ)) (single k _ (.ofAdd (j : ZMod n))) =
      (ζ ^ j ^ 2 : kˣ) := by
  rw [twistScalar_twist_single, cyclicCocycle_quadratic]

end Modular

section Complex

open Complex

/-- The root of unity `exp(2πik/n)`. -/
noncomputable def root (n k : ℕ) : ℂˣ :=
  Units.mk0 (exp (2 * Real.pi * I * (k / n))) (exp_ne_zero _)

theorem root_zpow (n k : ℕ) (j : ℤ) :
    ((root n k ^ j : ℂˣ) : ℂ) = exp (2 * Real.pi * I * (k * j / n)) := by
  rw [Units.val_zpow_eq_zpow_val, root, Units.val_mk0, ← exp_int_mul]
  congr 1
  ring

variable (n k : ℕ) [NeZero n]

theorem root_pow : root n k ^ n = 1 := by
  refine Units.ext ?_
  have h := root_zpow n k n
  rw [zpow_natCast, Int.cast_natCast,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n))] at h
  rw [h, Units.val_one, exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

/-- For `ζ = exp(2πik/n)` the quadratic form is `q(j) = exp(2πikj²/n)`. -/
theorem cyclicCocycle_root (j : ℤ) :
    ((cyclicCocycle n (root n k) (root_pow n k)).1.2 (.ofAdd (j : ZMod n)) (.ofAdd (j : ZMod n)) :
      ℂ) = exp (2 * Real.pi * I * (k * j ^ 2 / n)) := by
  rw [cyclicCocycle_quadratic, root_zpow, Int.cast_pow]

/-- For odd `n` and `ζ = exp(2πik/n)` the category is modular exactly when `k` is prime to
`n`. -/
theorem isModular_root_iff (hn : Odd n) :
    IsModular ℂ (twist (cyclicCocycle n (root n k) (root_pow n k))) ↔ k.Coprime n := by
  have h := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hr : ((root n k ^ 2 : ℂˣ) : ℂ) = exp (2 * Real.pi * I / n) ^ (2 * k) := by
    rw [← exp_nat_mul, ← zpow_natCast, root_zpow]
    congr 1
    push_cast
    ring
  rw [isModular_cyclicCocycle_iff, ← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_units_iff,
    hr, h.pow_iff_coprime (Nat.pos_of_neZero n), Nat.coprime_mul_iff_left,
    and_iff_right (Nat.coprime_two_left.2 hn)]

end Complex

section Two

/-- For `n = 2` and `ζ = -1` the braiding of the nontrivial class with itself is `-1`. -/
theorem cyclicCocycle_fermion :
    (cyclicCocycle 2 (-1 : ℤˣ) (by decide)).1.2 (.ofAdd 1) (.ofAdd 1) = -1 := by
  decide

/-- The category of `n = 2` and `ζ = -1` is that of super vector spaces. -/
theorem cyclicCocycle_two (k : Type*) [CommRing k] :
    cyclicCocycle 2 (-1 : kˣ) (by norm_num) = sVecCocycle k := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext a b
  change (-1 : kˣ) ^ (a.toAdd * b.toAdd).val = zsign k (a.toAdd * b.toAdd)
  obtain h | h : a.toAdd * b.toAdd = 0 ∨ a.toAdd * b.toAdd = 1 := by decide +revert
  · rw [h, zsign_zero, ZMod.val_zero, pow_zero]
  · rw [h, zsign_one, ZMod.val_one, pow_one]

/-- The semion is not the category of an element `ζ` with `ζ ^ 2 = 1`. -/
theorem semion_ne_cyclicCocycle (ζ : ℂˣ) (hζ : ζ ^ 2 = 1) : semion ≠ cyclicCocycle 2 ζ hζ := by
  intro h
  have h₁ := isModular_semion
  rw [h] at h₁
  exact not_isModular_of_even 2 ζ hζ even_two h₁

end Two

end Published.PointedBraided.CyclicCocycleSanity
