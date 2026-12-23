/-
Tests for the Gaussian representations of the braid groups.
-/
import Canon.Published2.GaussianBraid
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the Gaussian representations of the braid groups

The images of the generators for `m = 2` and `m = 3`, and their action by conjugation on the
elements from which the representation is built.  Examples are the representation of three strands
by the Pauli matrices for `m = 2`, and for odd `m` the operators on the functions on `(ℤ/m)ⁿ` that
shift and modulate two neighbouring places.
-/

namespace Published2.GaussianBraid.Sanity

open Braid.BraidGroup

variable {A : Type*} [Ring A] [Algebra ℂ A] {m n : ℕ} {q : ℂ}

/-! ### Values -/

/-- For `m = 2` the image of a generator is `(1 + q u) / √2`. -/
theorem representation_two (hq : IsPrimitiveRoot q (if Even 2 then 2 * 2 else 2))
    {u : Fin (n - 1) → A} (hu : ∀ i, u i ^ 2 = 1)
    (hnext : ∀ i j, i.val + 1 = j.val → u i * u j = q ^ 2 • (u j * u i))
    (hfar : ∀ i j, i.val + 2 ≤ j.val → u i * u j = u j * u i) (i : Fin (n - 1)) :
    (representation hq hu hnext hfar (σ i) : A) = ((√2 : ℝ) : ℂ)⁻¹ • (1 + q • u i) := by
  rw [representation, lift_σ]
  simp [generatorImage, BraidRep.quadraticSum, Finset.sum_range_succ]

/-- For `m = 3` the image of a generator is `(1 + q u + q u²) / √3`, since `q ^ 4 = q`. -/
theorem representation_three (hq : IsPrimitiveRoot q (if Even 3 then 2 * 3 else 3))
    {u : Fin (n - 1) → A} (hu : ∀ i, u i ^ 3 = 1)
    (hnext : ∀ i j, i.val + 1 = j.val → u i * u j = q ^ 2 • (u j * u i))
    (hfar : ∀ i j, i.val + 2 ≤ j.val → u i * u j = u j * u i) (i : Fin (n - 1)) :
    (representation hq hu hnext hfar (σ i) : A) =
      ((√3 : ℝ) : ℂ)⁻¹ • (1 + q • u i + q • u i ^ 2) := by
  have h3 : q ^ 3 = 1 := by
    rw [if_neg (by decide)] at hq
    exact hq.pow_eq_one
  have h4 : q ^ 4 = q := by rw [pow_succ, h3, one_mul]
  rw [representation, lift_σ]
  simp [generatorImage, BraidRep.quadraticSum, Finset.sum_range_succ, h4]

/-! ### Conjugation -/

/-- Conjugation by the image of a generator multiplies the element of the next generator by the one
of the generator, up to the factor `q`. -/
theorem mul_representation [NeZero m] (hq : IsPrimitiveRoot q (if Even m then 2 * m else m))
    {u : Fin (n - 1) → A} (hu : ∀ i, u i ^ m = 1)
    (hnext : ∀ i j, i.val + 1 = j.val → u i * u j = q ^ 2 • (u j * u i))
    (hfar : ∀ i j, i.val + 2 ≤ j.val → u i * u j = u j * u i) {i j : Fin (n - 1)}
    (h : i.val + 1 = j.val) :
    u j * representation hq hu hnext hfar (σ i) =
      q • (representation hq hu hnext hfar (σ i) * u j * u i) := by
  have h1 := BraidRep.isPrimitiveRoot_sq hq
  rw [representation, lift_σ]
  change u j * _ • _ = q • (_ • _ * u j * u i)
  rw [mul_smul_comm, ← BraidRep.smul_quadraticSum_mul_mul (by rw [pow_mul, h1.1.pow_eq_one]) h1.2
    (hu i) (hnext i j h), smul_mul_assoc, smul_mul_assoc, smul_comm]

/-! ### Examples -/

/-- The Pauli matrices `X` and `Z` give a representation of the braid group on three strands for
`m = 2` and `q = i`, that of four Ising anyons. -/
theorem exists_representation_pauli :
    ∃ ρ : Braid.BraidGroup 3 →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (ρ (σ (0 : Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((√2 : ℝ) : ℂ)⁻¹ • !![1, Complex.I; Complex.I, 1] ∧
      (ρ (σ (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((√2 : ℝ) : ℂ)⁻¹ • !![1 + Complex.I, 0; 0, 1 - Complex.I] := by
  have hq : IsPrimitiveRoot Complex.I (if Even 2 then 2 * 2 else 2) := by
    rw [if_pos even_two]
    exact Complex.isPrimitiveRoot_I
  let u : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![1, 0; 0, -1]]
  have hu : ∀ i, u i ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp [u, pow_succ, Matrix.one_fin_two]
  have hnext : ∀ i j : Fin (3 - 1), i.val + 1 = j.val →
      u i * u j = Complex.I ^ 2 • (u j * u i) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h
    simp [u]
  have hfar : ∀ i j : Fin (3 - 1), i.val + 2 ≤ j.val → u i * u j = u j * u i := by
    intro i j h
    omega
  refine ⟨representation hq hu hnext hfar, (representation_two hq hu hnext hfar 0).trans ?_,
    (representation_two hq hu hnext hfar 1).trans ?_⟩ <;>
  · congr 1
    simp [u, Matrix.one_fin_two, sub_eq_add_neg]

section ClockShift

variable {R : Type*} [CommRing R]

/-- The operator on the functions on `(ℤ/m)ⁿ⁺¹` that shifts the places `i` and `i + 1` by one and
multiplies by the value of a character `χ` at the difference of their coordinates. -/
def clockShift (χ : AddChar (ZMod m) R) {n : ℕ} (i : Fin n) :
    Module.End R ((Fin (n + 1) → ZMod m) → R) where
  toFun f x := χ (x i.castSucc - x i.succ) *
    f fun k => if k = i.castSucc ∨ k = i.succ then x k - 1 else x k
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

/-- The powers of the operator shift by several steps. -/
theorem clockShift_pow_apply (χ : AddChar (ZMod m) R) {n : ℕ} (i : Fin n) (k : ℕ)
    (f : (Fin (n + 1) → ZMod m) → R) (x : Fin (n + 1) → ZMod m) :
    (clockShift χ i ^ k) f x = χ (x i.castSucc - x i.succ) ^ k *
      f fun l => if l = i.castSucc ∨ l = i.succ then x l - k else x l := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change χ _ * (clockShift χ i ^ k) f _ = _
    rw [ih, ← mul_assoc, pow_succ']
    congr 2
    · simp
    · funext l
      by_cases h : l = i.castSucc ∨ l = i.succ <;> simp [h, sub_sub, add_comm]

/-- The operators have order `m`. -/
theorem clockShift_pow (χ : AddChar (ZMod m) R) {n : ℕ} (i : Fin n) : clockShift χ i ^ m = 1 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [clockShift_pow_apply, ← AddChar.map_nsmul_eq_pow]
  simp

/-- The operators of neighbouring pairs of places commute up to a factor. -/
theorem clockShift_next (χ : AddChar (ZMod m) R) {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    clockShift χ i * clockShift χ j = χ (-1) ^ 2 • (clockShift χ j * clockShift χ i) := by
  have e : j.castSucc = i.succ := Fin.ext h.symm
  have n1 : j.succ ≠ i.castSucc := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n2 : j.succ ≠ i.succ := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n3 : i.castSucc ≠ i.succ := fun h' => by have := congrArg Fin.val h'; simp at this
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [clockShift, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, e, n1, n2, n3, n1.symm, n2.symm, n3.symm,
    or_false, or_true, if_true, if_false, or_self]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, pow_two, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  · ring
  · funext k
    by_cases h1 : k = i.castSucc
    · simp [h1, n1.symm, n3]
    by_cases h2 : k = i.succ
    · simp [h2]
    · simp [h1, h2]

/-- The operators of pairs of places that are apart commute. -/
theorem clockShift_far (χ : AddChar (ZMod m) R) {n : ℕ} {i j : Fin n} (h : i.val + 2 ≤ j.val) :
    clockShift χ i * clockShift χ j = clockShift χ j * clockShift χ i := by
  have n1 : j.succ ≠ i.castSucc := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n2 : j.succ ≠ i.succ := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n3 : j.castSucc ≠ i.castSucc := fun h' => by
    have := congrArg Fin.val h'; simp at this; omega
  have n4 : j.castSucc ≠ i.succ := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [clockShift, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, n1, n2, n3, n4,
    n1.symm, n2.symm, n3.symm, n4.symm, or_self, if_false]
  rw [mul_left_comm]
  congr 3
  funext k
  by_cases h1 : k = i.castSucc ∨ k = i.succ
  · have h2 : ¬ (k = j.castSucc ∨ k = j.succ) := by
      rintro (h2 | h2) <;> rcases h1 with h1 | h1
      exacts [n3 (h2.symm.trans h1), n4 (h2.symm.trans h1), n1 (h2.symm.trans h1),
        n2 (h2.symm.trans h1)]
    simp [h1, h2]
  · simp [h1]

end ClockShift

/-- **The metaplectic representation** for odd `m`: the operators that shift and modulate two
neighbouring places give a representation of the braid group on `n + 1` strands by operators on the
functions on `(ℤ/m)ⁿ⁺¹`. -/
theorem exists_representation_clockShift [NeZero m] (hm : Odd m) {χ : AddChar (ZMod m) ℂ}
    (hχ : IsPrimitiveRoot (χ 1) m) (n : ℕ) :
    ∃ ρ : Braid.BraidGroup (n + 1) →* (Module.End ℂ ((Fin (n + 1) → ZMod m) → ℂ))ˣ, ∀ i : Fin n,
      (ρ (σ (n := n + 1) i) : Module.End ℂ ((Fin (n + 1) → ZMod m) → ℂ)) =
        ((√m : ℝ) : ℂ)⁻¹ • ∑ j ∈ Finset.range m, χ (-1) ^ j ^ 2 • clockShift χ i ^ j := by
  have hq : IsPrimitiveRoot (χ (-1)) (if Even m then 2 * m else m) := by
    rw [if_neg (Nat.not_even_iff_odd.2 hm), AddChar.map_neg_eq_inv]
    exact hχ.inv
  exact ⟨representation (n := n + 1) hq (clockShift_pow χ) (fun _ _ => clockShift_next χ)
    (fun _ _ => clockShift_far χ), fun i => congrArg Units.val (lift_σ (n := n + 1) _ _ _ i)⟩

end Published2.GaussianBraid.Sanity
