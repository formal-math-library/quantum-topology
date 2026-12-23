import Canon.Published3.Algebra.WeitzenbockDerivation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Tests for Weitzenböck derivations

* The powers of the derivation move the variables of one block and vanish after its size.
* The derivation is locally nilpotent.
* The discriminant of a binary quadratic form and the determinant of two vectors lie in the kernel.
-/

namespace Published3.WeitzenbockDerivationSanity

open MvPolynomial

section Semiring

variable {k : Type*} [CommSemiring k] {ι : Type*} {n : ι → ℕ}

/-- Value. The powers of the derivation on a variable: it moves through its block, of size `n i`, and
then vanishes. -/
theorem iterate_X (i : ι) (a : Fin (n i)) (m : ℕ) :
    (weitzenbockDerivation k n)^[m] (X ⟨i, a⟩) =
      if h : (a : ℕ) + m < n i then X ⟨i, ⟨a + m, h⟩⟩ else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : (a : ℕ) + m < n i
    · rw [dif_pos h, weitzenbockDerivation, mkDerivation_X]
      rfl
    · rw [dif_neg h, dif_neg (by omega), map_zero]

/-- A product of elements that powers of a derivation kill is killed by a power. -/
theorem iterate_mul_eq_zero {A : Type*} [CommSemiring A] [Algebra k A] (D : Derivation k A A) :
    ∀ (a b : ℕ) (f g : A), D^[a] f = 0 → D^[b] g = 0 → D^[a + b] (f * g) = 0 := by
  have h0 : ∀ m, D^[m] (0 : A) = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, map_zero, ih]
  have ha : ∀ m (x y : A), D^[m] (x + y) = D^[m] x + D^[m] y := fun m => by
    induction m with
    | zero => exact fun x y => rfl
    | succ m ih => exact fun x y => by simp only [Function.iterate_succ_apply, map_add, ih]
  intro a
  induction a with
  | zero =>
    intro b f g hf _
    rw [show f = 0 from hf, zero_mul, h0]
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro f g _ hg
      rw [show g = 0 from hg, mul_zero, h0]
    | succ b ihb =>
      intro f g hf hg
      rw [← add_assoc, Function.iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul, ha,
        ihb f (D g) hf hg, mul_comm, zero_add]
      have h := iha (b + 1) (D f) g hf hg
      rwa [show a + 1 + b = a + (b + 1) by omega]

/-- The derivation is locally nilpotent. -/
theorem exists_iterate_eq_zero (f : MvPolynomial (Σ i, Fin (n i)) k) :
    ∃ m, (weitzenbockDerivation k n)^[m] f = 0 := by
  have h0 : ∀ m, (weitzenbockDerivation k n)^[m] 0 = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, map_zero, ih]
  have ha : ∀ m x y, (weitzenbockDerivation k n)^[m] (x + y) =
      (weitzenbockDerivation k n)^[m] x + (weitzenbockDerivation k n)^[m] y := fun m => by
    induction m with
    | zero => exact fun x y => rfl
    | succ m ih => exact fun x y => by simp only [Function.iterate_succ_apply, map_add, ih]
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, derivation_C _ a⟩
  | add f g hf hg =>
    obtain ⟨a, hf⟩ := hf
    obtain ⟨b, hg⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [ha, add_comm a b, Function.iterate_add_apply _ b a f, hf, h0, add_comm b a,
      Function.iterate_add_apply _ a b g, hg, h0, add_zero]
  | mul_X f x hf =>
    obtain ⟨a, hf⟩ := hf
    refine ⟨a + n x.1, iterate_mul_eq_zero _ _ _ _ _ hf ?_⟩
    rw [iterate_X, dif_neg (by omega)]

end Semiring

/-- Value. For one block of size three, the discriminant `y ^ 2 - 2 x z` lies in the kernel. -/
theorem discriminant : weitzenbockDerivation ℤ (fun _ : Unit => 3)
    (X ⟨(), 1⟩ ^ 2 - 2 * X ⟨(), 0⟩ * X ⟨(), 2⟩) = 0 := by
  set D := weitzenbockDerivation ℤ (fun _ : Unit => 3)
  have h0 : D (X ⟨(), 0⟩) = X ⟨(), 1⟩ := iterate_X () 0 1
  have h1 : D (X ⟨(), 1⟩) = X ⟨(), 2⟩ := iterate_X () 1 1
  have h2 : D (X ⟨(), 2⟩) = 0 := iterate_X () 2 1
  have h3 : D 2 = 0 := D.map_natCast 2
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h2, h3, smul_eq_mul]
  ring

/-- Value. For two blocks of size two, the determinant lies in the kernel. -/
theorem determinant : weitzenbockDerivation ℤ (fun _ : Bool => 2)
    (X ⟨true, 0⟩ * X ⟨false, 1⟩ - X ⟨true, 1⟩ * X ⟨false, 0⟩) = 0 := by
  set D := weitzenbockDerivation ℤ (fun _ : Bool => 2)
  have h0 : ∀ i, D (X ⟨i, 0⟩) = X ⟨i, 1⟩ := fun i => iterate_X i 0 1
  have h1 : ∀ i, D (X ⟨i, 1⟩) = 0 := fun i => iterate_X i 1 1
  simp only [map_sub, Derivation.leibniz, h0, h1, smul_eq_mul]
  ring

end Published3.WeitzenbockDerivationSanity
