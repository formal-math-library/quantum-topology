/-
Tests for the relations of Birman and Hilden.
-/
import Canon.Published2.BirmanHilden
import Canon.Published2.Wajnryb
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for `Published2.BirmanHilden`

* The Dehn twists acting on the homology of the surface of genus two satisfy the relations, and the
  hyperelliptic involution acts by `-1`.
* On the homology of a neighbourhood of the chain of curves, a surface with boundary, all relations
  hold but the last.
* The exchanges of neighbouring letters, the action on the six branch points, satisfy them too; here
  the involution acts trivially.
* In a commutative group the five elements are equal and have tenth power `1`.
* The involution commutes with all five elements.
-/

namespace Published2.BirmanHilden.Sanity

/-! ### The action on homology -/

/-- The action on the first homology of the surface of genus two, with a symplectic basis
`a₁, b₁, a₂, b₂`, of the Dehn twist about a curve with the class `c`: `x ↦ x + ⟨c, x⟩ c`. -/
def transvection (c : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  1 + Matrix.vecMulVec c ![-c 1, c 0, -c 3, c 2]

/-- A chain of five curves: the classes `a₁, b₁, a₁ + a₂, b₂, a₂`. -/
def chain : Fin 5 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

/-- The Dehn twists about the curves of the chain, acting on homology. -/
def twist (i : Fin 5) : (Matrix (Fin 4) (Fin 4) ℤ)ˣ where
  val := transvection (chain i)
  inv := 2 - transvection (chain i)
  val_inv := by revert i; decide +kernel
  inv_val := by revert i; decide +kernel

/-- The involution acts by `-1`. -/
theorem involution_twist : involution twist = -1 := by
  refine Units.ext ?_
  decide +kernel

/-- The twists satisfy the relations. -/
theorem relations_twist : Relations twist where
  braid :=
    ⟨by decide +kernel, by decide +kernel⟩
  chain := Units.ext (by decide +kernel)
  sq := by rw [involution_twist]; simp
  commute := by rw [involution_twist]; exact (Commute.one_left _).neg_left

/-- The same twists acting on the homology of a neighbourhood of the chain, in the basis of the five
classes: `c_j ↦ c_j + ⟨c_i, c_j⟩ c_i`. The neighbourhood has two boundary circles. -/
def neighbourhoodTwist (i : Fin 5) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ where
  val := 1 + Matrix.of fun k j => if k = i then (if i + 1 = j ∧ i ≠ 4 then 1 else 0) -
    (if j + 1 = i ∧ j ≠ 4 then 1 else 0) else 0
  inv := 1 - Matrix.of fun k j => if k = i then (if i + 1 = j ∧ i ≠ 4 then 1 else 0) -
    (if j + 1 = i ∧ j ≠ 4 then 1 else 0) else 0
  val_inv := by revert i; decide +kernel
  inv_val := by revert i; decide +kernel

/-- There all relations hold but the last one: the surface is not closed. -/
theorem not_relations_neighbourhoodTwist :
    Braid.IsBraidFamily neighbourhoodTwist ∧
      (neighbourhoodTwist 0 * neighbourhoodTwist 1 * neighbourhoodTwist 2 * neighbourhoodTwist 3 *
        neighbourhoodTwist 4) ^ 6 = 1 ∧
      involution neighbourhoodTwist ^ 2 = 1 ∧ ¬ Relations neighbourhoodTwist :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, Units.ext (by decide +kernel),
    Units.ext (by decide +kernel), fun h => absurd h.commute.eq (by decide +kernel)⟩

/-! ### The action on the branch points -/

/-- The exchanges of neighbouring branch points satisfy the relations. -/
theorem relations_swap :
    Relations fun i : Fin 5 => Equiv.swap i.castSucc i.succ where
  braid := ⟨by decide +kernel, by decide +kernel⟩
  chain := by decide +kernel
  sq := by decide +kernel
  commute := by unfold Commute SemiconjBy; decide +kernel

/-- The involution fixes the branch points. -/
theorem involution_swap : involution (fun i : Fin 5 => Equiv.swap i.castSucc i.succ) = 1 := by
  decide +kernel

/-! ### Consequences of the relations -/

/-- The word read backwards is the palindrome of Wajnryb's presentation. -/
theorem involution_eq_palindrome {G : Type*} [Group G] (x : ℕ → G) :
    involution (fun i => x (5 - i)) = Wajnryb.palindrome x 5 := by
  simp [involution, Wajnryb.palindrome, mul_assoc]

/-- In a commutative group the relations say that the five elements are equal and that their tenth
power is trivial. So the abelianised mapping class group is cyclic of order ten. -/
theorem relations_iff_of_comm {A : Type*} [CommGroup A] (t : Fin 5 → A) :
    Relations t ↔ (∀ i, t i = t 0) ∧ t 0 ^ 10 = 1 := by
  have h₅ : ∀ a : A, (a * a * a * a * a) ^ 6 = a ^ 30 := fun a => by
    rw [show a * a * a * a * a = a ^ 5 by simp only [pow_succ, pow_zero, one_mul], ← pow_mul]
  have h₁₀ : ∀ a : A, (a * a * a * a * a * a * a * a * a * a) ^ 2 = a ^ 20 := fun a => by
    rw [show a * a * a * a * a * a * a * a * a * a = a ^ 10 by
      simp only [pow_succ, pow_zero, one_mul], ← pow_mul]
  constructor
  · intro h
    have hb : ∀ i j : Fin 5, (i : ℕ) + 1 = j → t j = t i := fun i j hij => by
      have := h.braid.braid i j hij
      rw [mul_comm (t i) (t j), mul_assoc (t j), mul_assoc (t j), mul_right_inj, mul_right_inj] at this
      exact this.symm
    have h1 := hb 0 1 rfl
    have h2 := (hb 1 2 rfl).trans h1
    have h3 := (hb 2 3 rfl).trans h2
    have h4 := (hb 3 4 rfl).trans h3
    refine ⟨fun i => by fin_cases i <;> simp [h1, h2, h3, h4], ?_⟩
    have hc := h.chain
    have hs := h.sq
    simp only [involution, h1, h2, h3, h4, h₅, h₁₀] at hc hs
    rwa [show 30 = 10 + 20 by rfl, pow_add, hs, mul_one] at hc
  · rintro ⟨h, h10⟩
    refine ⟨⟨fun _ _ _ => mul_comm _ _, fun i j _ => by rw [h i, h j]⟩, ?_, ?_, Commute.all _ _⟩
    · rw [h 1, h 2, h 3, h 4, h₅, show 30 = 10 * 3 by rfl, pow_mul, h10, one_pow]
    · rw [involution, h 1, h 2, h 3, h 4, h₁₀, show 20 = 10 * 2 by rfl, pow_mul, h10, one_pow]

/-- The product of the letters moves each letter to the next. -/
private theorem semiconjBy_prod {G : Type*} [Group G] {t : Fin 5 → G} (h : Braid.IsBraidFamily t)
    {i j : Fin 5} (hij : (i : ℕ) + 1 = j) :
    SemiconjBy (t 0 * (t 1 * (t 2 * (t 3 * t 4)))) (t i) (t j) := by
  have c : ∀ a b : Fin 5, (a : ℕ) + 2 ≤ b → SemiconjBy (t a) (t b) (t b) := h.comm
  have c' : ∀ a b : Fin 5, (a : ℕ) + 2 ≤ b → SemiconjBy (t b) (t a) (t a) := fun a b hab =>
    (h.comm a b hab).symm
  have b : ∀ a b : Fin 5, (a : ℕ) + 1 = b → SemiconjBy (t a * t b) (t a) (t b) := fun a b hab =>
    (h.braid a b hab).trans (mul_assoc _ _ _)
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip
  · rw [← mul_assoc (t 0)]
    exact (b 0 1 rfl).mul_left ((c' 0 2 (by decide)).mul_left
      ((c' 0 3 (by decide)).mul_left (c' 0 4 (by decide))))
  · rw [← mul_assoc (t 1)]
    exact (c 0 2 (by decide)).mul_left ((b 1 2 rfl).mul_left
      ((c' 1 3 (by decide)).mul_left (c' 1 4 (by decide))))
  · rw [← mul_assoc (t 2)]
    exact (c 0 3 (by decide)).mul_left ((c 1 3 (by decide)).mul_left
      ((b 2 3 rfl).mul_left (c' 2 4 (by decide))))
  · exact (c 0 4 (by decide)).mul_left ((c 1 4 (by decide)).mul_left
      ((c 2 4 (by decide)).mul_left (b 3 4 rfl)))

/-- The involution commutes with all five elements. -/
theorem commute_involution {G : Type*} [Group G] {t : Fin 5 → G} (h : Relations t) (i : Fin 5) :
    Commute (involution t) (t i) := by
  have h' : Braid.IsBraidFamily fun i : Fin 5 => t i.rev := by
    refine ⟨fun i j hij => (h.braid.comm j.rev i.rev ?_).symm, fun i j hij =>
      (h.braid.braid j.rev i.rev ?_).symm⟩ <;>
    · simp only [Fin.val_rev]
      omega
  have hstep : ∀ i j : Fin 5, (i : ℕ) + 1 = j → Commute (involution t) (t j) := fun i j hij => by
    have h₁ := semiconjBy_prod h.braid hij
    have h₂ := semiconjBy_prod h' (i := j.rev) (j := i.rev) (by simp only [Fin.val_rev]; omega)
    simp only [Fin.rev_rev] at h₂
    have h₃ := h₁.mul_left h₂
    simpa [involution, mul_assoc, Commute] using h₃
  rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · exact h.commute
  · exact hstep j.castSucc j.succ rfl

end Published2.BirmanHilden.Sanity
