/-
Tests for the quantum group `U_q(g)` by generators and relations.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Tests for `QuantumGroup.UqAt`

* `Gen`: the four kinds of letters, `4n` of them in rank `n`.
* `serreSum`: its values for the Cartan entries `0`, `-1`, `-2`, numerical values at `v = 2`, and
  the single term it has for a positive entry.
* `UqAt.Rel`, `UqAt`: the relations as equations between the generators of the quotient, the
  relation between `E_i` and `F_i` in its printed form when `q_i - q_i⁻¹` is invertible, in
  particular over a field when `q_i ≠ ±1`, the degenerate parameter `q_i = q_i⁻¹`, the weight of
  a power of `E_j`, the universal property of the quotient, and the quotient map `UqAt.of`: it is
  onto, takes the same value on the two sides of a relation, and a map of the free algebra is
  well defined on classes exactly when it respects the relations.
* `Uqsl2`: for every unit `q` the relations in the source's form, the presentation by
  `E, F, K, K⁻¹` with exactly these relations, and the antipode on the generators with the
  source's values `S(E) = -E K⁻¹`, `S(F) = -K F`; over a field and for `q ≠ ±1` the last relation
  as the source prints it. At `q = 2`, which is not a root of unity: the
  two-dimensional representation, well defined on classes; the generators are not zero, `K` is
  not `1` or `K⁻¹`, `E` and `F` do not commute, `E` acts by zero in every character, and
  `K = diag(4, 1/4)` does not give a representation. At a root of unity of order `3` in `ZMod 7`:
  the two-dimensional representation.
* Type `C₂` at `q = 2` with `d = (1, 2)`: the four-dimensional vector representation of
  `U_q(sp₄)`, which uses the non-symmetric Cartan matrix, the integers `d_i`, the relations
  between different indices and both Serre relations, and is well defined on classes;
  `K₂ E₂ K₂⁻¹ = 16 E₂`; the `E_i` do not commute; the same matrices with `K₂` taken for
  `d = (1, 1)` are not a representation.
-/

namespace QuantumGroup.UqAtSanity

open FreeAlgebra

universe u

section Generators

/-- The generators are of four kinds: every generator is `E_i`, `F_i`, `K_i` or `K_i⁻¹`. -/
theorem gen_cases {I : Type} (g : Gen I) :
    (∃ i, g = .E i) ∨ (∃ i, g = .F i) ∨ (∃ i, g = .K i) ∨ ∃ i, g = .Kinv i := by
  cases g with
  | E i => exact Or.inl ⟨i, rfl⟩
  | F i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | K i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  | Kinv i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))

/-- The generators `E_i, F_i, K_i, K_i⁻¹` as four copies of the index set. -/
def genEquivSum (I : Type) : Gen I ≃ (I ⊕ I) ⊕ (I ⊕ I) where
  toFun
    | .E i => .inl (.inl i)
    | .F i => .inl (.inr i)
    | .K i => .inr (.inl i)
    | .Kinv i => .inr (.inr i)
  invFun
    | .inl (.inl i) => .E i
    | .inl (.inr i) => .F i
    | .inr (.inl i) => .K i
    | .inr (.inr i) => .Kinv i
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with (i | i) | (i | i) <;> rfl

/-- In rank `n` there are `4n` generators: no two of `E_i, F_i, K_i, K_i⁻¹` are the same letter
and different indices give different letters. -/
theorem natCard_gen (n : ℕ) : Nat.card (Gen (Fin n)) = 4 * n := by
  rw [Nat.card_congr (genEquivSum (Fin n))]
  simp [Nat.card_eq_fintype_card]
  ring

end Generators

section SerreSum

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- For the Cartan entry `a = 0` the Serre sum is the commutator `xy - yx`. -/
theorem serreSum_zero (v : kˣ) (x y : R) : serreSum v 0 x y = x * y - y * x := by
  simp [serreSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  noncomm_ring

/-- For the Cartan entry `a = -1` the Serre sum is `x²y - (v + v⁻¹) xyx + yx²`. -/
theorem serreSum_neg_one (v : kˣ) (x y : R) :
    serreSum v (-1) x y =
      x ^ 2 * y - ((v : k) + ((v⁻¹ : kˣ) : k)) • (x * y * x) + y * x ^ 2 := by
  have h : ((v⁻¹ : kˣ) : k) * (1 + (v : k) ^ 2) = (v : k) + ((v⁻¹ : kˣ) : k) := by
    linear_combination (v : k) * v.inv_mul
  simp [serreSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  rw [h, sub_eq_add_neg]

/-- For the Cartan entry `a = -2` the Serre sum is
`x³y - [3] x²yx + [3] xyx² - yx³` with `[3] = v² + 1 + v⁻²`. -/
theorem serreSum_neg_two (v : kˣ) (x y : R) :
    serreSum v (-2) x y =
      x ^ 3 * y - ((v : k) ^ 2 + 1 + ((v⁻¹ : kˣ) : k) ^ 2) • (x ^ 2 * y * x) +
        ((v : k) ^ 2 + 1 + ((v⁻¹ : kˣ) : k) ^ 2) • (x * y * x ^ 2) - y * x ^ 3 := by
  have hv : ((v⁻¹ : kˣ) : k) * (v : k) = 1 := v.inv_mul
  have h2 : ((v⁻¹ : kˣ) : k) ^ 2 * (1 + (v : k) ^ 2 * (1 + (v : k) ^ 2)) =
      (v : k) ^ 2 + 1 + ((v⁻¹ : kˣ) : k) ^ 2 := by
    linear_combination ((v : k) ^ 2 + ((v⁻¹ : kˣ) : k) * (v : k) ^ 3 + 1 +
      ((v⁻¹ : kˣ) : k) * (v : k)) * hv
  have h3 : ((v⁻¹ : kˣ) : k) ^ 2 * (1 + (v : k) ^ 2 + ((v : k) ^ 2) ^ 2) =
      (v : k) ^ 2 + 1 + ((v⁻¹ : kˣ) : k) ^ 2 := by
    linear_combination ((v : k) ^ 2 + ((v⁻¹ : kˣ) : k) * (v : k) ^ 3 + 1 +
      ((v⁻¹ : kˣ) : k) * (v : k)) * hv
  simp [serreSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  rw [h2, h3]
  simp [sub_eq_add_neg, pow_succ]

/-- Outside the range of Cartan matrices: for an entry `a ≥ 1` the sum has the single term
`y`. -/
theorem serreSum_of_pos (v : kˣ) {a : ℤ} (ha : 1 ≤ a) (x y : R) : serreSum v a x y = y := by
  have h : (1 - a).toNat = 0 := by omega
  simp [serreSum, h, balancedBinomial, qBinomial, qBinomialNat]

/-- Numerical values in the commutative algebra `ℚ` at `v = 2`, `x = 2`, `y = 3`: for `a = 0`
the commutator vanishes; for `a = -1` the value is `x²y (2 - (v + v⁻¹)) = -6`, which reads the
middle coefficient `v + v⁻¹ = 5/2`; for `a = 1` the value is `y`. -/
theorem serreSum_rat :
    serreSum (Units.mk0 (2 : ℚ) two_ne_zero) 0 (2 : ℚ) 3 = 0 ∧
      serreSum (Units.mk0 (2 : ℚ) two_ne_zero) (-1) (2 : ℚ) 3 = -6 ∧
      serreSum (Units.mk0 (2 : ℚ) two_ne_zero) 1 (2 : ℚ) 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [serreSum_zero]
    ring
  · rw [serreSum_neg_one]
    simp
    norm_num
  · rw [serreSum_of_pos _ le_rfl]

end SerreSum

section Relations

variable {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

/-- Algebra maps commute with the Serre sum. -/
theorem map_serreSum {R S : Type*} [Ring R] [Algebra k R] [Ring S] [Algebra k S] (f : R →ₐ[k] S)
    (v : kˣ) (a : ℤ) (x y : R) : f (serreSum v a x y) = serreSum v a (f x) (f y) := by
  simp [serreSum, map_sum, map_smul, map_mul, map_pow]

/-- `K_i K_i⁻¹ = 1`. -/
theorem gen_K_mul_gen_Kinv (i : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.Kinv i) = 1 := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.K_Kinv (A := A) (d := d) (q := q) i)

/-- `K_i⁻¹ K_i = 1`. -/
theorem gen_Kinv_mul_gen_K (i : I) :
    UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.K i) = 1 := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.Kinv_K (A := A) (d := d) (q := q) i)

/-- The `K_i` commute. -/
theorem gen_K_mul_gen_K (i j : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.K j) =
      UqAt.gen A d q (.K j) * UqAt.gen A d q (.K i) := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.K_K (A := A) (d := d) (q := q) i j)

/-- `K_i E_j = q_i^{a_ij} E_j K_i` with `q_i = q^{d_i}`. -/
theorem gen_K_mul_gen_E (i j : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.E j) =
      (((q ^ d i) ^ A i j : kˣ) : k) • (UqAt.gen A d q (.E j) * UqAt.gen A d q (.K i)) := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.K_E (A := A) (d := d) (q := q) i j)

/-- `K_i F_j = q_i^{-a_ij} F_j K_i`. -/
theorem gen_K_mul_gen_F (i j : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.F j) =
      (((q ^ d i) ^ (-A i j) : kˣ) : k) • (UqAt.gen A d q (.F j) * UqAt.gen A d q (.K i)) := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.K_F (A := A) (d := d) (q := q) i j)

/-- `(q_i - q_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, the relation
`[E_i, F_i] = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` with the denominator cleared. -/
theorem sub_smul_gen_E_gen_F (i : I) :
    (((q ^ d i : kˣ) : k) - (((q ^ d i)⁻¹ : kˣ) : k)) •
        (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
          UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i)) =
      UqAt.gen A d q (.K i) - UqAt.gen A d q (.Kinv i) := by
  simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k (UqAt.Rel.E_F (A := A) (d := d) (q := q) i)

/-- `E_i F_j = F_j E_i` for `i ≠ j`. -/
theorem gen_E_mul_gen_F_of_ne {i j : I} (h : i ≠ j) :
    UqAt.gen A d q (.E i) * UqAt.gen A d q (.F j) =
      UqAt.gen A d q (.F j) * UqAt.gen A d q (.E i) := by
  simpa [UqAt.gen] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.E_F_ne (A := A) (d := d) (q := q) i j h)

/-- The quantum Serre relation for the `E_i`. -/
theorem serreSum_gen_E {i j : I} (h : i ≠ j) :
    serreSum (q ^ d i) (A i j) (UqAt.gen A d q (.E i)) (UqAt.gen A d q (.E j)) = 0 := by
  have := RingQuot.mkAlgHom_rel k (UqAt.Rel.serre_E (A := A) (d := d) (q := q) i j h)
  rwa [map_serreSum, map_zero] at this

/-- The quantum Serre relation for the `F_i`. -/
theorem serreSum_gen_F {i j : I} (h : i ≠ j) :
    serreSum (q ^ d i) (A i j) (UqAt.gen A d q (.F i)) (UqAt.gen A d q (.F j)) = 0 := by
  have := RingQuot.mkAlgHom_rel k (UqAt.Rel.serre_F (A := A) (d := d) (q := q) i j h)
  rwa [map_serreSum, map_zero] at this

/-- `K_i E_j K_i⁻¹ = q_i^{a_ij} E_j`, the form in which the relation is usually printed. -/
theorem gen_K_mul_gen_E_mul_gen_Kinv (i j : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.E j) * UqAt.gen A d q (.Kinv i) =
      (((q ^ d i) ^ A i j : kˣ) : k) • UqAt.gen A d q (.E j) := by
  rw [gen_K_mul_gen_E, smul_mul_assoc, mul_assoc, gen_K_mul_gen_Kinv, mul_one]

/-- `K_i F_j K_i⁻¹ = q_i^{-a_ij} F_j`. -/
theorem gen_K_mul_gen_F_mul_gen_Kinv (i j : I) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.F j) * UqAt.gen A d q (.Kinv i) =
      (((q ^ d i) ^ (-A i j) : kˣ) : k) • UqAt.gen A d q (.F j) := by
  rw [gen_K_mul_gen_F, smul_mul_assoc, mul_assoc, gen_K_mul_gen_Kinv, mul_one]

/-- `K_i E_j^n = q_i^{n a_ij} E_j^n K_i`: the power `E_j^n` has weight `n α_j`. -/
theorem gen_K_mul_gen_E_pow (i j : I) (n : ℕ) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.E j) ^ n =
      ((((q ^ d i) ^ A i j) ^ n : kˣ) : k) •
        (UqAt.gen A d q (.E j) ^ n * UqAt.gen A d q (.K i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, gen_K_mul_gen_E, mul_smul_comm,
      smul_smul, ← mul_assoc, pow_succ, Units.val_mul]

/-- The source's relation `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`: it holds as
printed as soon as `q_i - q_i⁻¹` is invertible. -/
theorem gen_E_mul_gen_F_sub (i : I)
    (h : IsUnit (((q ^ d i : kˣ) : k) - (((q ^ d i)⁻¹ : kˣ) : k))) :
    UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
        UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i) =
      ((h.unit⁻¹ : kˣ) : k) • (UqAt.gen A d q (.K i) - UqAt.gen A d q (.Kinv i)) := by
  rw [← sub_smul_gen_E_gen_F, smul_smul, h.val_inv_mul, one_smul]

/-- Over a field and under the source's hypothesis `q_i ≠ ±1` this is the source's notion: the
relation between `E_i` and `F_i` is `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, with a
denominator that is not zero. -/
theorem gen_E_mul_gen_F_sub_of_ne {K : Type u} [Field K] {I : Type} (A : Matrix I I ℤ)
    (d : I → ℕ) (q : Kˣ) (i : I) (h1 : ((q ^ d i : Kˣ) : K) ≠ 1)
    (h2 : ((q ^ d i : Kˣ) : K) ≠ -1) :
    ((q ^ d i : Kˣ) : K) - (((q ^ d i)⁻¹ : Kˣ) : K) ≠ 0 ∧
      UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
          UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i) =
        (((q ^ d i : Kˣ) : K) - (((q ^ d i)⁻¹ : Kˣ) : K))⁻¹ •
          (UqAt.gen A d q (.K i) - UqAt.gen A d q (.Kinv i)) := by
  have hne : ((q ^ d i : Kˣ) : K) - (((q ^ d i)⁻¹ : Kˣ) : K) ≠ 0 := by
    intro h
    have hv : ((q ^ d i : Kˣ) : K) * (((q ^ d i)⁻¹ : Kˣ) : K) = 1 := (q ^ d i).mul_inv
    have h3 : (((q ^ d i : Kˣ) : K) - 1) * (((q ^ d i : Kˣ) : K) + 1) = 0 := by
      linear_combination ((q ^ d i : Kˣ) : K) * h + hv
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h1 (sub_eq_zero.1 h4)
    · exact h2 (eq_neg_of_add_eq_zero_left h4)
  refine ⟨hne, ?_⟩
  rw [← sub_smul_gen_E_gen_F, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The degenerate parameter `q_i = q_i⁻¹` (for instance `q = 1`), excluded by the source: there
the relation only says `K_i = K_i⁻¹`, that is `K_i² = 1`. -/
theorem gen_K_mul_self_of_eq_inv (i : I) (h : ((q ^ d i : kˣ) : k) = (((q ^ d i)⁻¹ : kˣ) : k)) :
    UqAt.gen A d q (.K i) * UqAt.gen A d q (.K i) = 1 := by
  have h1 := sub_smul_gen_E_gen_F A d q i
  rw [h, sub_self, zero_smul] at h1
  have h2 := sub_eq_zero.1 h1.symm
  nth_rewrite 2 [h2]
  exact gen_K_mul_gen_Kinv A d q i

/-- Two algebra maps out of `U_q(g)` agree as soon as they agree on the generators. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra k B] {f g : UqAt A d q →ₐ[k] B}
    (h : ∀ x, f (UqAt.gen A d q x) = g (UqAt.gen A d q x)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  exact h x

/-- The universal property: algebra maps out of `U_q(g)` with prescribed values `x` on the
generators exist exactly when `x` satisfies the defining relations, written out here for the
elements `x`. -/
theorem exists_algHom_iff {B : Type*} [Ring B] [Algebra k B] (x : Gen I → B) :
    (∃ f : UqAt A d q →ₐ[k] B, ∀ g, f (UqAt.gen A d q g) = x g) ↔
      (∀ i, x (.K i) * x (.Kinv i) = 1) ∧ (∀ i, x (.Kinv i) * x (.K i) = 1) ∧
      (∀ i j, x (.K i) * x (.K j) = x (.K j) * x (.K i)) ∧
      (∀ i j, x (.K i) * x (.E j) = (((q ^ d i) ^ A i j : kˣ) : k) • (x (.E j) * x (.K i))) ∧
      (∀ i j, x (.K i) * x (.F j) = (((q ^ d i) ^ (-A i j) : kˣ) : k) • (x (.F j) * x (.K i))) ∧
      (∀ i, (((q ^ d i : kˣ) : k) - (((q ^ d i)⁻¹ : kˣ) : k)) •
        (x (.E i) * x (.F i) - x (.F i) * x (.E i)) = x (.K i) - x (.Kinv i)) ∧
      (∀ i j, i ≠ j → x (.E i) * x (.F j) = x (.F j) * x (.E i)) ∧
      (∀ i j, i ≠ j → serreSum (q ^ d i) (A i j) (x (.E i)) (x (.E j)) = 0) ∧
      ∀ i j, i ≠ j → serreSum (q ^ d i) (A i j) (x (.F i)) (x (.F j)) = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_,
      fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
    · simpa [hf] using congrArg f (gen_K_mul_gen_Kinv A d q i)
    · simpa [hf] using congrArg f (gen_Kinv_mul_gen_K A d q i)
    · simpa [hf] using congrArg f (gen_K_mul_gen_K A d q i j)
    · simpa [hf] using congrArg f (gen_K_mul_gen_E A d q i j)
    · simpa [hf] using congrArg f (gen_K_mul_gen_F A d q i j)
    · simpa [hf] using congrArg f (sub_smul_gen_E_gen_F A d q i)
    · simpa [hf] using congrArg f (gen_E_mul_gen_F_of_ne A d q h)
    · simpa [hf, map_serreSum] using congrArg f (serreSum_gen_E A d q h)
    · simpa [hf, map_serreSum] using congrArg f (serreSum_gen_F A d q h)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hrel : ∀ ⦃a b : FreeAlgebra k (Gen I)⦄, UqAt.Rel A d q a b →
        FreeAlgebra.lift k x a = FreeAlgebra.lift k x b := by
      intro a b r
      cases r with
      | K_Kinv i => simpa using h1 i
      | Kinv_K i => simpa using h2 i
      | K_K i j => simpa using h3 i j
      | K_E i j => simpa using h4 i j
      | K_F i j => simpa using h5 i j
      | E_F i => simpa using h6 i
      | E_F_ne i j h => simpa using h7 i j h
      | serre_E i j h => simpa [map_serreSum] using h8 i j h
      | serre_F i j h => simpa [map_serreSum] using h9 i j h
    exact ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, hrel⟩, fun g => by
      simp [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]⟩

/-- The quotient map sends a letter to the generator of that name. -/
theorem of_ι (g : Gen I) : UqAt.of A d q (ι k g) = UqAt.gen A d q g := rfl

/-- The quotient map is onto: every element of `U_q(g)` is the class of a noncommutative
polynomial in the letters `E_i, F_i, K_i, K_i⁻¹`. -/
theorem of_surjective : Function.Surjective (UqAt.of A d q) :=
  RingQuot.mkAlgHom_surjective k _

/-- The two sides of a defining relation have the same class in `U_q(g)`. -/
theorem of_eq_of_rel {x y : FreeAlgebra k (Gen I)} (h : UqAt.Rel A d q x y) :
    UqAt.of A d q x = UqAt.of A d q y :=
  RingQuot.mkAlgHom_rel k h

/-- An algebra map out of the free algebra on the letters is well defined on classes in
`U_q(g)` exactly when it takes the same value on the two sides of every defining relation. -/
theorem exists_factorisation_iff {B : Type*} [Ring B] [Algebra k B]
    (φ : FreeAlgebra k (Gen I) →ₐ[k] B) :
    (∃ f : UqAt A d q → B, ∀ w, f (UqAt.of A d q w) = φ w) ↔
      ∀ x y, UqAt.Rel A d q x y → φ x = φ y := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    rw [← hf, ← hf, of_eq_of_rel A d q h]
  · intro h
    exact ⟨RingQuot.liftAlgHom k ⟨φ, h⟩, fun w => by
      simp [UqAt.of, RingQuot.liftAlgHom_mkAlgHom_apply]⟩

end Relations

section SlTwo

section Presentation

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The relations of `U_q(sl₂)` as the source prints them, for every unit `q`: `K K⁻¹ = 1`,
`K⁻¹ K = 1`, `K E K⁻¹ = q² E`, `K F K⁻¹ = q⁻² F` and, with the denominator cleared,
`(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem uqsl2_relations :
    (UqAt.gen _ _ _ (.K ()) * UqAt.gen _ _ _ (.Kinv ()) : Uqsl2 q) = 1 ∧
      (UqAt.gen _ _ _ (.Kinv ()) * UqAt.gen _ _ _ (.K ()) : Uqsl2 q) = 1 ∧
      (UqAt.gen _ _ _ (.K ()) * UqAt.gen _ _ _ (.E ()) * UqAt.gen _ _ _ (.Kinv ()) : Uqsl2 q) =
        ((q : k) ^ 2) • UqAt.gen _ _ _ (.E ()) ∧
      (UqAt.gen _ _ _ (.K ()) * UqAt.gen _ _ _ (.F ()) * UqAt.gen _ _ _ (.Kinv ()) : Uqsl2 q) =
        (((q⁻¹ : kˣ) : k) ^ 2) • UqAt.gen _ _ _ (.F ()) ∧
      ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (UqAt.gen _ _ _ (.E ()) * UqAt.gen _ _ _ (.F ()) -
            UqAt.gen _ _ _ (.F ()) * UqAt.gen _ _ _ (.E ()) : Uqsl2 q) =
        UqAt.gen _ _ _ (.K ()) - UqAt.gen _ _ _ (.Kinv ()) := by
  refine ⟨gen_K_mul_gen_Kinv _ _ q (), gen_Kinv_mul_gen_K _ _ q (), ?_, ?_, ?_⟩
  · simpa using gen_K_mul_gen_E_mul_gen_Kinv (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q () ()
  · simpa using gen_K_mul_gen_F_mul_gen_Kinv (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q () ()
  · simpa using sub_smul_gen_E_gen_F (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q ()

/-- `U_q(sl₂)` is the algebra presented by `E, F, K, K⁻¹` and the relations of the source and
no others: algebra maps out of it are the same as four elements `e, f, κ, κ'` with
`κ κ' = 1 = κ' κ`, `κ e = q² e κ`, `κ f = q⁻² f κ` and `(q - q⁻¹) (e f - f e) = κ - κ'`. -/
theorem uqsl2_exists_algHom_iff {B : Type*} [Ring B] [Algebra k B] (e f κ κ' : B) :
    (∃ φ : Uqsl2 q →ₐ[k] B, φ (UqAt.gen _ _ _ (.E ())) = e ∧ φ (UqAt.gen _ _ _ (.F ())) = f ∧
        φ (UqAt.gen _ _ _ (.K ())) = κ ∧ φ (UqAt.gen _ _ _ (.Kinv ())) = κ') ↔
      κ * κ' = 1 ∧ κ' * κ = 1 ∧ κ * e = ((q : k) ^ 2) • (e * κ) ∧
        κ * f = (((q⁻¹ : kˣ) : k) ^ 2) • (f * κ) ∧
        ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = κ - κ' := by
  have key := exists_algHom_iff (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q
    (fun g : Gen Unit => match g with | .E _ => e | .F _ => f | .K _ => κ | .Kinv _ => κ')
  constructor
  · rintro ⟨φ, hE, hF, hK, hK'⟩
    have h := key.1 ⟨φ, fun g => by cases g <;> assumption⟩
    obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := h
    exact ⟨h1 (), h2 (), by simpa using h4 () (), by simpa using h5 () (), by simpa using h6 ()⟩
  · rintro ⟨h1, h2, h4, h5, h6⟩
    obtain ⟨φ, hφ⟩ := key.2 ⟨fun _ => h1, fun _ => h2, fun _ _ => rfl,
      fun _ _ => by simpa using h4, fun _ _ => by simpa using h5, fun _ => by simpa using h6,
      fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    exact ⟨φ, hφ (.E ()), hφ (.F ()), hφ (.K ()), hφ (.Kinv ())⟩

/-- In an algebra with elements `e, f, κ, κ'` satisfying the relations of `U_q(sl₂)`, with `a`
for `q²` and `b` for `q⁻²`, the elements `-e κ'`, `-κ f`, `κ'`, `κ` satisfy them in the opposite
order of multiplication. -/
private theorem antipode_relations {R : Type*} [Ring R] [Algebra k R] {a b c : k} (hab : b * a = 1)
    {e f κ κ' : R} (hκ : κ' * κ = 1) (he : κ * e * κ' = a • e) (hf : κ * f * κ' = b • f)
    (hef : c • (e * f - f * e) = κ - κ') :
    -(e * κ') * κ' = a • (κ' * -(e * κ')) ∧ -(κ * f) * κ' = b • (κ' * -(κ * f)) ∧
      c • (-(κ * f) * -(e * κ') - -(e * κ') * -(κ * f)) = κ' - κ := by
  have heκ : e * κ' = a • (κ' * e) := by
    have h := congrArg (fun x => κ' * x) he
    simp only [mul_smul_comm] at h
    rw [← h, ← mul_assoc, ← mul_assoc, hκ, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_mul, mul_neg, smul_neg, neg_inj, ← mul_assoc κ' e κ', ← smul_mul_assoc, ← heκ]
  · rw [neg_mul, mul_neg, smul_neg, hf, ← mul_assoc, hκ, one_mul]
  · have h1 : -(κ * f) * -(e * κ') = f * e := by
      have h : κ * f * e * κ' = κ * f * κ' * (κ * e * κ') := by
        simp only [mul_assoc]
        rw [← mul_assoc κ' κ, hκ, one_mul]
      rw [neg_mul_neg, ← mul_assoc, h, he, hf, smul_mul_smul_comm, hab, one_smul]
    have h2 : -(e * κ') * -(κ * f) = e * f := by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc κ' κ, hκ, one_mul]
    rw [h1, h2, ← neg_sub (e * f), smul_neg, hef, neg_sub]

/-- The antipode of `U_q(sl₂)` on the generators, with the source's values `S(E) = -E K⁻¹` and
`S(F) = -K F`: for every unit `q` there is an algebra antihomomorphism `S` of `U_q(sl₂)`, that is
an algebra map to the opposite algebra, with these values and `S(K) = K⁻¹`, `S(K⁻¹) = K`. -/
theorem uqsl2_exists_antipode :
    ∃ S : Uqsl2 q →ₐ[k] (Uqsl2 q)ᵐᵒᵖ,
      S (UqAt.gen _ _ _ (.E ())) =
          MulOpposite.op (-(UqAt.gen _ _ _ (.E ()) * UqAt.gen _ _ _ (.Kinv ()))) ∧
        S (UqAt.gen _ _ _ (.F ())) =
          MulOpposite.op (-(UqAt.gen _ _ _ (.K ()) * UqAt.gen _ _ _ (.F ()))) ∧
        S (UqAt.gen _ _ _ (.K ())) = MulOpposite.op (UqAt.gen _ _ _ (.Kinv ())) ∧
        S (UqAt.gen _ _ _ (.Kinv ())) = MulOpposite.op (UqAt.gen _ _ _ (.K ())) := by
  obtain ⟨hKK', hK'K, hE, hF, hEF⟩ := uqsl2_relations q
  have hq : ((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2 = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  obtain ⟨h1, h2, h3⟩ := antipode_relations hq hK'K hE hF hEF
  refine (uqsl2_exists_algHom_iff q _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← MulOpposite.op_mul, hKK', MulOpposite.op_one]
  · rw [← MulOpposite.op_mul, hK'K, MulOpposite.op_one]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
    exact congrArg MulOpposite.op h1
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
    exact congrArg MulOpposite.op h2
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
      ← MulOpposite.op_smul]
    exact congrArg MulOpposite.op h3

end Presentation

/-- Over a field and for `q ≠ ±1`, the source's case, the last relation of `U_q(sl₂)` is the
source's `E F - F E = (K - K⁻¹) / (q - q⁻¹)`, with a denominator that is not zero. -/
theorem uqsl2_gen_E_mul_gen_F_sub {K : Type u} [Field K] (q : Kˣ) (h1 : (q : K) ≠ 1)
    (h2 : (q : K) ≠ -1) :
    (q : K) - ((q⁻¹ : Kˣ) : K) ≠ 0 ∧
      (UqAt.gen _ _ _ (.E ()) * UqAt.gen _ _ _ (.F ()) -
          UqAt.gen _ _ _ (.F ()) * UqAt.gen _ _ _ (.E ()) : Uqsl2 q) =
        ((q : K) - ((q⁻¹ : Kˣ) : K))⁻¹ •
          (UqAt.gen _ _ _ (.K ()) - UqAt.gen _ _ _ (.Kinv ())) := by
  simpa using gen_E_mul_gen_F_sub_of_ne (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q ()
    (by simpa using h1) (by simpa using h2)

/-- The unit `2` of `ℚ`. -/
def qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- `qTwo` is not a root of unity, and is not `±1`, as in the source's example at a generic
parameter. -/
theorem qTwo_pow_ne_one {n : ℕ} (hn : 0 < n) : qTwo ^ n ≠ 1 := by
  intro h
  have h1 : ((qTwo ^ n : ℚˣ) : ℚ) = 1 := by rw [h, Units.val_one]
  have h2 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  simp [qTwo] at h1
  rw [h1] at h2
  exact lt_irrefl _ h2

/-- The matrices of the two-dimensional representation of `U_q(sl₂)` at `q = 2`. -/
def naturalMatrix : Gen Unit → Matrix (Fin 2) (Fin 2) ℚ
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]
  | .K _ => !![2, 0; 0, 1 / 2]
  | .Kinv _ => !![1 / 2, 0; 0, 2]

/-- `U_q(sl₂)` at `q = 2` acts on `ℚ²`: `E`, `F` by the elementary matrices and `K` by
`diag(q, q⁻¹) = diag(2, 1/2)`. -/
theorem exists_algHom_naturalMatrix :
    ∃ f : Uqsl2 qTwo →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ∀ g, f (UqAt.gen _ _ _ g) = naturalMatrix g := by
  have hrel : ∀ ⦃x y : FreeAlgebra ℚ (Gen Unit)⦄,
      UqAt.Rel (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo x y →
        FreeAlgebra.lift ℚ naturalMatrix x = FreeAlgebra.lift ℚ naturalMatrix y := by
    intro x y h
    cases h with
    | K_Kinv i => simp [naturalMatrix, Matrix.one_fin_two]
    | Kinv_K i => simp [naturalMatrix, Matrix.one_fin_two]
    | K_K i j => simp [naturalMatrix]
    | K_E i j => simp [naturalMatrix, qTwo, Matrix.smul_of]; norm_num
    | K_F i j => simp [naturalMatrix, qTwo, Matrix.smul_of]; norm_num
    | E_F i => simp [naturalMatrix, qTwo, Matrix.smul_of]
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h
  exact ⟨RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ naturalMatrix, hrel⟩, fun g => by
    simp [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]⟩

/-- The two-dimensional representation is well defined on classes: two noncommutative
polynomials in `E, F, K, K⁻¹` with the same class in `U_q(sl₂)` at `q = 2` give the same matrix
when `E`, `F`, `K`, `K⁻¹` are replaced by their matrices. -/
theorem exists_factorisation_naturalMatrix :
    ∃ f : Uqsl2 qTwo → Matrix (Fin 2) (Fin 2) ℚ,
      ∀ w, f (Uqsl2.of qTwo w) = FreeAlgebra.lift ℚ naturalMatrix w := by
  obtain ⟨f, hf⟩ := exists_algHom_naturalMatrix
  have h : f.comp (RingQuot.mkAlgHom ℚ _) = FreeAlgebra.lift ℚ naturalMatrix := by
    apply FreeAlgebra.hom_ext
    funext g
    simpa [UqAt.gen] using hf g
  exact ⟨f, fun w => DFunLike.congr_fun h w⟩

/-- The same matrices with `K = diag(4, 1/4)`, which is `diag(q, q⁻¹)` for `q = 4` and the value
of `K` for the Cartan entry `4` or for `d = 2`, are not a representation of `U_q(sl₂)` at
`q = 2`. -/
theorem not_exists_algHom_of_K_four :
    ¬ ∃ f : Uqsl2 qTwo →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      f (UqAt.gen _ _ _ (.E ())) = !![0, 1; 0, 0] ∧
        f (UqAt.gen _ _ _ (.K ())) = !![4, 0; 0, 1 / 4] := by
  rintro ⟨f, hE, hK⟩
  have h := congrArg f (gen_K_mul_gen_E (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo () ())
  rw [map_mul, map_smul, map_mul, hE, hK] at h
  have := congrFun (congrFun h 0) 1
  simp [qTwo] at this
  norm_num at this

/-- In `U_q(sl₂)` at `q = 2` the generator `K` is not its own inverse: the parameter `q` is
really used, since for `q = 1` the relations give `K = K⁻¹`. -/
theorem gen_K_ne_gen_Kinv :
    UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo (.K ()) ≠
      UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo (.Kinv ()) := by
  intro h
  obtain ⟨f, hf⟩ := exists_algHom_naturalMatrix
  have := congrFun (congrFun (congrArg f h) 0) 0
  simp [hf, naturalMatrix] at this
  norm_num at this

/-- In `U_q(sl₂)` at `q = 2` the generators `E`, `F` are not zero, `K` is not `1`, and `E`, `F`
do not commute. -/
theorem uqsl2_gen_ne :
    (UqAt.gen _ _ _ (.E ()) : Uqsl2 qTwo) ≠ 0 ∧ (UqAt.gen _ _ _ (.F ()) : Uqsl2 qTwo) ≠ 0 ∧
      (UqAt.gen _ _ _ (.K ()) : Uqsl2 qTwo) ≠ 1 ∧
      (UqAt.gen _ _ _ (.E ()) * UqAt.gen _ _ _ (.F ()) : Uqsl2 qTwo) ≠
        UqAt.gen _ _ _ (.F ()) * UqAt.gen _ _ _ (.E ()) := by
  obtain ⟨f, hf⟩ := exists_algHom_naturalMatrix
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (congrArg f h) 0) 1
    simp [hf, naturalMatrix] at this
  · have := congrFun (congrFun (congrArg f h) 1) 0
    simp [hf, naturalMatrix] at this
  · have := congrFun (congrFun (congrArg f h) 0) 0
    simp [hf, naturalMatrix] at this
  · have := congrFun (congrFun (congrArg f h) 0) 0
    simp [hf, naturalMatrix] at this

/-- In every one-dimensional representation of `U_q(sl₂)` at `q = 2` the generator `E` acts by
zero: `K E = 4 E K` and `K` is invertible. So no character sends `E` to `1`. -/
theorem algHom_gen_E_eq_zero (f : Uqsl2 qTwo →ₐ[ℚ] ℚ) : f (UqAt.gen _ _ _ (.E ())) = 0 := by
  have h1 := congrArg f (gen_K_mul_gen_E (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo () ())
  have h2 := congrArg f (gen_K_mul_gen_Kinv (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo ())
  simp only [map_mul, map_smul, map_one, smul_eq_mul] at h1 h2
  have hK : f (UqAt.gen (.of fun _ _ => 2) 1 qTwo (.K ())) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : (((qTwo ^ (1 : Unit → ℕ) ()) ^ (2 : ℤ) : ℚˣ) : ℚ) = 4 := by
    simp [qTwo]
    norm_num
  simp only [Matrix.of_apply] at h1
  rw [h3] at h1
  have h4 : 3 * (f (UqAt.gen (.of fun _ _ => 2) 1 qTwo (.K ())) *
      f (UqAt.gen (.of fun _ _ => 2) 1 qTwo (.E ()))) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h4 with h | h
  · norm_num at h
  · exact (mul_eq_zero.1 h).resolve_left hK

/-- The unit `2` of `ZMod 7`, a primitive cube root of unity: `2³ = 8 = 1`. -/
def zetaThree : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- `zetaThree` has order `3`, an odd order `≥ 3` as in the source's example at a root of
unity. -/
theorem orderOf_zetaThree : orderOf zetaThree = 3 := by
  have h : zetaThree ^ 3 = 1 := by
    ext
    decide
  refine orderOf_eq_prime h ?_
  intro h1
  have := congrArg Units.val h1
  revert this
  decide

/-- An example at a root of unity of order `3`: `U_q(sl₂)` over `ZMod 7` at `q = 2` acts on the
plane by `E = e₁₂`, `F = e₂₁`, `K = diag(q, q⁻¹) = diag(2, 4)`. -/
theorem exists_algHom_zetaThree :
    ∃ f : Uqsl2 zetaThree →ₐ[ZMod 7] Matrix (Fin 2) (Fin 2) (ZMod 7),
      f (UqAt.gen _ _ _ (.E ())) = !![0, 1; 0, 0] ∧ f (UqAt.gen _ _ _ (.F ())) = !![0, 0; 1, 0] ∧
        f (UqAt.gen _ _ _ (.K ())) = !![2, 0; 0, 4] ∧
        f (UqAt.gen _ _ _ (.Kinv ())) = !![4, 0; 0, 2] := by
  refine (uqsl2_exists_algHom_iff zetaThree _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [zetaThree, Matrix.mul_apply, Fin.sum_univ_two] <;>
        decide

end SlTwo

section TypeC

/-- The Cartan matrix of type `C₂` (`sp₄`), the short simple root first. -/
def cartanC2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The symmetrising integers of type `C₂`: `d = (1, 2)`, so that `d_i a_ij = d_j a_ji`. -/
def symC2 : Fin 2 → ℕ := ![1, 2]

/-- The matrices of the four-dimensional vector representation of `U_q(sp₄)` at `q = 2`, in a
basis of weight vectors of weights `ε₁, ε₂, -ε₂, -ε₁`. -/
def vectorC2 : Gen (Fin 2) → Matrix (Fin 4) (Fin 4) ℚ
  | .E i => ![!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]] i
  | .F i => ![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]] i
  | .K i => ![!![2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1 / 2],
      !![1, 0, 0, 0; 0, 4, 0, 0; 0, 0, 1 / 4, 0; 0, 0, 0, 1]] i
  | .Kinv i => ![!![1 / 2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 2],
      !![1, 0, 0, 0; 0, 1 / 4, 0, 0; 0, 0, 4, 0; 0, 0, 0, 1]] i


/-- `U_q(sp₄)` at `q = 2`, with `d = (1, 2)`, acts on `ℚ⁴` by the vector representation. -/
theorem exists_algHom_vectorC2 :
    ∃ f : UqAt cartanC2 symC2 qTwo →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      ∀ g, f (UqAt.gen cartanC2 symC2 qTwo g) = vectorC2 g := by
  have hrel : ∀ ⦃x y : FreeAlgebra ℚ (Gen (Fin 2))⦄, UqAt.Rel cartanC2 symC2 qTwo x y →
      FreeAlgebra.lift ℚ vectorC2 x = FreeAlgebra.lift ℚ vectorC2 y := by
    have one4 : (1 : Matrix (Fin 4) (Fin 4) ℚ) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    intro x y h
    cases h with
    | K_Kinv i => fin_cases i <;> simp [vectorC2, one4]
    | Kinv_K i => fin_cases i <;> simp [vectorC2, one4]
    | K_K i j => fin_cases i <;> fin_cases j <;> simp [vectorC2] <;> norm_num
    | K_E i j =>
      fin_cases i <;> fin_cases j <;>
        simp [vectorC2, cartanC2, symC2, qTwo, Matrix.smul_of] <;> norm_num
    | K_F i j =>
      fin_cases i <;> fin_cases j <;>
        simp [vectorC2, cartanC2, symC2, qTwo, Matrix.smul_of] <;> norm_num
    | E_F i =>
      fin_cases i <;> simp [vectorC2, symC2, qTwo, Matrix.smul_of]
      norm_num
    | E_F_ne i j h =>
      fin_cases i <;> fin_cases j <;> simp [vectorC2] at h ⊢
      ext a
      fin_cases a <;> rfl
    | serre_E i j h =>
      fin_cases i <;> fin_cases j <;> simp [vectorC2, cartanC2, symC2, serreSum] at h ⊢ <;>
        refine Finset.sum_eq_zero fun r hr => ?_ <;> rw [Finset.mem_range] at hr <;>
        interval_cases r <;> simp [pow_succ] <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl
    | serre_F i j h =>
      fin_cases i <;> fin_cases j <;> simp [vectorC2, cartanC2, symC2, serreSum] at h ⊢ <;>
        refine Finset.sum_eq_zero fun r hr => ?_ <;> rw [Finset.mem_range] at hr <;>
        interval_cases r <;> simp [pow_succ] <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl
  exact ⟨RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ vectorC2, hrel⟩, fun g => by
    simp [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]⟩

/-- The vector representation is well defined on classes: two noncommutative polynomials in the
letters with the same class in `U_q(sp₄)` at `q = 2` give the same matrix when the letters are
replaced by their matrices. -/
theorem exists_factorisation_vectorC2 :
    ∃ f : UqAt cartanC2 symC2 qTwo → Matrix (Fin 4) (Fin 4) ℚ,
      ∀ w, f (UqAt.of cartanC2 symC2 qTwo w) = FreeAlgebra.lift ℚ vectorC2 w := by
  obtain ⟨f, hf⟩ := exists_algHom_vectorC2
  have h : f.comp (RingQuot.mkAlgHom ℚ _) = FreeAlgebra.lift ℚ vectorC2 := by
    apply FreeAlgebra.hom_ext
    funext g
    simpa [UqAt.gen] using hf g
  exact ⟨f, fun w => DFunLike.congr_fun h w⟩

/-- The long root of `C₂` has `q₂ = q^{d₂} = 4`: `K₂ E₂ K₂⁻¹ = 16 E₂` at `q = 2`, while
`E₂ ≠ 0`; with `d = (1, 1)` the factor would be `4`. -/
theorem gen_K_mul_gen_E_mul_gen_Kinv_symC2 :
    UqAt.gen cartanC2 symC2 qTwo (.K 1) * UqAt.gen cartanC2 symC2 qTwo (.E 1) *
        UqAt.gen cartanC2 symC2 qTwo (.Kinv 1) =
      (16 : ℚ) • UqAt.gen cartanC2 symC2 qTwo (.E 1) ∧
    UqAt.gen cartanC2 symC2 qTwo (.E 1) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have h16 : (((qTwo ^ symC2 1) ^ cartanC2 1 1 : ℚˣ) : ℚ) = 16 := by
      simp [cartanC2, symC2, qTwo]
      norm_num
    rw [gen_K_mul_gen_E_mul_gen_Kinv, h16]
  · obtain ⟨f, hf⟩ := exists_algHom_vectorC2
    have := congrFun (congrFun (congrArg f h) 1) 2
    simp [hf, vectorC2] at this

/-- The Serre relations do not make the `E_i` commute: `E₁ E₂ ≠ E₂ E₁` in `U_q(sp₄)`. -/
theorem gen_E_mul_gen_E_ne :
    UqAt.gen cartanC2 symC2 qTwo (.E 0) * UqAt.gen cartanC2 symC2 qTwo (.E 1) ≠
      UqAt.gen cartanC2 symC2 qTwo (.E 1) * UqAt.gen cartanC2 symC2 qTwo (.E 0) := by
  intro h
  obtain ⟨f, hf⟩ := exists_algHom_vectorC2
  have := congrFun (congrFun (congrArg f h) 0) 2
  simp [hf, vectorC2] at this

/-- The vector representation with `K₂` replaced by `diag(1, 2, 1/2, 1)`, its value for
`d = (1, 1)`, is not a representation of `U_q(sp₄)`. -/
theorem not_exists_algHom_of_K_one :
    ¬ ∃ f : UqAt cartanC2 symC2 qTwo →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      f (UqAt.gen cartanC2 symC2 qTwo (.E 1)) = vectorC2 (.E 1) ∧
        f (UqAt.gen cartanC2 symC2 qTwo (.K 1)) =
          !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 1] := by
  rintro ⟨f, hE, hK⟩
  have h := congrArg f (gen_K_mul_gen_E cartanC2 symC2 qTwo 1 1)
  rw [map_mul, map_smul, map_mul, hE, hK] at h
  have := congrFun (congrFun h 1) 2
  simp [vectorC2, cartanC2, symC2, qTwo] at this
  norm_num at this

end TypeC

end QuantumGroup.UqAtSanity
