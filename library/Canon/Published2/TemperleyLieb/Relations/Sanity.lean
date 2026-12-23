import Canon.Published2.TemperleyLieb.Relations
import Canon.TemperleyLieb.Presented.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Temperley–Lieb relations

Examples: the diagrams with one cup and one cap; the generators of the presented algebra; the two
`2 × 2` matrices by which the algebra on three strands acts on the link states with one defect.
Properties: elements satisfy the relations exactly when they are the images of the diagrams with one
cup and one cap under a homomorphism from the Temperley–Lieb algebra; homomorphisms keep the
relations, and so does the opposite order of the elements; a change of sign changes the sign of the
loop value; for an invertible loop value they are the relations of Jones between projections.
Non-examples: families that each fail exactly one of the relations.
-/

namespace Published2.TemperleyLiebRelationsSanity

open Published2.TemperleyLieb TemperleyLiebB

section examples

variable {k : Type*} [CommRing k] {δ : k}

/-- The diagrams with one cup and one cap satisfy the relations. -/
theorem relations_diagrams (N : ℕ) :
    Relations δ fun i : Fin N => TL.gen k δ (i : ℕ) (Nat.succ_lt_succ i.2) :=
  ⟨fun _ => TL.gen_mul_self _ _,
    fun _ _ h => TL.gen_mul_gen_mul_gen _ _ _ _ (h.imp Eq.symm Eq.symm),
    fun _ _ h => TL.gen_mul_gen_comm _ _ _ h⟩

/-- The generators of the presented Temperley–Lieb algebra satisfy the relations. -/
theorem relations_presented (N : ℕ) : Relations δ (PresentedTL.gen k δ (N + 1)) :=
  ⟨PresentedSanity.gen_mul_self, PresentedSanity.gen_mul_gen_mul_gen,
    fun i j h => PresentedSanity.gen_mul_gen_comm i j (Or.inl h)⟩

/-- The matrices of the two generators on three strands, in the basis of the two link states with
one defect. -/
theorem relations_matrices :
    Relations δ (![!![δ, 1; 0, 0], !![0, 0; 1, δ]] : Fin 2 → Matrix (Fin 2) (Fin 2) k) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => by omega⟩
  · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  · fin_cases i <;> fin_cases j <;> simp at h <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp

end examples

section properties

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {δ : R} {N : ℕ}

/-- The images of elements with the relations under a homomorphism have the relations. -/
theorem relations_map {e : Fin N → A} (h : Relations δ e) (f : A →ₐ[R] B) :
    Relations δ fun i => f (e i) :=
  ⟨fun i => by rw [← map_mul, h.mul_self, map_smul],
    fun i j hij => by rw [← map_mul, ← map_mul, h.mul_mul_self i j hij],
    fun i j hij => (h.commute i j hij).map f⟩

/-- The relations do not depend on the direction in which the elements are numbered. -/
theorem relations_rev {e : Fin N → A} (h : Relations δ e) : Relations δ fun i => e i.rev :=
  ⟨fun i => h.mul_self _,
    fun i j hij => h.mul_mul_self _ _ (by rw [Fin.val_rev, Fin.val_rev]; omega),
    fun i j hij => (h.commute _ _ (by rw [Fin.val_rev, Fin.val_rev]; omega)).symm⟩

/-- The negatives of elements with the relations have the relations with the loop value `-δ`. -/
theorem relations_neg {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {δ : k} {e : Fin N → A}
    (h : Relations δ e) : Relations (-δ) fun i => -e i :=
  ⟨fun i => by rw [neg_mul_neg, h.mul_self, neg_smul, smul_neg, neg_neg],
    fun i j hij => by rw [neg_mul_neg, mul_neg, h.mul_mul_self i j hij],
    fun i j hij => (h.commute i j hij).neg_left.neg_right⟩

/-- **The universal property of the Temperley–Lieb algebra**: elements have the relations exactly
when they are the images of the diagrams with one cup and one cap under a homomorphism. -/
theorem relations_iff_exists_algHom {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {δ : k}
    (e : Fin N → A) :
    Relations δ e ↔ ∃ f : TL k δ (N + 1) →ₐ[k] A,
      ∀ i : Fin N, f (TL.gen k δ (i : ℕ) (Nat.succ_lt_succ i.2)) = e i := by
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => ?_⟩
  · obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (n := N + 1) (δ := δ)
      (fun i => if hi : i < N then e ⟨i, hi⟩ else 0)
      (fun i hi => by
        rw [dif_pos (Nat.lt_of_succ_lt_succ hi)]
        exact h.mul_self _)
      (fun i j hi hj hij => by
        rw [dif_pos (Nat.lt_of_succ_lt_succ hi), dif_pos (Nat.lt_of_succ_lt_succ hj)]
        exact h.mul_mul_self _ _ (hij.symm.imp Eq.symm Eq.symm))
      (fun i j hi hj hij => by
        rw [dif_pos (Nat.lt_of_succ_lt_succ hi), dif_pos (Nat.lt_of_succ_lt_succ hj)]
        exact h.commute _ _ hij)
    exact ⟨f, fun i => by rw [hf, dif_pos i.2]⟩
  · rw [← funext hf]
    exact relations_map (relations_diagrams N) f

/-- For an invertible loop value `δ`, multiples `δ p i` satisfy the relations exactly when the `p i`
are idempotents with the relations of Jones: `p i * p j * p i = δ⁻² p i` for neighbours, and
otherwise `p i` and `p j` commute. -/
theorem relations_smul_iff (δ : Rˣ) (p : Fin N → A) :
    (Relations (δ : R) fun i => (δ : R) • p i) ↔
      (∀ i, IsIdempotentElem (p i)) ∧
      (∀ i j : Fin N, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        p i * p j * p i = ((δ⁻¹ ^ 2 : Rˣ) : R) • p i) ∧
      ∀ i j : Fin N, (i : ℕ) + 1 < j → p i * p j = p j * p i := by
  have hδ : Function.Injective fun x : A => (δ : R) • x := fun x y h => by
    simpa only [smul_smul, Units.inv_mul, one_smul] using congrArg (((δ⁻¹ : Rˣ) : R) • ·) h
  have h2 (i : Fin N) : (δ : R) • p i * (δ : R) • p i = (δ : R) • ((δ : R) • (p i * p i)) := by
    rw [smul_mul_assoc, mul_smul_comm]
  have h3 (i j : Fin N) : (δ : R) • p i * (δ : R) • p j * (δ : R) • p i =
      (δ : R) • ((δ : R) • ((δ : R) • (p i * p j * p i))) := by
    simp only [smul_mul_assoc, mul_smul_comm]
  have h4 (i j : Fin N) : Commute ((δ : R) • p i) ((δ : R) • p j) ↔ p i * p j = p j * p i := by
    rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_smul, ← smul_smul,
      hδ.eq_iff, hδ.eq_iff]
  have h5 (x : A) : (δ : R) • ((δ : R) • (((δ⁻¹ ^ 2 : Rˣ) : R) • x)) = x := by
    rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, pow_two, mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel, Units.val_one, one_smul]
  constructor
  · refine fun h => ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => (h4 i j).1 (h.commute i j hij)⟩
    · exact hδ (hδ ((h2 i).symm.trans (h.mul_self i)))
    · refine hδ (hδ (hδ ((h3 i j).symm.trans ((h.mul_mul_self i j hij).trans ?_))))
      exact congrArg ((δ : R) • ·) (h5 (p i)).symm
  · rintro ⟨hp, hpp, hc⟩
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => (h4 i j).2 (hc i j hij)⟩
    · rw [h2, hp i]
    · rw [h3, hpp i j hij, h5]

end properties

section nonexamples

/-- The number `2` satisfies the relations with the loop value `2`, but the pair `2, 2` does not:
its elements do not absorb each other. -/
theorem not_relations_two_two :
    Relations (2 : ℤ) (![2] : Fin 1 → ℤ) ∧ ¬ Relations (2 : ℤ) (![2, 2] : Fin 2 → ℤ) :=
  ⟨⟨by decide, by decide, fun i j h => by omega⟩,
    fun h => absurd (h.mul_mul_self 0 1 (Or.inl rfl)) (by decide)⟩

/-- The number `1` satisfies the relations with the loop value `1` but not with the loop value
`2`. -/
theorem not_relations_one :
    Relations (1 : ℤ) (![1, 1] : Fin 2 → ℤ) ∧ ¬ Relations (2 : ℤ) (![1, 1] : Fin 2 → ℤ) :=
  ⟨⟨by decide, by decide, fun i j h => by omega⟩, fun h => absurd (h.mul_self 0) (by decide)⟩

/-- The pair `0, 1` does not satisfy the relations with the loop value `1`, in whichever order it is
taken: `0` absorbs `1`, but `1` does not absorb `0`. -/
theorem not_relations_zero_one :
    ¬ Relations (1 : ℤ) (![0, 1] : Fin 2 → ℤ) ∧ ¬ Relations (1 : ℤ) (![1, 0] : Fin 2 → ℤ) :=
  ⟨fun h => absurd (h.mul_mul_self 1 0 (Or.inr rfl)) (by decide),
    fun h => absurd (h.mul_mul_self 0 1 (Or.inl rfl)) (by decide)⟩

/-- Two idempotent matrices that absorb each other satisfy the relations with the loop value `1`
when they are neighbours, but not when they are the first and the last of three elements, since they
do not commute. -/
theorem not_relations_far :
    Relations (1 : ℤ) (![!![1, 0; 0, 0], !![1, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ Relations (1 : ℤ) (![!![1, 0; 0, 0], !![1, 0; 0, 0], !![1, 1; 0, 0]] :
        Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨⟨by decide, by decide, fun i j h => by omega⟩,
    fun h => absurd (h.commute 0 2 (by decide)).eq (by decide)⟩

end nonexamples

end Published2.TemperleyLiebRelationsSanity
