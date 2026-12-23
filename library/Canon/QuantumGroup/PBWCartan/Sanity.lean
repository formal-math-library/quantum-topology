/-
Tests for the Cartan elements `K_n` of a quantum group.
-/
import Canon.QuantumGroup.PBWCartan
import Canon.QuantumGroup.Grading
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the Cartan elements `K_n`

* `K_n` is the Cartan element `K_μ` of the weight `μ = ∑ n_j γ_j`, the opposite of the degree of
  the monomial `F^(n)`; so `K_{n + n'} = K_n K_{n'}`, the element attached to the `j`-th unit
  multi-index is `K_{γ_j}`, and `K_n = K_{n'}` exactly when the two weights agree.
* `K_n` is invertible, has degree `0` for the grading by the root lattice, and
  `K_n E_i = q^(μ, α_i) E_i K_n`, `K_n F_i = q^(-(μ, α_i)) F_i K_n`.
* For a longest reduced sequence the element attached to `(1, …, 1)` is `K_{2ρ}`, with `2ρ` the
  sum of the positive roots; for a reduced word and `n ≠ 0` the element `K_n` is not `1`.

In type `A₁`, with the sequence `(1)`, `K_n = K_α ^ n`.  In type `A₂`, with the sequence
`(1, 2, 1)`, the roots are `α_1`, `α_1 + α_2`, `α_2` and `K_n` is `K` at
`(n_1 + n_2) α_1 + (n_2 + n_3) α_2`; the element at the middle position is `K_{α_1 + α_2}`, not
`K_{α_2}`, and the first and the last positions give different elements.  In type `B₂`, with
the sequence `(1, 2, 1, 2)`, `K_n` is `K` at `(n_1 + 2 n_2 + n_3) α_1 + (n_2 + n_3 + n_4) α_2`.
For the word `(1, 1)` in type `A₁`, which is not reduced, the element at `(1, 1)` is `1`.
-/

namespace QuantumGroup

namespace Uq

namespace PBWCartanSanity

section General

variable {I : Type*} (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-! ### The weight of `K_n` -/

/-- Property: `K_n` is the Cartan element of the weight `∑ n_j γ_j`, the opposite of the degree
`-∑ n_j γ_j` of the monomial `F^(n)`: `K_n = K_{-|F^(n)|}`. -/
theorem pbwCartan_eq_K (i : List I) (n : Fin i.length → ℕ) :
    pbwCartan k q C i n = K k q (RootDatum.rootLattice C) (∑ j, n j • C.wordRoot i j) := by
  rw [pbwCartan, prod_ofFn_K_pow]

/-- Property: `K_{n + n'} = K_n K_{n'}`. -/
theorem pbwCartan_add (i : List I) (n n' : Fin i.length → ℕ) :
    pbwCartan k q C i (n + n') = pbwCartan k q C i n * pbwCartan k q C i n' := by
  rw [pbwCartan_eq_K, pbwCartan_eq_K, pbwCartan_eq_K, K_mul_K, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_nsmul])

/-- Value: the element attached to the `j`-th unit multi-index is `K_{γ_j}`. -/
theorem pbwCartan_single (i : List I) (j : Fin i.length) :
    pbwCartan k q C i (Pi.single j 1) = K k q (RootDatum.rootLattice C) (C.wordRoot i j) := by
  rw [pbwCartan_eq_K, Finset.sum_eq_single j (fun l _ hl => by
    rw [Pi.single_eq_of_ne hl, zero_nsmul]) (fun h => absurd (Finset.mem_univ j) h),
    Pi.single_eq_same, one_nsmul]

/-- Property: two multi-indices give the same element exactly when they have the same weight
`∑ n_j γ_j`. -/
theorem pbwCartan_eq_iff (i : List I) (n n' : Fin i.length → ℕ) :
    pbwCartan k q C i n = pbwCartan k q C i n' ↔
      ∑ j, n j • C.wordRoot i j = ∑ j, n' j • C.wordRoot i j := by
  rw [pbwCartan_eq_K, pbwCartan_eq_K]
  exact (K_injective k q (RootDatum.rootLattice C)).eq_iff

/-! ### Commutation, degree, inverse -/

/-- Property: `K_n E_l = q^(μ, α_l) E_l K_n` and `K_n F_l = q^(-(μ, α_l)) F_l K_n`, where
`μ = ∑ n_j γ_j`. -/
theorem pbwCartan_mul_E_and_F (i : List I) (n : Fin i.length → ℕ) (l : I) :
    pbwCartan k q C i n * E k q (RootDatum.rootLattice C) l =
        ((q ^ (RootDatum.rootLattice C).pairing l (∑ j, n j • C.wordRoot i j) : kˣ) : k) •
          (E k q (RootDatum.rootLattice C) l * pbwCartan k q C i n) ∧
      pbwCartan k q C i n * F k q (RootDatum.rootLattice C) l =
        ((q ^ (-(RootDatum.rootLattice C).pairing l (∑ j, n j • C.wordRoot i j)) : kˣ) : k) •
          (F k q (RootDatum.rootLattice C) l * pbwCartan k q C i n) := by
  rw [pbwCartan_eq_K]
  exact ⟨K_mul_E _ _, K_mul_F _ _⟩

/-- Property: `K_n` is invertible, with inverse the Cartan element of the weight
`-∑ n_j γ_j`, the degree of `F^(n)`. -/
theorem pbwCartan_mul_K_neg (i : List I) (n : Fin i.length → ℕ) :
    pbwCartan k q C i n * K k q (RootDatum.rootLattice C) (-∑ j, n j • C.wordRoot i j) = 1 ∧
      K k q (RootDatum.rootLattice C) (-∑ j, n j • C.wordRoot i j) * pbwCartan k q C i n = 1 := by
  rw [pbwCartan_eq_K]
  exact ⟨K_mul_K_neg _, K_neg_mul_K _⟩

/-- Link: `K_n` has degree `0` for the grading `Uq.gradedPart` by the root lattice. -/
theorem pbwCartan_mem_gradedPart (i : List I) (n : Fin i.length → ℕ) :
    pbwCartan k q C i n ∈ gradedPart k q (RootDatum.rootLattice C) 0 := by
  rw [pbwCartan_eq_K]
  refine Submodule.subset_span
    ⟨[Sum.inr (Sum.inr (∑ j, n j • C.wordRoot i j))], ?_, ?_⟩
  · simp [symbolDegree]
  · simp [generator]

/-! ### Reduced and longest words -/

/-- Property: for a reduced word and a multi-index `n ≠ 0`, the element `K_n` is not `1`: its
weight is a non-zero combination, with coefficients `≥ 0`, of positive roots. -/
theorem pbwCartan_ne_one {i : List I} (hi : C.IsReducedWord i) {n : Fin i.length → ℕ}
    (hn : n ≠ 0) : pbwCartan k q C i n ≠ 1 := by
  rw [pbwCartan_eq_K, ← K_zero (k := k) (q := q) (R := RootDatum.rootLattice C)]
  intro h
  have h0 := K_injective k q (RootDatum.rootLattice C) h
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra hcon
    exact hn (funext fun j => by simpa using fun hj => hcon ⟨j, hj⟩)
  obtain ⟨a, ha⟩ : ∃ a, C.wordRoot i j a ≠ 0 := by
    by_contra hcon
    exact C.wordRoot_ne_zero i j (Finsupp.ext fun a => by simpa using fun ha => hcon ⟨a, ha⟩)
  have hpos : ∀ l, 0 ≤ C.wordRoot i l a := fun l => CartanDatum.IsReducedWord.wordRoot_nonneg C hi l a
  have hsum := DFunLike.congr_fun h0 a
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at hsum
  have hterm : ∀ l ∈ Finset.univ, 0 ≤ (n l • C.wordRoot i l) a := fun l _ => by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos l)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum j (Finset.mem_univ j)
  rw [Finsupp.smul_apply, nsmul_eq_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hj (by exact_mod_cast hz)
  · exact ha hz

/-- Link: for a longest reduced sequence the element attached to the multi-index `(1, …, 1)`
is `K_{2ρ}`, where `2ρ = CartanDatum.twoRho` is the sum of the positive roots. -/
theorem pbwCartan_one [Fintype I] {i : List I} (hi : C.IsLongestWord i) :
    pbwCartan k q C i (fun _ => 1) = K k q (RootDatum.rootLattice C) C.twoRho := by
  classical
  rw [pbwCartan_eq_K, ← C.sum_wordRoot_eq_twoRho hi]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => one_nsmul _)

end General

section Examples

variable (k : Type*) [Field k] (q : kˣ)

open CartanDatum

/-! ### Type `A₁` -/

/-- Example: in type `A₁`, with the longest reduced sequence `(1)`, `K_n = K_α ^ n`. -/
theorem typeA1_pbwCartan (n : Fin 1 → ℕ) :
    pbwCartan k q (typeA 1) [0] n =
      K k q (RootDatum.rootLattice (typeA 1)) (Finsupp.single 0 1) ^ n 0 := by
  rw [pbwCartan_eq_K, ← K_nsmul]
  refine congrArg _ ?_
  change ∑ j : Fin 1, n j • (typeA 1).wordRoot [0] j = _
  rw [Fin.sum_univ_one]
  exact congrArg _ ((typeA 1).wordRoot_singleton 0)

/-- Value outside the source's domain: for the word `(1, 1)` in type `A₁`, which is not
reduced, the roots are `α` and `-α`, and the element attached to `(1, 1)` is `1`. -/
theorem typeA1_pbwCartan_not_reduced :
    pbwCartan k q (typeA 1) [0, 0] (fun _ => 1) = 1 := by
  rw [pbwCartan_eq_K, ← K_zero (k := k) (q := q) (R := RootDatum.rootLattice (typeA 1))]
  refine congrArg _ ?_
  have h0 : (typeA 1).wordRoot [0, 0] (0 : Fin 2) = Finsupp.single 0 1 :=
    (typeA 1).wordRoot_zero 0 [0]
  have h1 : (typeA 1).wordRoot [0, 0] (1 : Fin 2) = -Finsupp.single 0 1 := by
    have h := (typeA 1).rootLatticeReflection_single_self 0 1
    have e : (typeA 1).wordRoot [0, 0] (1 : Fin 2) =
        (typeA 1).rootLatticeReflection 0 (Finsupp.single 0 1) := rfl
    rw [e, h, Finsupp.single_neg]
  change ∑ j : Fin 2, 1 • (typeA 1).wordRoot [0, 0] j = _
  rw [Fin.sum_univ_two, one_nsmul, one_nsmul, h0, h1, add_neg_cancel]

/-! ### Type `A₂` -/

/-- Example: in type `A₂`, with the longest reduced sequence `(1, 2, 1)`, whose roots are
`α_1`, `α_1 + α_2`, `α_2`, the element `K_n` is `K` at `(n_1 + n_2) α_1 + (n_2 + n_3) α_2`. -/
theorem typeA2_pbwCartan (n : Fin 3 → ℕ) :
    pbwCartan k q (typeA 2) [0, 1, 0] n =
      K k q (RootDatum.rootLattice (typeA 2))
        (Finsupp.single 0 ((n 0 + n 1 : ℕ) : ℤ) + Finsupp.single 1 ((n 1 + n 2 : ℕ) : ℤ)) := by
  rw [pbwCartan_eq_K]
  refine congrArg _ ?_
  obtain ⟨h0, h1, h2⟩ := typeA2_wordRoot
  change ∑ j : Fin 3, n j • (typeA 2).wordRoot [0, 1, 0] j = _
  rw [Fin.sum_univ_three, h0, h1, h2]
  ext a
  fin_cases a <;> simp

/-- Non-example: in type `A₂`, with the sequence `(1, 2, 1)`, the element at the middle position
is `K_{α_1 + α_2}` and not `K_{α_2}`, the Cartan element of the letter at that position; and the
elements at the first and at the last position differ. -/
theorem typeA2_pbwCartan_ne :
    pbwCartan k q (typeA 2) [0, 1, 0] ![0, 1, 0] ≠
        K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single 1 1) ∧
      pbwCartan k q (typeA 2) [0, 1, 0] ![1, 0, 0] ≠
        pbwCartan k q (typeA 2) [0, 1, 0] ![0, 0, 1] := by
  rw [typeA2_pbwCartan, typeA2_pbwCartan, typeA2_pbwCartan]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    have h0 := DFunLike.congr_fun (K_injective k q (RootDatum.rootLattice (typeA 2)) h) 0 <;>
    simp at h0

/-! ### Type `B₂` -/

/-- Example: in type `B₂`, with `α_1` short and the longest reduced sequence `(1, 2, 1, 2)`,
whose roots are `α_1`, `2α_1 + α_2`, `α_1 + α_2`, `α_2`, the element `K_n` is `K` at
`(n_1 + 2 n_2 + n_3) α_1 + (n_2 + n_3 + n_4) α_2`. -/
theorem typeB2_pbwCartan (n : Fin 4 → ℕ) :
    pbwCartan k q typeB2 [0, 1, 0, 1] n =
      K k q (RootDatum.rootLattice typeB2)
        (Finsupp.single 0 ((n 0 + 2 * n 1 + n 2 : ℕ) : ℤ) +
          Finsupp.single 1 ((n 1 + n 2 + n 3 : ℕ) : ℤ)) := by
  rw [pbwCartan_eq_K]
  refine congrArg _ ?_
  obtain ⟨h0, h1, h2, h3⟩ := typeB2_wordRoot
  change ∑ j : Fin 4, n j • typeB2.wordRoot [0, 1, 0, 1] j = _
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ext a
  fin_cases a <;> simp
  ring

end Examples

end PBWCartanSanity

end Uq

end QuantumGroup
