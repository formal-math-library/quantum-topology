/-
Tests for the members of the Poincaré–Birkhoff–Witt bases of a quantum group and its even part.
-/
import Canon.Published3.QuantumGroup.PBWBasisElement
import Canon.QuantumGroup.EvenPart.Sanity
import Canon.QuantumGroup.PBW.Sanity
import Canon.QuantumGroup.PBWCartan.Sanity
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.TypeAOne
import Mathlib.Data.Complex.Basic

/-!
# The elements `F^(m) K_m K_γ E^(n)` and `F^(m) K_m K_γ ^ 2 E^(n)`: tests

* The two middle factors are one element of the torus part: `K` at `∑ m_r γ_r + γ`, and at
  `∑ m_r γ_r + 2 γ` for the even element (`basisElement_eq`, `evenBasisElement_eq`); the even
  element is the other one at `2 γ` (`evenBasisElement_eq_basisElement`).
* Values: `K_γ` at `m = n = 0`, `F^(m) K_m` at `n = 0`, `γ = 0`, and `E^(n)` at `m = 0`, `γ = 0`;
  for a one-letter word `F_i^((a)) K_(α_i) ^ a K_γ E_i^((b))`; for a word `i, j` with
  `a i j = -1` the second root vector is followed by `K` at `α_i + α_j`.
* Degree: the elements are homogeneous of degree `∑ n_r γ_r - ∑ m_r γ_r`.
* The bases: for a longest word the first family is a basis of `U_q(𝔤)` and the second one a basis
  of the even part (`exists_basis`, `exists_basis_evenPart`), also in the case of the source, the
  field `ℂ(v)` at `v` (`exists_basis_complex`).
* Non-examples: `K_(α_i)` is a member of the first basis that does not lie in the even part, so it
  is no member of the second one.
-/

namespace Published3

namespace PBW

namespace BasisElementSanity

open QuantumGroup Finsupp

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The element `F^(m) K_m K_γ E^(n)` with its two middle factors written as one element of the
torus part, `K` at `∑ m_r γ_r + γ`. -/
theorem basisElement_eq (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    basisElement k q C w m n γ =
      Uq.negDividedMonomial k q C w m *
          Uq.K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r + γ) *
        Uq.posDividedMonomial k q C w n := by
  rw [basisElement, Uq.PBWCartanSanity.pbwCartan_eq_K, mul_assoc (Uq.negDividedMonomial k q C w m),
    Uq.K_mul_K]

/-- The element `F^(m) K_m K_γ ^ 2 E^(n)` is the element `F^(m) K_m K_γ' E^(n)` at `γ' = 2 γ`. -/
theorem evenBasisElement_eq_basisElement (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    evenBasisElement k q C w m n γ = basisElement k q C w m n (2 • γ) := by
  rw [evenBasisElement, basisElement, Uq.K_nsmul]

/-- The element `F^(m) K_m K_γ ^ 2 E^(n)` with its two middle factors written as one element of
the torus part, `K` at `∑ m_r γ_r + 2 γ`. -/
theorem evenBasisElement_eq (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    evenBasisElement k q C w m n γ =
      Uq.negDividedMonomial k q C w m *
          Uq.K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r + 2 • γ) *
        Uq.posDividedMonomial k q C w n := by
  rw [evenBasisElement_eq_basisElement, basisElement_eq]

/-! ### Values -/

/-- At `m = n = 0` the two elements are `K_γ` and `K_γ ^ 2`. -/
theorem basisElement_zero_zero (w : List I) (γ : I →₀ ℤ) :
    basisElement k q C w 0 0 γ = Uq.K k q (RootDatum.rootLattice C) γ ∧
      evenBasisElement k q C w 0 0 γ = Uq.K k q (RootDatum.rootLattice C) γ ^ 2 := by
  have h := PBWSanity.uq_monomials_zero k q C w
  have hE : Uq.posDividedMonomial k q C w 0 = 1 := h.2.2.1
  have hF : Uq.negDividedMonomial k q C w 0 = 1 := h.2.2.2
  rw [evenBasisElement_eq, basisElement_eq, hE, hF]
  simp [Uq.K_nsmul]

/-- At `n = 0` and `γ = 0` both elements are `F^(m) K_m`, where `K_m` is `K` at `∑ m_r γ_r`. -/
theorem basisElement_neg (w : List I) (m : Fin w.length → ℕ) :
    basisElement k q C w m 0 0 =
        Uq.negDividedMonomial k q C w m *
          Uq.K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) ∧
      evenBasisElement k q C w m 0 0 =
        Uq.negDividedMonomial k q C w m *
          Uq.K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) := by
  have hE : Uq.posDividedMonomial k q C w 0 = 1 := (PBWSanity.uq_monomials_zero k q C w).2.2.1
  rw [evenBasisElement_eq, basisElement_eq, hE]
  simp

/-- At `m = 0` and `γ = 0` both elements are `E^(n)`. -/
theorem basisElement_pos (w : List I) (n : Fin w.length → ℕ) :
    basisElement k q C w 0 n 0 = Uq.posDividedMonomial k q C w n ∧
      evenBasisElement k q C w 0 n 0 = Uq.posDividedMonomial k q C w n := by
  have hF : Uq.negDividedMonomial k q C w 0 = 1 := (PBWSanity.uq_monomials_zero k q C w).2.2.2
  rw [evenBasisElement_eq, basisElement_eq, hF]
  simp [Uq.K_zero]

/-- **Value: a one-letter word.**  For the word `i` the element at `(a)`, `(b)` and `γ` is
`F_i^((a)) K_(α_i) ^ a K_γ E_i^((b))`, with the divided powers taken at `q ^ d_i`. -/
theorem basisElement_singleton (i : I) (m n : Fin 1 → ℕ) (γ : I →₀ ℤ) :
    basisElement k q C [i] m n γ =
      dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) (m 0) *
          Uq.K k q (RootDatum.rootLattice C) (single i 1) ^ m 0 *
          Uq.K k q (RootDatum.rootLattice C) γ *
        dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) (n 0) := by
  have hroot : C.wordRoot [i] ⟨0, Nat.succ_pos _⟩ = single i 1 := C.wordRoot_zero i []
  have hsum : ∑ r : Fin [i].length, m r • C.wordRoot [i] r = m 0 • single i 1 := by
    rw [← hroot]
    exact Fin.sum_univ_one _
  rw [basisElement_eq, PBWSanity.uq_negDividedMonomial_singleton,
    PBWSanity.uq_posDividedMonomial_singleton, hsum, ← Uq.K_mul_K, Uq.K_nsmul, ← mul_assoc]

/-- **Value: the generators.**  For the word `i`, at `m = n = (1)` and `γ = 0` the element is
`F_i K_(α_i) E_i`; at `m = (1)`, `n = 0` and `γ = -α_i` it is `F_i`; at `m = (1)`, `n = 0` and
`γ = α_i` the even element is `F_i K_(α_i) ^ 3`. -/
theorem basisElement_singleton_one (i : I) :
    basisElement k q C [i] (fun _ => 1) (fun _ => 1) 0 =
        Uq.F k q (RootDatum.rootLattice C) i * Uq.K k q (RootDatum.rootLattice C) (single i 1) *
          Uq.E k q (RootDatum.rootLattice C) i ∧
      basisElement k q C [i] (fun _ => 1) (fun _ => 0) (-single i 1) =
        Uq.F k q (RootDatum.rootLattice C) i ∧
      evenBasisElement k q C [i] (fun _ => 1) (fun _ => 0) (single i 1) =
        Uq.F k q (RootDatum.rootLattice C) i *
          Uq.K k q (RootDatum.rootLattice C) (single i 1) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [basisElement_singleton]
    simp [dividedPower_one, Uq.K_zero]
  · rw [basisElement_singleton, mul_assoc (dividedPowerB _ _ _), pow_one, Uq.K_mul_K,
      add_neg_cancel, Uq.K_zero]
    simp [dividedPower_one, dividedPower_zero]
  · rw [evenBasisElement_eq_basisElement, basisElement_singleton, Uq.K_nsmul, mul_assoc
      (dividedPowerB _ _ _), ← pow_add]
    simp [dividedPower_one, dividedPower_zero]

/-- **Value: a two-letter word.**  For the word `i, j` with `a i j = -1`, at the second unit
vector `m = (0, 1)`, `n = 0` and `γ = 0` the element is
`(F_j F_i - q_i F_i F_j) K_(α_i + α_j)`: the second root vector of the word followed by `K` at its
root, which is not simple. -/
theorem basisElement_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) :
    basisElement k q C [i, j] (Pi.single 1 1) 0 0 =
      (Uq.F k q (RootDatum.rootLattice C) j * Uq.F k q (RootDatum.rootLattice C) i -
          ((q ^ C.d i : kˣ) : k) •
            (Uq.F k q (RootDatum.rootLattice C) i * Uq.F k q (RootDatum.rootLattice C) j)) *
        Uq.K k q (RootDatum.rootLattice C) (single i 1 + single j 1) := by
  have hroot : C.wordRoot [i, j] (1 : Fin 2) = single i 1 + single j 1 := by
    have h1 : C.wordRoot [i, j] (1 : Fin 2) = C.rootLatticeReflection i (single j 1) := rfl
    rw [h1, C.rootLatticeReflection_single, one_mul, h, sub_eq_add_neg, ← Finsupp.single_neg,
      neg_neg, add_comm]
  have hsum : ∑ r : Fin [i, j].length, (Pi.single 1 1 : Fin 2 → ℕ) r • C.wordRoot [i, j] r =
      single i 1 + single j 1 := by
    rw [← hroot]
    refine (Fin.sum_univ_two _).trans ?_
    simp
  have h0 := (basisElement_neg k q C [i, j] (Pi.single 1 1 : Fin 2 → ℕ)).1
  rw [hsum, PBWSanity.uq_negDividedMonomial_pair k q C hij h] at h0
  refine h0.trans ?_
  simp [dividedPower_zero, dividedPower_one]

/-- **Degrees.**  The elements `F^(m) K_m K_γ E^(n)` and `F^(m) K_m K_γ ^ 2 E^(n)` are homogeneous
of degree `∑ n_r γ_r - ∑ m_r γ_r` for the grading of the quantum group by the root lattice. -/
theorem basisElement_mem_gradedPart (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    basisElement k q C w m n γ ∈ Uq.gradedPart k q (RootDatum.rootLattice C)
        (∑ r, n r • C.wordRoot w r - ∑ r, m r • C.wordRoot w r) ∧
      evenBasisElement k q C w m n γ ∈ Uq.gradedPart k q (RootDatum.rootLattice C)
        (∑ r, n r • C.wordRoot w r - ∑ r, m r • C.wordRoot w r) := by
  have key : ∀ γ : I →₀ ℤ, basisElement k q C w m n γ ∈
      Uq.gradedPart k q (RootDatum.rootLattice C)
        (∑ r, n r • C.wordRoot w r - ∑ r, m r • C.wordRoot w r) := by
    intro γ
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (PBWSanity.uq_dividedMonomial_mem_gradedPart k q C w m).2
      (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r + γ)))
      (PBWSanity.uq_dividedMonomial_mem_gradedPart k q C w n).1
    rw [add_zero, neg_add_eq_sub] at h
    rw [basisElement_eq]
    exact h
  exact ⟨key γ, by rw [evenBasisElement_eq_basisElement]; exact key _⟩

/-! ### The bases of a longest word -/

variable {k q C}

/-- **The bases of a longest word.**  For `q` not a root of unity, `2 ≠ 0` in `k` and a reduced
word `w` of the longest element of the Weyl group, the elements `F^(m) K_m K_γ E^(n)` are a basis
of `U_q(𝔤)` and the elements `F^(m) K_m K_γ ^ 2 E^(n)` are a basis of its even part. -/
theorem exists_basis (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h2 : (2 : k) ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) :
    (∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) k
        (Uq k q (RootDatum.rootLattice C)),
      ∀ m n γ, b (m, n, γ) = basisElement k q C w m n γ) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) k
        (Uq.evenPart k q (RootDatum.rootLattice C)),
      ∀ m n γ, (b (m, n, γ) : Uq k q (RootDatum.rootLattice C)) =
        evenBasisElement k q C w m n γ := by
  have hfin : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨hdeg, -, ⟨hE, hEs⟩, hF, hFs⟩ := Uq.linearIndependent_pbwMonomial
    (CartanDatum.IsLongestWord.isFiniteType C hw) hq hw
  obtain ⟨-, ⟨b, hb⟩, b', hb'⟩ := Uq.pbw_basis_dividedPowers_of_linearIndependent hq h2 w
    (fun r => (hdeg r).2) hE hEs hF hFs
  refine ⟨⟨b, fun m n γ => ?_⟩, b', fun m n γ => ?_⟩
  · rw [hb, basisElement, Uq.PBWCartanSanity.pbwCartan_eq_K]
    rfl
  · rw [hb', evenBasisElement, Uq.PBWCartanSanity.pbwCartan_eq_K]
    rfl

/-- **The case of the source.**  Over the field `ℂ(v)` of rational functions, at `q = v`, the two
families of a longest word are bases of the quantum group and of its even part. -/
theorem exists_basis_complex {w : List I} (hw : C.IsLongestWord w) :
    (∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) (RatFunc ℂ)
        (Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)),
      ∀ m n γ, b (m, n, γ) =
        basisElement (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w m n γ) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) (RatFunc ℂ)
        (Uq.evenPart (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)),
      ∀ m n γ, (b (m, n, γ) :
          Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) =
        evenBasisElement (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w m n γ :=
  exists_basis (fun n hn h => hn (by
    exact_mod_cast ratFuncX_zpow_eq_one (n : ℤ) (by rw [zpow_natCast]; exact h))) two_ne_zero hw

/-! ### Non-examples -/

/-- **A non-example.**  For `2 ≠ 0` in `k` the element at `m = n = 0` and `γ = α_i`, which is
`K_(α_i)`, does not lie in the even part of the quantum group: it is none of the even elements of
a longest word. -/
theorem basisElement_notMem_evenPart (h2 : (2 : k) ≠ 0) (w : List I) (i : I) :
    basisElement k q C w 0 0 (single i 1) ∉ Uq.evenPart k q (RootDatum.rootLattice C) := by
  rw [(basisElement_zero_zero k q C w _).1]
  exact EvenPartSanity.K_single_notMem_evenPart h2 i

end BasisElementSanity

end PBW

end Published3
