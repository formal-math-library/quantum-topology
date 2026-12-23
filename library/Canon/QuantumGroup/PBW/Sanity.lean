/-
Tests for the ordered monomials in the root vectors of a word.
-/
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.UhRootVectorTheta
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.RootVector.Sanity
import Canon.RootSystem.ReducedWord
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for PBW monomials

Values of the four kinds of ordered monomials at four families of elements of an algebra: for
the empty word, for one-letter and two-letter words, and for matrix units, where the order of
the factors and the parameter of the divided powers are visible.

Degrees: in an algebra graded by the root lattice whose generators have the degrees of `E_j`,
`F_j`, `K_j`, the monomials `e^m`, `E^(n)` of any word are homogeneous of degree
`∑ r, m r • γ_r` and the monomials `f^n`, `F^(m)` of the opposite degree; this holds in
`U_q(𝔤)` for its grading by the root lattice (`pbwMonomial_mem_gradedPart`,
`pbwDivided_mem_gradedPart`).

The monomials of `U_q(𝔤)` and of `U_h(𝔤)`: their values for the empty word, for one-letter
words (powers and divided powers of the generators, with the quantum factorial at
`q_i = q ^ d i`), for two-letter words `[i, j]` with `a i j = -1` and for the word `[i, i]`,
where the order of the factors is visible; the two normalisations compared; the degrees of the
monomials of `U_q(𝔤)`; and, in `U_h(𝔤)`, that the quantum factorials are units, so that
`[n]! E^(n) = E_i ^ n`.

Identity (66) of Habiro and Lê, for every word: a monomial in divided powers times the quantum
factorials of its exponents is the product of the powers of the root vectors in decreasing
order.  In `U_h(𝔤)` this holds for all exponents (`uh_prod_qFactorial_smul_dividedMonomial`,
and `uh_prod_braceFactorial_smul_posDividedMonomial` in the form of the source); in `U_q(𝔤)`
when the factorials do not vanish, in particular for `q` not a root of unity
(`uq_prod_qFactorial_smul_dividedMonomial`), while the monomial is `0` when one of them
vanishes (`uq_dividedMonomial_eq_zero_of_qFactorial_eq_zero`).  The monomials of `U_h(𝔤)` are
weight vectors for the elements `H_i`, of weights `∑ r, n_r γ_r` and `-∑ r, n_r γ_r`
(`uh_dividedMonomial_weight`).

Bases: for a datum of finite type, `q` not a root of unity and a longest word, the monomials
`e^m` and `E^(n)` of `U_q(𝔤)` are linearly independent and span `U⁺`, and the monomials `f^n`
and `F^(m)` are linearly independent and span `U⁻` (`uq_pbwMonomial_linearIndependent_span`,
`uq_dividedMonomial_linearIndependent_span`).

The six monomials are the values of the four general products at the generators of `U_q(𝔤)` and
of `U_h(𝔤)` (`uq_posPBWMonomial_eq_pbwMonomialE` and the five theorems after it).

A longest word: for the word `[0, 1, 0]` of type `A₂`, whose three root vectors are distinct, the
four monomials of `U_q(𝔰𝔩₃)` with exponents `(1, 0, 1)` are computed in the vector representation
at `q = 2`; the increasing order of `e^m` and the decreasing order of `f^n`, `E^(n)`, `F^(m)`
give different matrices from the opposite orders; such a representation exists
(`exists_isVectorRep_uq_pbwMonomial_010`).  In `U_h(𝔰𝔩₃)` the monomials `E^(n)` of the
word `[1, 0, 1]` and `F^(m)` of the word `[0, 1, 0]` with exponents `(1, 0, 1)` act in the
vector representation by the matrix units `e_(02)` and `e_(20)`; the opposite orders give `0`.
-/

namespace QuantumGroup

namespace PBWSanity

open Matrix CartanDatum

section General

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
variable (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- All four monomials of the empty word are `1`. -/
theorem monomials_of_nil (m : Fin 0 → ℕ) :
    pbwMonomialE v C e f g ginv [] m = 1 ∧ pbwMonomialF v C e f g ginv [] m = 1 ∧
      pbwDividedE v C e f g ginv [] m = 1 ∧ pbwDividedF v C e f g ginv [] m = 1 :=
  ⟨pbwMonomialE_nil v C e f g ginv m, pbwMonomialF_nil v C e f g ginv m,
    pbwDividedE_nil v C e f g ginv m, pbwDividedF_nil v C e f g ginv m⟩

/-- With all exponents `0` the monomials `e^m` and `f^n` are `1`, for every word. -/
theorem monomials_of_zero (w : List I) :
    pbwMonomialE v C e f g ginv w (fun _ => 0) = 1 ∧
      pbwMonomialF v C e f g ginv w (fun _ => 0) = 1 := by
  simp [pbwMonomialE, pbwMonomialF, List.ofFn_const]

/-- With all exponents `0` the monomials `E^(n)` and `F^(m)` are `1`, for every word. -/
theorem divided_of_zero (w : List I) :
    pbwDividedE v C e f g ginv w (fun _ => 0) = 1 ∧
      pbwDividedF v C e f g ginv w (fun _ => 0) = 1 := by
  simp [pbwDividedE, pbwDividedF, dividedPower_zero, List.ofFn_const]

/-- For a one-letter word the monomials are the powers of the generators. -/
theorem monomials_of_singleton (i : I) (m : Fin 1 → ℕ) :
    pbwMonomialE v C e f g ginv [i] m = e i ^ m 0 ∧
      pbwMonomialF v C e f g ginv [i] m = f i ^ m 0 :=
  ⟨pbwMonomialE_singleton v C e f g ginv i m, pbwMonomialF_singleton v C e f g ginv i m⟩

/-- For a one-letter word the two normalisations differ by the inverse of the quantum
factorial at `v ^ d i`. -/
theorem divided_eq_smul_monomial (i : I) (n : Fin 1 → ℕ) :
    pbwDividedE v C e f g ginv [i] n =
        Ring.inverse (qFactorial (v ^ C.d i) (n 0)) • pbwMonomialE v C e f g ginv [i] n ∧
      pbwDividedF v C e f g ginv [i] n =
        Ring.inverse (qFactorial (v ^ C.d i) (n 0)) • pbwMonomialF v C e f g ginv [i] n := by
  rw [pbwDividedE_singleton, pbwDividedF_singleton, pbwMonomialE_singleton,
    pbwMonomialF_singleton]
  exact ⟨rfl, rfl⟩

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `e^m` is
`E_i^(m_1) (E_i E_j - v_i⁻¹ E_j E_i)^(m_2)` and the monomial `f^n` is
`(F_j F_i - v_i F_i F_j)^(n_2) F_i^(n_1)`. -/
theorem monomials_of_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (m : Fin 2 → ℕ) :
    pbwMonomialE v C e f g ginv [i, j] m =
        e i ^ m 0 * (e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i)) ^ m 1 ∧
      pbwMonomialF v C e f g ginv [i, j] m =
        (f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j)) ^ m 1 * f i ^ m 0 := by
  rw [pbwMonomialE_pair, pbwMonomialF_pair,
    rootVectorE_pair_of_cartan_eq_neg_one v e f g ginv hij h,
    rootVectorF_pair_of_cartan_eq_neg_one v e f g ginv hij h]
  exact ⟨rfl, rfl⟩

end General

/-! ### With matrix units: the order of the factors -/

/-- In type `A₃` the simple roots `α_0` and `α_2` are orthogonal, so the root vectors of the
word `[0, 2]` are the two generators.  With the matrix units `e_0 = E₁₂` and `e_2 = E₂₁`, the
monomial `e^m` at `m = (1, 1)` is `E₁₂ E₂₁ = E₁₁`: increasing order. -/
theorem matrix_pbwMonomialE :
    pbwMonomialE (1 : ℚˣ) (typeA 3)
      (![!![0, 1; 0, 0], 0, !![0, 0; 1, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
      (fun _ => 0) (fun _ => 1) (fun _ => 1) [0, 2] ![1, 1] = !![1, 0; 0, 0] := by
  rw [pbwMonomialE_pair, rootVectorE_pair_of_cartan_eq_zero _ _ _ _ _ (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, pow_one, Matrix.mul_fin_two]
  norm_num

/-- With the matrix units `f_0 = E₁₂` and `f_2 = E₂₁`, the monomial `f^n` at `n = (1, 1)` is
`E₂₁ E₁₂ = E₂₂`: decreasing order. -/
theorem matrix_pbwMonomialF :
    pbwMonomialF (1 : ℚˣ) (typeA 3) (fun _ => 0)
      (![!![0, 1; 0, 0], 0, !![0, 0; 1, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
      (fun _ => 1) (fun _ => 1) [0, 2] ![1, 1] = !![0, 0; 0, 1] := by
  rw [pbwMonomialF_pair, rootVectorF_pair_of_cartan_eq_zero _ _ _ _ _ (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, pow_one, Matrix.mul_fin_two]
  norm_num

/-- With the matrix units `e_0 = E₁₂` and `e_2 = E₂₁`, the monomial `E^(n)` at `n = (1, 1)` is
`E₂₁ E₁₂ = E₂₂`: decreasing order. -/
theorem matrix_pbwDividedE :
    pbwDividedE (1 : ℚˣ) (typeA 3)
      (![!![0, 1; 0, 0], 0, !![0, 0; 1, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
      (fun _ => 0) (fun _ => 1) (fun _ => 1) [0, 2] ![1, 1] = !![0, 0; 0, 1] := by
  rw [pbwDividedE_pair, rootVectorE_pair_of_cartan_eq_zero _ _ _ _ _ (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, dividedPower_one, Matrix.mul_fin_two]
  norm_num

/-- With the matrix units `f_0 = E₁₂` and `f_2 = E₂₁`, the monomial `F^(m)` at `m = (1, 1)` is
`E₂₁ E₁₂ = E₂₂`: decreasing order. -/
theorem matrix_pbwDividedF :
    pbwDividedF (1 : ℚˣ) (typeA 3) (fun _ => 0)
      (![!![0, 1; 0, 0], 0, !![0, 0; 1, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
      (fun _ => 1) (fun _ => 1) [0, 2] ![1, 1] = !![0, 0; 0, 1] := by
  rw [pbwDividedF_pair, rootVectorF_pair_of_cartan_eq_zero _ _ _ _ _ (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, dividedPower_one, Matrix.mul_fin_two]
  norm_num

/-! ### The parameter of the divided powers -/

/-- In type `B₂` the second simple root is long, with symmetrizer `2`: at `v = 2` its divided
square is taken at `v ^ 2 = 4`, so the monomial `E^(2)` of the word `[1]` at `e = 1` is
`1 / [2]_4! = 1 / (4 + 1/4) = 4 / 17`. -/
theorem typeB2_pbwDividedE :
    pbwDividedE (Units.mk0 (2 : ℚ) two_ne_zero) typeB2 (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) [1] (fun _ => 2) = 4 / 17 := by
  rw [pbwDividedE_singleton]
  have hd : typeB2.d 1 = 2 := rfl
  rw [hd, dividedPowerB, qFactorial_two]
  norm_num [Ring.inverse_eq_inv']

/-- The same value for the monomial `F^(2)` of the word `[1]` in type `B₂` at `f = 1`. -/
theorem typeB2_pbwDividedF :
    pbwDividedF (Units.mk0 (2 : ℚ) two_ne_zero) typeB2 (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) [1] (fun _ => 2) = 4 / 17 := by
  rw [pbwDividedF_singleton]
  have hd : typeB2.d 1 = 2 := rfl
  rw [hd, dividedPowerB, qFactorial_two]
  norm_num [Ring.inverse_eq_inv']

section Degrees

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (𝒜 : (I →₀ ℤ) → Submodule k B) [SetLike.GradedMonoid 𝒜]
  (e f g ginv : I → B)

omit [DecidableEq I] in
/-- A product, in decreasing order of the index, of homogeneous elements is homogeneous of
the sum of their degrees. -/
theorem prod_reverse_ofFn_mem_graded {n : ℕ} (d : Fin n → I →₀ ℤ) (x : Fin n → B)
    (h : ∀ r, x r ∈ 𝒜 (d r)) : (List.ofFn x).reverse.prod ∈ 𝒜 (∑ r, d r) := by
  have h1 := SetLike.list_prod_map_mem_graded (A := 𝒜) (List.finRange n).reverse d x
    (fun j _ => h j)
  rwa [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map,
    ← List.ofFn_eq_map, List.sum_ofFn] at h1

/-- In an algebra graded by the root lattice in which `e j` has degree the simple root `α_j`,
`f j` degree `-α_j` and `g j`, `ginv j` degree `0`, the monomial `e^m` of any word is
homogeneous of degree `∑ r, m r • γ_r`, where `γ_r` is the root of position `r`. -/
theorem pbwMonomialE_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (m : Fin w.length → ℕ) :
    pbwMonomialE v C e f g ginv w m ∈ 𝒜 (∑ r, m r • C.wordRoot w r) := by
  have h := SetLike.list_prod_ofFn_mem_graded (A := 𝒜) (fun r => m r • C.wordRoot w r)
    (fun r => rootVectorE v C e f g ginv w r ^ m r) fun r => SetLike.pow_mem_graded (m r)
      (RootVectorSanity.rootVectorE_mem_graded v C 𝒜 e f g ginv he hf hg hginv w r)
  rwa [List.sum_ofFn] at h

/-- Under the same hypotheses the monomial `f^n` of any word is homogeneous of degree
`-∑ r, n r • γ_r`. -/
theorem pbwMonomialF_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (n : Fin w.length → ℕ) :
    pbwMonomialF v C e f g ginv w n ∈ 𝒜 (-∑ r, n r • C.wordRoot w r) := by
  rw [← Finset.sum_neg_distrib]
  refine prod_reverse_ofFn_mem_graded 𝒜 (fun r => -(n r • C.wordRoot w r)) _ fun r => ?_
  have h := SetLike.pow_mem_graded (n r)
    (RootVectorSanity.rootVectorF_mem_graded v C 𝒜 e f g ginv he hf hg hginv w r)
  rwa [smul_neg] at h

/-- Under the same hypotheses the monomial `E^(n)` in divided powers of any word is
homogeneous of degree `∑ r, n r • γ_r`. -/
theorem pbwDividedE_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (n : Fin w.length → ℕ) :
    pbwDividedE v C e f g ginv w n ∈ 𝒜 (∑ r, n r • C.wordRoot w r) :=
  prod_reverse_ofFn_mem_graded 𝒜 (fun r => n r • C.wordRoot w r) _ fun r =>
    RootVectorSanity.dividedPower_mem_graded (v ^ C.d (w.get r)) 𝒜
      (RootVectorSanity.rootVectorE_mem_graded v C 𝒜 e f g ginv he hf hg hginv w r) (n r)

/-- Under the same hypotheses the monomial `F^(m)` in divided powers of any word is
homogeneous of degree `-∑ r, m r • γ_r`. -/
theorem pbwDividedF_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (m : Fin w.length → ℕ) :
    pbwDividedF v C e f g ginv w m ∈ 𝒜 (-∑ r, m r • C.wordRoot w r) := by
  rw [← Finset.sum_neg_distrib]
  refine prod_reverse_ofFn_mem_graded 𝒜 (fun r => -(m r • C.wordRoot w r)) _ fun r => ?_
  have h := RootVectorSanity.dividedPower_mem_graded (v ^ C.d (w.get r)) 𝒜
    (RootVectorSanity.rootVectorF_mem_graded v C 𝒜 e f g ginv he hf hg hginv w r) (m r)
  rwa [smul_neg] at h

end Degrees

section UqDegrees

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
  (μ ν : I → I →₀ ℤ)

/-- In `U_q(𝔤)` with torus part indexed by the root lattice the monomial `f^n` of any word is
homogeneous of degree `-∑ r, n r • γ_r` and the monomial `e^m` of degree `∑ r, m r • γ_r`, for
the grading by the root lattice. -/
theorem pbwMonomial_mem_gradedPart (w : List I) (m : Fin w.length → ℕ) :
    pbwMonomialF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w m
        ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r) ∧
      pbwMonomialE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w m
        ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) :=
  ⟨pbwMonomialF_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
      (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
      (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w m,
    pbwMonomialE_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
      (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
      (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w m⟩

/-- In `U_q(𝔤)` with torus part indexed by the root lattice the monomial `F^(m)` in divided
powers of any word is homogeneous of degree `-∑ r, m r • γ_r`, and `E^(m)` of degree
`∑ r, m r • γ_r`, for the grading by the root lattice. -/
theorem pbwDivided_mem_gradedPart (w : List I) (m : Fin w.length → ℕ) :
    pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w m
        ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r) ∧
      pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w m
        ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) :=
  ⟨pbwDividedF_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
      (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
      (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w m,
    pbwDividedE_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
      (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
      (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
      (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w m⟩

end UqDegrees

/-- A list `List.ofFn f` in a monoid all of whose entries except that of index `r` are `1` has
product `f r`, and so has its reverse. -/
theorem prod_ofFn_of_forall_ne_eq_one {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) (r : Fin n)
    (h : ∀ s, s ≠ r → f s = 1) :
    (List.ofFn f).prod = f r ∧ (List.ofFn f).reverse.prod = f r := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    induction r using Fin.cases with
    | zero =>
      have h1 : ∀ x ∈ List.ofFn (fun i : Fin n => f i.succ), x = 1 := by
        intro x hx
        obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact h _ (Fin.succ_ne_zero s)
      have h2 : ∀ x ∈ (List.ofFn (fun i : Fin n => f i.succ)).reverse, x = 1 :=
        fun x hx => h1 x (List.mem_reverse.1 hx)
      rw [List.prod_eq_one h1, List.prod_eq_one h2, mul_one, one_mul]
      exact ⟨rfl, rfl⟩
    | succ r' =>
      have h0 : f 0 = 1 := h 0 (Fin.succ_ne_zero r').symm
      obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) r'
        (fun s hs => h _ (fun e => hs (Fin.succ_injective _ e)))
      rw [h0, one_mul, mul_one, h1, h2]
      exact ⟨rfl, rfl⟩

section Factorials

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
variable (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- If the quantum factorials `[n_r]!`, at `v ^ d` for the letter at position `r`, are units,
then `(∏ r, [n_r]!) • E^(n)` is the product of the powers `e_r ^ n_r` of the root vectors in
decreasing order of `r`, and `(∏ r, [n_r]!) • F^(n)` is the monomial `f^n`. -/
theorem prod_qFactorial_smul_divided (w : List I) (n : Fin w.length → ℕ)
    (hn : ∀ r, IsUnit (qFactorial (v ^ C.d (w.get r)) (n r))) :
    (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) • pbwDividedE v C e f g ginv w n =
        (List.ofFn fun r => rootVectorE v C e f g ginv w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) • pbwDividedF v C e f g ginv w n =
        pbwMonomialF v C e f g ginv w n := by
  have h1 : (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) *
      ∏ r, Ring.inverse (qFactorial (v ^ C.d (w.get r)) (n r)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ => Ring.mul_inverse_cancel _ (hn r)
  rw [pbwDividedE_eq_smul, pbwDividedF_eq_smul, smul_smul, smul_smul, h1, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

end Factorials

/-! ### The monomials of `U_q(𝔤)` -/

section quantized

open Finsupp

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- All four monomials of `U_q(𝔤)` of the empty word are `1`. -/
theorem uq_monomials_nil (m : Fin 0 → ℕ) :
    Uq.posPBWMonomial k q C [] m = 1 ∧ Uq.negPBWMonomial k q C [] m = 1 ∧
      Uq.posDividedMonomial k q C [] m = 1 ∧ Uq.negDividedMonomial k q C [] m = 1 :=
  ⟨pbwMonomialE_nil q C _ _ _ _ m, pbwMonomialF_nil q C _ _ _ _ m,
    pbwDividedE_nil q C _ _ _ _ m, pbwDividedF_nil q C _ _ _ _ m⟩

/-- For a one-letter word the monomial `e^m` of `U_q(𝔤)` is a power of the generator `E_i`. -/
theorem uq_posPBWMonomial_singleton (i : I) (m : Fin 1 → ℕ) :
    Uq.posPBWMonomial k q C [i] m = Uq.E k q (RootDatum.rootLattice C) i ^ m 0 :=
  pbwMonomialE_singleton q C _ _ _ _ i m

/-- For a one-letter word the monomial `f^n` of `U_q(𝔤)` is a power of the generator `F_i`. -/
theorem uq_negPBWMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    Uq.negPBWMonomial k q C [i] n = Uq.F k q (RootDatum.rootLattice C) i ^ n 0 :=
  pbwMonomialF_singleton q C _ _ _ _ i n

/-- For a one-letter word the monomial `E^(n)` of `U_q(𝔤)` is the divided power of the
generator `E_i`, taken at `q_i = q ^ d i`. -/
theorem uq_posDividedMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    Uq.posDividedMonomial k q C [i] n =
      dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) (n 0) :=
  pbwDividedE_singleton q C _ _ _ _ i n

/-- For a one-letter word the monomial `F^(m)` of `U_q(𝔤)` is the divided power of the
generator `F_i`, taken at `q_i = q ^ d i`. -/
theorem uq_negDividedMonomial_singleton (i : I) (m : Fin 1 → ℕ) :
    Uq.negDividedMonomial k q C [i] m =
      dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) (m 0) :=
  pbwDividedF_singleton q C _ _ _ _ i m

/-- For a one-letter word the two normalisations differ by the inverse of the quantum
factorial `[m]!` at `q_i = q ^ d i`: `E^(m) = e^m / [m]!` and `F^(m) = f^m / [m]!`. -/
theorem uq_dividedMonomial_eq_smul_pbwMonomial (i : I) (m : Fin 1 → ℕ) :
    Uq.posDividedMonomial k q C [i] m =
        Ring.inverse (qFactorial (q ^ C.d i) (m 0)) • Uq.posPBWMonomial k q C [i] m ∧
      Uq.negDividedMonomial k q C [i] m =
        Ring.inverse (qFactorial (q ^ C.d i) (m 0)) • Uq.negPBWMonomial k q C [i] m := by
  rw [uq_posDividedMonomial_singleton, uq_negDividedMonomial_singleton,
    uq_posPBWMonomial_singleton, uq_negPBWMonomial_singleton]
  exact ⟨rfl, rfl⟩

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `e^m` of `U_q(𝔤)` is
`E_i^(m_1) (E_i E_j - q_i⁻¹ E_j E_i)^(m_2)`: increasing order. -/
theorem uq_posPBWMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (m : Fin 2 → ℕ) :
    Uq.posPBWMonomial k q C [i, j] m =
      Uq.E k q (RootDatum.rootLattice C) i ^ m 0 *
        (Uq.E k q (RootDatum.rootLattice C) i * Uq.E k q (RootDatum.rootLattice C) j -
          (((q ^ C.d i)⁻¹ : kˣ) : k) •
            (Uq.E k q (RootDatum.rootLattice C) j * Uq.E k q (RootDatum.rootLattice C) i)) ^
          m 1 :=
  (monomials_of_pair q C _ _ _ _ hij h m).1

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `f^n` of `U_q(𝔤)` is
`(F_j F_i - q_i F_i F_j)^(n_2) F_i^(n_1)`: decreasing order. -/
theorem uq_negPBWMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (n : Fin 2 → ℕ) :
    Uq.negPBWMonomial k q C [i, j] n =
      (Uq.F k q (RootDatum.rootLattice C) j * Uq.F k q (RootDatum.rootLattice C) i -
          ((q ^ C.d i : kˣ) : k) •
            (Uq.F k q (RootDatum.rootLattice C) i * Uq.F k q (RootDatum.rootLattice C) j)) ^
          n 1 *
        Uq.F k q (RootDatum.rootLattice C) i ^ n 0 :=
  (monomials_of_pair q C _ _ _ _ hij h n).2

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `E^(n)` of `U_q(𝔤)` is the
divided power of `E_i E_j - q_i⁻¹ E_j E_i` at `q_j` times the divided power of `E_i` at `q_i`:
decreasing order, and each root vector with the parameter of its own letter. -/
theorem uq_posDividedMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (n : Fin 2 → ℕ) :
    Uq.posDividedMonomial k q C [i, j] n =
      dividedPowerB (q ^ C.d j)
          (Uq.E k q (RootDatum.rootLattice C) i * Uq.E k q (RootDatum.rootLattice C) j -
            (((q ^ C.d i)⁻¹ : kˣ) : k) •
              (Uq.E k q (RootDatum.rootLattice C) j * Uq.E k q (RootDatum.rootLattice C) i))
          (n 1) *
        dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) (n 0) := by
  have h1 := pbwDividedE_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i j n
  rw [rootVectorE_pair_of_cartan_eq_neg_one q _ _ _ _ hij h] at h1
  exact h1

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `F^(m)` of `U_q(𝔤)` is the
divided power of `F_j F_i - q_i F_i F_j` at `q_j` times the divided power of `F_i` at `q_i`. -/
theorem uq_negDividedMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (m : Fin 2 → ℕ) :
    Uq.negDividedMonomial k q C [i, j] m =
      dividedPowerB (q ^ C.d j)
          (Uq.F k q (RootDatum.rootLattice C) j * Uq.F k q (RootDatum.rootLattice C) i -
            ((q ^ C.d i : kˣ) : k) •
              (Uq.F k q (RootDatum.rootLattice C) i * Uq.F k q (RootDatum.rootLattice C) j))
          (m 1) *
        dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) (m 0) := by
  have h1 := pbwDividedF_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i j m
  rw [rootVectorF_pair_of_cartan_eq_neg_one q _ _ _ _ hij h] at h1
  exact h1

/-- For the word `[i, i]`, whose second root vector is `T_i (E_i) = -F_i K_i`, the monomial
`e^m` of `U_q(𝔤)` is `E_i^(m_1) (-F_i K_i)^(m_2)`: the first root vector stands on the left. -/
theorem uq_posPBWMonomial_self (i : I) (m : Fin 2 → ℕ) :
    Uq.posPBWMonomial k q C [i, i] m =
      Uq.E k q (RootDatum.rootLattice C) i ^ m 0 *
        (-(Uq.F k q (RootDatum.rootLattice C) i *
          Uq.K k q (RootDatum.rootLattice C) (single i 1))) ^ m 1 := by
  have h1 := pbwMonomialE_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i i m
  rw [rootVectorE_pair_self] at h1
  exact h1

/-- For the word `[i, i]`, whose second root vector `F_γ` is `T_i (F_i) = -K_i⁻¹ E_i`, the
monomial `f^n` of `U_q(𝔤)` is `(-K_i⁻¹ E_i)^(n_2) F_i^(n_1)`: the first root vector stands on
the right. -/
theorem uq_negPBWMonomial_self (i : I) (n : Fin 2 → ℕ) :
    Uq.negPBWMonomial k q C [i, i] n =
      (-(Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
          Uq.E k q (RootDatum.rootLattice C) i)) ^ n 1 *
        Uq.F k q (RootDatum.rootLattice C) i ^ n 0 := by
  have h1 := pbwMonomialF_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i i n
  rw [rootVectorF_pair_self] at h1
  exact h1

/-- For the word `[i, i]` the monomial `E^(n)` of `U_q(𝔤)` is the divided power of
`-F_i K_i` times the divided power of `E_i`: the first root vector stands on the right. -/
theorem uq_posDividedMonomial_self (i : I) (n : Fin 2 → ℕ) :
    Uq.posDividedMonomial k q C [i, i] n =
      dividedPowerB (q ^ C.d i)
          (-(Uq.F k q (RootDatum.rootLattice C) i *
            Uq.K k q (RootDatum.rootLattice C) (single i 1))) (n 1) *
        dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) (n 0) := by
  have h1 := pbwDividedE_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i i n
  rw [rootVectorE_pair_self] at h1
  exact h1

/-- For the word `[i, i]` the monomial `F^(m)` of `U_q(𝔤)` is the divided power of
`-K_i⁻¹ E_i` times the divided power of `F_i`. -/
theorem uq_negDividedMonomial_self (i : I) (m : Fin 2 → ℕ) :
    Uq.negDividedMonomial k q C [i, i] m =
      dividedPowerB (q ^ C.d i)
          (-(Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
            Uq.E k q (RootDatum.rootLattice C) i)) (m 1) *
        dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) (m 0) := by
  have h1 := pbwDividedF_pair q C (Uq.E k q (RootDatum.rootLattice C))
    (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1))) i i m
  rw [rootVectorF_pair_self] at h1
  exact h1

/-- With exponents at most `1` the two kinds of monomials in the `f_r` agree, for every word:
both are products in decreasing order, and a divided power of exponent at most `1` is a
power. -/
theorem uq_negDividedMonomial_eq_negPBWMonomial (w : List I) (n : Fin w.length → ℕ)
    (hn : ∀ r, n r ≤ 1) :
    Uq.negDividedMonomial k q C w n = Uq.negPBWMonomial k q C w n := by
  rw [Uq.negDividedMonomial, Uq.negPBWMonomial]
  congr 3
  funext r
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn r) with h | h
  · rw [h, dividedPower_zero, pow_zero]
  · rw [h, dividedPower_one, pow_one]

/-- In `U_q(𝔤)` with torus part indexed by the root lattice the monomial `e^m` of any word is
homogeneous of degree `∑ r, m r • γ_r` and the monomial `f^n` of degree `-∑ r, n r • γ_r`, for
the grading by the root lattice. -/
theorem uq_pbwMonomial_mem_gradedPart (w : List I) (m : Fin w.length → ℕ) :
    Uq.posPBWMonomial k q C w m ∈
        Uq.gradedPart k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) ∧
      Uq.negPBWMonomial k q C w m ∈
        Uq.gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r) :=
  ⟨(pbwMonomial_mem_gradedPart k q C _ _ w m).2, (pbwMonomial_mem_gradedPart k q C _ _ w m).1⟩

/-- In `U_q(𝔤)` the monomial `E^(n)` in divided powers of any word is homogeneous of degree
`∑ r, n r • γ_r` and the monomial `F^(m)` of degree `-∑ r, m r • γ_r`: the source's
`|F^(m)| = -∑ m_r γ_r`. -/
theorem uq_dividedMonomial_mem_gradedPart (w : List I) (m : Fin w.length → ℕ) :
    Uq.posDividedMonomial k q C w m ∈
        Uq.gradedPart k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) ∧
      Uq.negDividedMonomial k q C w m ∈
        Uq.gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r) :=
  ⟨(pbwDivided_mem_gradedPart k q C _ _ w m).2, (pbwDivided_mem_gradedPart k q C _ _ w m).1⟩

/-- With all exponents `0` the four monomials of `U_q(𝔤)` are `1`, for every word. -/
theorem uq_monomials_zero (w : List I) :
    Uq.posPBWMonomial k q C w (fun _ => 0) = 1 ∧ Uq.negPBWMonomial k q C w (fun _ => 0) = 1 ∧
      Uq.posDividedMonomial k q C w (fun _ => 0) = 1 ∧
      Uq.negDividedMonomial k q C w (fun _ => 0) = 1 :=
  ⟨(monomials_of_zero q C _ _ _ _ w).1, (monomials_of_zero q C _ _ _ _ w).2,
    (divided_of_zero q C _ _ _ _ w).1, (divided_of_zero q C _ _ _ _ w).2⟩

/-- With a single non-zero exponent `n`, at position `r` of any word, the monomials `e^m` and
`f^n` of `U_q(𝔤)` are the `n`-th powers of the root vectors of that position. -/
theorem uq_pbwMonomial_single (w : List I) (r : Fin w.length) (n : ℕ) :
    Uq.posPBWMonomial k q C w (Pi.single r n) = Uq.posRootVector k q C w r ^ n ∧
      Uq.negPBWMonomial k q C w (Pi.single r n) = Uq.negRootVector k q C w r ^ n := by
  have h1 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => Uq.posRootVector k q C w s ^ (Pi.single r n : Fin w.length → ℕ) s) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero])).1
  have h2 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => Uq.negRootVector k q C w s ^ (Pi.single r n : Fin w.length → ℕ) s) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero])).2
  simp only [Pi.single_eq_same] at h1 h2
  exact ⟨h1, h2⟩

/-- With a single non-zero exponent `n`, at position `r` of any word, the monomials `E^(n)` and
`F^(m)` of `U_q(𝔤)` are the `n`-th divided powers of the root vectors of that position, taken
at `q ^ d i` for the letter `i` of the word at that position. -/
theorem uq_dividedMonomial_single (w : List I) (r : Fin w.length) (n : ℕ) :
    Uq.posDividedMonomial k q C w (Pi.single r n) =
        dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector k q C w r) n ∧
      Uq.negDividedMonomial k q C w (Pi.single r n) =
        dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector k q C w r) n := by
  have h1 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => dividedPowerB (q ^ C.d (w.get s)) (Uq.posRootVector k q C w s)
      ((Pi.single r n : Fin w.length → ℕ) s)) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, dividedPower_zero])).2
  have h2 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => dividedPowerB (q ^ C.d (w.get s)) (Uq.negRootVector k q C w s)
      ((Pi.single r n : Fin w.length → ℕ) s)) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, dividedPower_zero])).2
  simp only [Pi.single_eq_same] at h1 h2
  exact ⟨h1, h2⟩

/-- With exponents at most `1` the monomial `E^(n)` of `U_q(𝔤)` is the product of the chosen
root vectors in decreasing order of the position, for every word: the reverse of the order of
the monomial `e^m`. -/
theorem uq_posDividedMonomial_of_le_one (w : List I) (n : Fin w.length → ℕ)
    (hn : ∀ r, n r ≤ 1) :
    Uq.posDividedMonomial k q C w n =
      (List.ofFn fun r => Uq.posRootVector k q C w r ^ n r).reverse.prod := by
  rw [Uq.posDividedMonomial]
  congr 3
  funext r
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn r) with h | h
  · rw [h, dividedPower_zero, pow_zero]
  · rw [h, dividedPower_one, pow_one]

/-- In type `B₂` with the word `[1, 0]` (the long simple root, then the short one) the monomial
`E^(n)` of `U_q(𝔤)` is the divided power at `q` of `E_1 E_0 - q⁻² E_0 E_1` times the divided
power at `q ^ 2` of `E_1`: each root vector with the parameter of the length of its own letter,
and the coefficient of the root vector with that of the first letter. -/
theorem uq_posDividedMonomial_typeB2 (n : Fin 2 → ℕ) :
    Uq.posDividedMonomial k q typeB2 [1, 0] n =
      dividedPowerB q
          (Uq.E k q (RootDatum.rootLattice typeB2) 1 * Uq.E k q (RootDatum.rootLattice typeB2) 0 -
            (((q ^ 2)⁻¹ : kˣ) : k) •
              (Uq.E k q (RootDatum.rootLattice typeB2) 0 *
                Uq.E k q (RootDatum.rootLattice typeB2) 1)) (n 1) *
        dividedPowerB (q ^ 2) (Uq.E k q (RootDatum.rootLattice typeB2) 1) (n 0) := by
  have h := uq_posDividedMonomial_pair k q typeB2 (i := 1) (j := 0) (by decide) (by decide) n
  have hd0 : typeB2.d 0 = 1 := rfl
  have hd1 : typeB2.d 1 = 2 := rfl
  rw [hd0, hd1, pow_one] at h
  exact h

/-- In type `B₂` with the word `[1, 0]` the monomial `F^(m)` of `U_q(𝔤)` is the divided power
at `q` of `F_0 F_1 - q² F_1 F_0` times the divided power at `q ^ 2` of `F_1`. -/
theorem uq_negDividedMonomial_typeB2 (m : Fin 2 → ℕ) :
    Uq.negDividedMonomial k q typeB2 [1, 0] m =
      dividedPowerB q
          (Uq.F k q (RootDatum.rootLattice typeB2) 0 * Uq.F k q (RootDatum.rootLattice typeB2) 1 -
            ((q ^ 2 : kˣ) : k) •
              (Uq.F k q (RootDatum.rootLattice typeB2) 1 *
                Uq.F k q (RootDatum.rootLattice typeB2) 0)) (m 1) *
        dividedPowerB (q ^ 2) (Uq.F k q (RootDatum.rootLattice typeB2) 1) (m 0) := by
  have h := uq_negDividedMonomial_pair k q typeB2 (i := 1) (j := 0) (by decide) (by decide) m
  have hd0 : typeB2.d 0 = 1 := rfl
  have hd1 : typeB2.d 1 = 2 := rfl
  rw [hd0, hd1, pow_one] at h
  exact h

/-- Identity (66) of the source in `U_q(𝔤)`: for every word `w` and all exponents `n` whose
quantum factorials `[n_r]!`, at `q ^ d` for the letter at position `r`, do not vanish,
`(∏ r, [n_r]!) E^(n)` is the product of the powers `E_(γ_r) ^ n_r` of the root vectors in
decreasing order of `r`, and `(∏ r, [n_r]!) F^(n)` is the monomial `f^n`. -/
theorem uq_prod_qFactorial_smul_dividedMonomial (w : List I) (n : Fin w.length → ℕ)
    (hn : ∀ r, qFactorial (q ^ C.d (w.get r)) (n r) ≠ 0) :
    (∏ r, qFactorial (q ^ C.d (w.get r)) (n r)) • Uq.posDividedMonomial k q C w n =
        (List.ofFn fun r => Uq.posRootVector k q C w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (q ^ C.d (w.get r)) (n r)) • Uq.negDividedMonomial k q C w n =
        Uq.negPBWMonomial k q C w n :=
  prod_qFactorial_smul_divided q C _ _ _ _ w n fun r => (hn r).isUnit

/-- For `q` not a root of unity identity (66) holds in `U_q(𝔤)` for every word and all
exponents: `(∏ r, [n_r]!) E^(n)` is the product of the powers `E_(γ_r) ^ n_r` in decreasing
order of `r`, and `(∏ r, [n_r]!) F^(n) = f^n`; the divided powers never take their default. -/
theorem uq_prod_qFactorial_smul_dividedMonomial_of_not_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (n : Fin w.length → ℕ) :
    (∏ r, qFactorial (q ^ C.d (w.get r)) (n r)) • Uq.posDividedMonomial k q C w n =
        (List.ofFn fun r => Uq.posRootVector k q C w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (q ^ C.d (w.get r)) (n r)) • Uq.negDividedMonomial k q C w n =
        Uq.negPBWMonomial k q C w n :=
  uq_prod_qFactorial_smul_dividedMonomial k q C w n fun r =>
    KBinomial.qFactorial_ne_zero (Uq.pow_d_ne_one hq (w.get r)) (n r)

/-- The default value: if the quantum factorial `[n_r]!` of one exponent vanishes, which needs
`q` to be a root of unity, then the monomials `E^(n)` and `F^(n)` of `U_q(𝔤)` are `0`. -/
theorem uq_dividedMonomial_eq_zero_of_qFactorial_eq_zero (w : List I) (n : Fin w.length → ℕ)
    (r : Fin w.length) (h : qFactorial (q ^ C.d (w.get r)) (n r) = 0) :
    Uq.posDividedMonomial k q C w n = 0 ∧ Uq.negDividedMonomial k q C w n = 0 := by
  have h0 : ∀ x : Uq k q (RootDatum.rootLattice C),
      dividedPowerB (q ^ C.d (w.get r)) x (n r) = 0 := fun x => by
    rw [dividedPowerB, h, Ring.inverse_zero, zero_smul]
  exact ⟨List.prod_eq_zero (List.mem_reverse.mpr ((List.mem_ofFn' _ _).2 ⟨r, h0 _⟩)),
    List.prod_eq_zero (List.mem_reverse.mpr ((List.mem_ofFn' _ _).2 ⟨r, h0 _⟩))⟩

/-- **The monomials of a longest word are bases of `U⁺` and `U⁻`.**  For a datum of finite type,
`q` not a root of unity and a longest word `w`, the monomials `e^m` are linearly independent
and span the positive part `U⁺` of `U_q(𝔤)`, and the monomials `f^n` are linearly independent
and span the negative part `U⁻`. -/
theorem uq_pbwMonomial_linearIndependent_span [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) :
    (LinearIndependent k (Uq.posPBWMonomial k q C w) ∧
        Submodule.span k (Set.range (Uq.posPBWMonomial k q C w)) =
          Subalgebra.toSubmodule (Uq.posPart k q (RootDatum.rootLattice C))) ∧
      LinearIndependent k (Uq.negPBWMonomial k q C w) ∧
        Submodule.span k (Set.range (Uq.negPBWMonomial k q C w)) =
          Subalgebra.toSubmodule (Uq.negPart k q (RootDatum.rootLattice C)) :=
  ⟨(Uq.linearIndependent_pbwMonomial hC hq hw).2.1,
    (Uq.linearIndependent_pbwMonomial hC hq hw).2.2.2⟩

/-- **The monomials in divided powers of a longest word are bases of `U⁺` and `U⁻`.**  For a
datum of finite type, `q` not a root of unity and a longest word `w`, the monomials `E^(n)` are
linearly independent and span the positive part `U⁺` of `U_q(𝔤)`, and the monomials `F^(m)`
are linearly independent and span the negative part `U⁻`. -/
theorem uq_dividedMonomial_linearIndependent_span [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) :
    (LinearIndependent k (Uq.posDividedMonomial k q C w) ∧
        Submodule.span k (Set.range (Uq.posDividedMonomial k q C w)) =
          Subalgebra.toSubmodule (Uq.posPart k q (RootDatum.rootLattice C))) ∧
      LinearIndependent k (Uq.negDividedMonomial k q C w) ∧
        Submodule.span k (Set.range (Uq.negDividedMonomial k q C w)) =
          Subalgebra.toSubmodule (Uq.negPart k q (RootDatum.rootLattice C)) := by
  obtain ⟨-, -, ⟨hE, hEs⟩, hF, hFs⟩ :=
    Uq.linearIndependent_pbwMonomial (k := k) (q := q) hC hq hw
  have hc : ∀ n : Fin w.length → ℕ,
      (∏ r, Ring.inverse (qFactorial (q ^ C.d (w.get r)) (n r))) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mpr fun r _ => by
      rw [Ring.inverse_eq_inv']
      exact inv_ne_zero (KBinomial.qFactorial_ne_zero (Uq.pow_d_ne_one hq (w.get r)) (n r))
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_of_eq_smul
    (y := Uq.posDividedMonomial k q C w) _ hc (fun n => pbwDividedE_eq_smul q C _ _ _ _ w n) hE
  obtain ⟨h3, h4⟩ := linearIndependent_and_span_of_eq_smul
    (y := Uq.negDividedMonomial k q C w) _ hc (fun n => pbwDividedF_eq_smul q C _ _ _ _ w n) hF
  exact ⟨⟨h1, h2.trans hEs⟩, h3, h4.trans hFs⟩

end quantized

/-! ### The monomials of `U_h(𝔤)` -/

section hAdic

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- Both monomials of `U_h(𝔤)` of the empty word are `1`. -/
theorem uh_dividedMonomials_nil (m : Fin 0 → ℕ) :
    UhB.posDividedMonomial k C t [] m = 1 ∧ UhB.negDividedMonomial k C t [] m = 1 :=
  ⟨pbwDividedE_nil _ C _ _ _ _ m, pbwDividedF_nil _ C _ _ _ _ m⟩

/-- For a one-letter word the monomial `E^(n)` of `U_h(𝔤)` is the divided power of the
generator `E_i`, taken at `v_i = v ^ d i` for the parameter `v = e^{t h}` of the algebra. -/
theorem uh_posDividedMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    UhB.posDividedMonomial k C t [i] n =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) (n 0) :=
  pbwDividedE_singleton _ C _ _ _ _ i n

/-- For a one-letter word the monomial `F^(m)` of `U_h(𝔤)` is the divided power of the
generator `F_i`, taken at `v_i = v ^ d i`. -/
theorem uh_negDividedMonomial_singleton (i : I) (m : Fin 1 → ℕ) :
    UhB.negDividedMonomial k C t [i] m =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) (m 0) :=
  pbwDividedF_singleton _ C _ _ _ _ i m

/-- In `U_h(𝔤)` the quantum factorials are units, so the divided powers never take their
default value: for a one-letter word `[n]! E^(n) = E_i ^ n` and `[n]! F^(n) = F_i ^ n`, with the
quantum factorial at `v_i = v ^ d i`. -/
theorem uh_qFactorial_smul_dividedMonomial (i : I) (n : Fin 1 → ℕ) :
    qFactorial (UhB.q k t ^ C.d i) (n 0) • UhB.posDividedMonomial k C t [i] n =
        UhB.E k C t i ^ n 0 ∧
      qFactorial (UhB.q k t ^ C.d i) (n 0) • UhB.negDividedMonomial k C t [i] n =
        UhB.F k C t i ^ n 0 := by
  rw [uh_posDividedMonomial_singleton, uh_negDividedMonomial_singleton]
  exact ⟨qFactorial_smul_dividedPower_of_isUnit _ _ (UhB.isUnit_qFactorial_q_pow k t _ _),
    qFactorial_smul_dividedPower_of_isUnit _ _ (UhB.isUnit_qFactorial_q_pow k t _ _)⟩

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `E^(n)` of `U_h(𝔤)` is the
divided power of `E_i E_j - v_i⁻¹ E_j E_i` at `v_j` times the divided power of `E_i` at `v_i`:
decreasing order. -/
theorem uh_posDividedMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (n : Fin 2 → ℕ) :
    UhB.posDividedMonomial k C t [i, j] n =
      dividedPowerB (UhB.q k t ^ C.d j)
          (UhB.E k C t i * UhB.E k C t j -
            (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
              (UhB.E k C t j * UhB.E k C t i)) (n 1) *
        dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) (n 0) := by
  have h1 := pbwDividedE_pair (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) i j n
  rw [rootVectorE_pair_of_cartan_eq_neg_one _ _ _ _ _ hij h] at h1
  exact h1

/-- For a two-letter word `[i, j]` with `a i j = -1` the monomial `F^(m)` of `U_h(𝔤)` is the
divided power of `F_j F_i - v_i F_i F_j` at `v_j` times the divided power of `F_i` at `v_i`. -/
theorem uh_negDividedMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (m : Fin 2 → ℕ) :
    UhB.negDividedMonomial k C t [i, j] m =
      dividedPowerB (UhB.q k t ^ C.d j)
          (UhB.F k C t j * UhB.F k C t i -
            ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
              (UhB.F k C t i * UhB.F k C t j)) (m 1) *
        dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) (m 0) := by
  have h1 := pbwDividedF_pair (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) i j m
  rw [rootVectorF_pair_of_cartan_eq_neg_one _ _ _ _ _ hij h] at h1
  exact h1

/-- For the word `[i, i]` the monomial `E^(n)` of `U_h(𝔤)` is the divided power of
`T_i (E_i) = -F_i K_i` times the divided power of `E_i`: the first root vector stands on the
right. -/
theorem uh_posDividedMonomial_self (i : I) (n : Fin 2 → ℕ) :
    UhB.posDividedMonomial k C t [i, i] n =
      dividedPowerB (UhB.q k t ^ C.d i) (-(UhB.F k C t i * (UhB.K k C t i : UhB k C t))) (n 1) *
        dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) (n 0) := by
  have h1 := pbwDividedE_pair (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) i i n
  rw [rootVectorE_pair_self] at h1
  exact h1

/-- For the word `[i, i]` the monomial `F^(m)` of `U_h(𝔤)` is the divided power of
`T_i (F_i) = -K_i⁻¹ E_i` times the divided power of `F_i`. -/
theorem uh_negDividedMonomial_self (i : I) (m : Fin 2 → ℕ) :
    UhB.negDividedMonomial k C t [i, i] m =
      dividedPowerB (UhB.q k t ^ C.d i)
          (-((((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * UhB.E k C t i)) (m 1) *
        dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) (m 0) := by
  have h1 := pbwDividedF_pair (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) i i m
  rw [rootVectorF_pair_self] at h1
  exact h1

/-- With all exponents `0` both monomials of `U_h(𝔤)` are `1`, for every word. -/
theorem uh_dividedMonomials_zero (w : List I) :
    UhB.posDividedMonomial k C t w (fun _ => 0) = 1 ∧
      UhB.negDividedMonomial k C t w (fun _ => 0) = 1 :=
  ⟨(divided_of_zero _ C _ _ _ _ w).1, (divided_of_zero _ C _ _ _ _ w).2⟩

/-- With a single non-zero exponent `n`, at position `r` of any word, the monomials `E^(n)` and
`F^(m)` of `U_h(𝔤)` are the `n`-th divided powers of the root vectors of that position, taken
at `v ^ d i` for the letter `i` of the word at that position. -/
theorem uh_dividedMonomial_single (w : List I) (r : Fin w.length) (n : ℕ) :
    UhB.posDividedMonomial k C t w (Pi.single r n) =
        dividedPowerB (UhB.q k t ^ C.d (w.get r)) (UhB.posRootVector k C t w r) n ∧
      UhB.negDividedMonomial k C t w (Pi.single r n) =
        dividedPowerB (UhB.q k t ^ C.d (w.get r)) (UhB.negRootVector k C t w r) n := by
  have h1 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => dividedPowerB (UhB.q k t ^ C.d (w.get s)) (UhB.posRootVector k C t w s)
      ((Pi.single r n : Fin w.length → ℕ) s)) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, dividedPower_zero])).2
  have h2 := (prod_ofFn_of_forall_ne_eq_one
    (fun s => dividedPowerB (UhB.q k t ^ C.d (w.get s)) (UhB.negRootVector k C t w s)
      ((Pi.single r n : Fin w.length → ℕ) s)) r
    (fun s hs => by rw [Pi.single_eq_of_ne hs, dividedPower_zero])).2
  simp only [Pi.single_eq_same] at h1 h2
  exact ⟨h1, h2⟩

/-- With exponents at most `1` the monomials `E^(n)` and `F^(m)` of `U_h(𝔤)` are the products
of the chosen root vectors in decreasing order of the position, for every word. -/
theorem uh_dividedMonomial_of_le_one (w : List I) (n : Fin w.length → ℕ) (hn : ∀ r, n r ≤ 1) :
    UhB.posDividedMonomial k C t w n =
        (List.ofFn fun r => UhB.posRootVector k C t w r ^ n r).reverse.prod ∧
      UhB.negDividedMonomial k C t w n =
        (List.ofFn fun r => UhB.negRootVector k C t w r ^ n r).reverse.prod := by
  rw [UhB.posDividedMonomial, UhB.negDividedMonomial]
  constructor
  · congr 3
    funext r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn r) with h | h
    · rw [h, dividedPower_zero, pow_zero]
    · rw [h, dividedPower_one, pow_one]
  · congr 3
    funext r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn r) with h | h
    · rw [h, dividedPower_zero, pow_zero]
    · rw [h, dividedPower_one, pow_one]

/-- In type `B₂` with the word `[1, 0]` (the long simple root, then the short one) the monomial
`E^(n)` of `U_h(𝔤)` is the divided power at `v` of `E_1 E_0 - v⁻² E_0 E_1` times the divided
power at `v ^ 2` of `E_1`, and the monomial `F^(m)` is the divided power at `v` of
`F_0 F_1 - v² F_1 F_0` times the divided power at `v ^ 2` of `F_1`. -/
theorem uh_dividedMonomial_typeB2 (n : Fin 2 → ℕ) :
    UhB.posDividedMonomial k typeB2 t [1, 0] n =
        dividedPowerB (UhB.q k t)
            (UhB.E k typeB2 t 1 * UhB.E k typeB2 t 0 -
              (((UhB.q k t ^ 2)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
                (UhB.E k typeB2 t 0 * UhB.E k typeB2 t 1)) (n 1) *
          dividedPowerB (UhB.q k t ^ 2) (UhB.E k typeB2 t 1) (n 0) ∧
      UhB.negDividedMonomial k typeB2 t [1, 0] n =
        dividedPowerB (UhB.q k t)
            (UhB.F k typeB2 t 0 * UhB.F k typeB2 t 1 -
              ((UhB.q k t ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
                (UhB.F k typeB2 t 1 * UhB.F k typeB2 t 0)) (n 1) *
          dividedPowerB (UhB.q k t ^ 2) (UhB.F k typeB2 t 1) (n 0) := by
  have h1 := uh_posDividedMonomial_pair k typeB2 t (i := 1) (j := 0) (by decide) (by decide) n
  have h2 := uh_negDividedMonomial_pair k typeB2 t (i := 1) (j := 0) (by decide) (by decide) n
  have hd0 : typeB2.d 0 = 1 := rfl
  have hd1 : typeB2.d 1 = 2 := rfl
  rw [hd0, hd1, pow_one] at h1 h2
  exact ⟨h1, h2⟩

/-- Identity (66) of the source in `U_h(𝔤)`, where the quantum factorials are units: for every
word `w` and all exponents `n`, `(∏ r, [n_r]!) E^(n)` is the product of the powers
`E_(γ_r) ^ n_r` of the root vectors in decreasing order of `r`, and the same for `F^(n)`; the
factorial `[n_r]!` is taken at `v ^ d` for the letter at position `r`. -/
theorem uh_prod_qFactorial_smul_dividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    (∏ r, qFactorial (UhB.q k t ^ C.d (w.get r)) (n r)) • UhB.posDividedMonomial k C t w n =
        (List.ofFn fun r => UhB.posRootVector k C t w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (UhB.q k t ^ C.d (w.get r)) (n r)) • UhB.negDividedMonomial k C t w n =
        (List.ofFn fun r => UhB.negRootVector k C t w r ^ n r).reverse.prod :=
  prod_qFactorial_smul_divided (UhB.q k t) C _ _ _ _ w n
    fun _ => UhB.isUnit_qFactorial_q_pow k t _ _

/-- Identity (66) as the source writes it.  With `v_r = v ^ d` for the letter at position `r`,
`{m} = v_r ^ m - v_r ^ (-m)` and `{n}! = {1} {2} ⋯ {n}`, the element `(∏ r, {n_r}!) E^(n)` of
`U_h(𝔤)` is the product, in decreasing order of `r`, of the powers
`((v_r - v_r⁻¹) E_(γ_r)) ^ n_r`, for every word and all exponents. -/
theorem uh_prod_braceFactorial_smul_posDividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    (∏ r, ∏ j ∈ Finset.range (n r),
        ((((UhB.q k t ^ C.d (w.get r)) ^ ((j : ℤ) + 1) : (PowerSeries k)ˣ) : PowerSeries k) -
          (((UhB.q k t ^ C.d (w.get r)) ^ (-((j : ℤ) + 1)) : (PowerSeries k)ˣ) :
            PowerSeries k))) • UhB.posDividedMonomial k C t w n =
      (List.ofFn fun r =>
        ((((UhB.q k t ^ C.d (w.get r) : (PowerSeries k)ˣ) : PowerSeries k) -
            (((UhB.q k t ^ C.d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) •
          UhB.posRootVector k C t w r) ^ n r).reverse.prod := by
  have key : ∀ r : Fin w.length, (∏ j ∈ Finset.range (n r),
      ((((UhB.q k t ^ C.d (w.get r)) ^ ((j : ℤ) + 1) : (PowerSeries k)ˣ) : PowerSeries k) -
        (((UhB.q k t ^ C.d (w.get r)) ^ (-((j : ℤ) + 1)) : (PowerSeries k)ˣ) :
          PowerSeries k))) =
      (((UhB.q k t ^ C.d (w.get r) : (PowerSeries k)ˣ) : PowerSeries k) -
          (((UhB.q k t ^ C.d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r *
        qFactorial (UhB.q k t ^ C.d (w.get r)) (n r) := by
    intro r
    have h1 : ∀ j ∈ Finset.range (n r),
        (((UhB.q k t ^ C.d (w.get r)) ^ ((j : ℤ) + 1) : (PowerSeries k)ˣ) : PowerSeries k) -
          (((UhB.q k t ^ C.d (w.get r)) ^ (-((j : ℤ) + 1)) : (PowerSeries k)ˣ) :
            PowerSeries k) =
        (((UhB.q k t ^ C.d (w.get r) : (PowerSeries k)ˣ) : PowerSeries k) -
            (((UhB.q k t ^ C.d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
          qInt (UhB.q k t ^ C.d (w.get r)) ((j : ℤ) + 1) :=
      fun j _ => (sub_inv_mul_qInt _ _).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, qFactorial]
  rw [Finset.prod_congr rfl fun r _ => key r, Finset.prod_mul_distrib, mul_smul,
    (uh_prod_qFactorial_smul_dividedMonomial k C t w n).1, ← prod_reverse_ofFn_smul]
  congr 3
  funext r
  rw [smul_pow]

/-- The Cartan weight of the monomials of `U_h(𝔤)`: for every word `w`, exponents `n` and
index `i`, `H_i E^(n) - E^(n) H_i = ⟨α_i^∨, ∑ r, n_r γ_r⟩ E^(n)` and
`H_i F^(n) - F^(n) H_i = ⟨α_i^∨, -∑ r, n_r γ_r⟩ F^(n)`, where `γ_r` is the root of position
`r` and `⟨α_i^∨, γ⟩ = ∑_j γ_j a i j`: the source's `|F^(n)| = -∑ n_r γ_r`. -/
theorem uh_dividedMonomial_weight (w : List I) (n : Fin w.length → ℕ) (i : I) :
    UhB.H k C t i * UhB.posDividedMonomial k C t w n -
          UhB.posDividedMonomial k C t w n * UhB.H k C t i =
        ((∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
          UhB.posDividedMonomial k C t w n ∧
      UhB.H k C t i * UhB.negDividedMonomial k C t w n -
          UhB.negDividedMonomial k C t w n * UhB.H k C t i =
        ((-∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
          UhB.negDividedMonomial k C t w n :=
  ⟨pbwDividedE_mem_graded (UhB.q k t) C (RootVectorSanity.uhWeightSpace k C t) (UhB.E k C t)
      (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
      (RootVectorSanity.uh_E_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_F_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_K_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_K_inv_mem_uhWeightSpace k C t) w n i,
    pbwDividedF_mem_graded (UhB.q k t) C (RootVectorSanity.uhWeightSpace k C t) (UhB.E k C t)
      (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
      (RootVectorSanity.uh_E_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_F_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_K_mem_uhWeightSpace k C t)
      (RootVectorSanity.uh_K_inv_mem_uhWeightSpace k C t) w n i⟩

end hAdic

/-! ### The monomials of `U_q(𝔤)` and of `U_h(𝔤)` as values of the four general products -/

section links

variable {I : Type*} [DecidableEq I]

/-- The monomial `e^m` of `U_q(𝔤)` is the product `pbwMonomialE` at the generators `E_j`, `F_j`,
`K_j = K_(α_j)`, `K_j⁻¹ = K_(-α_j)` of `U_q(𝔤)` and the parameter `q`. -/
theorem uq_posPBWMonomial_eq_pbwMonomialE (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (m : Fin w.length → ℕ) :
    Uq.posPBWMonomial k q C w m =
      pbwMonomialE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m :=
  rfl

/-- The monomial `f^n` of `U_q(𝔤)` is the product `pbwMonomialF` at the generators of `U_q(𝔤)`
and the parameter `q`. -/
theorem uq_negPBWMonomial_eq_pbwMonomialF (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (n : Fin w.length → ℕ) :
    Uq.negPBWMonomial k q C w n =
      pbwMonomialF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n :=
  rfl

/-- The monomial `E^(n)` of `U_q(𝔤)` is the product `pbwDividedE` at the generators of `U_q(𝔤)`
and the parameter `q`. -/
theorem uq_posDividedMonomial_eq_pbwDividedE (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (n : Fin w.length → ℕ) :
    Uq.posDividedMonomial k q C w n =
      pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n :=
  rfl

/-- The monomial `F^(m)` of `U_q(𝔤)` is the product `pbwDividedF` at the generators of `U_q(𝔤)`
and the parameter `q`. -/
theorem uq_negDividedMonomial_eq_pbwDividedF (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (m : Fin w.length → ℕ) :
    Uq.negDividedMonomial k q C w m =
      pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m :=
  rfl

/-- The monomial `E^(n)` of `U_h(𝔤)` is the product `pbwDividedE` at the generators `E_j`,
`F_j`, the exponentials `K_j` and their inverses, and the parameter `e^{t h}` of `U_h(𝔤)`. -/
theorem uh_posDividedMonomial_eq_pbwDividedE (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : PowerSeries k) (w : List I) (n : Fin w.length → ℕ) :
    UhB.posDividedMonomial k C t w n =
      pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n :=
  rfl

/-- The monomial `F^(m)` of `U_h(𝔤)` is the product `pbwDividedF` at the generators, the
exponentials `K_j` and their inverses, and the parameter `e^{t h}` of `U_h(𝔤)`. -/
theorem uh_negDividedMonomial_eq_pbwDividedF (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : PowerSeries k) (w : List I) (m : Fin w.length → ℕ) :
    UhB.negDividedMonomial k C t w m =
      pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w m :=
  rfl

end links

/-! ### A longest word: the monomials of `U_q(𝔰𝔩₃)` in its vector representation -/

section vectorRep

open RootVectorSanity

/-- The word `[0, 1, 0]` is a longest reduced word of type `A₂`; in every representation of
`U_q(𝔰𝔩₃)` at `q = 2` with the values of the vector representation on the generators, its root
vectors `e_0`, `e_1`, `e_2` are the matrix units `E₁₂`, `E₁₃`, `E₂₃`.  The monomial `e^m` at
`m = (1, 0, 1)` is `e_0 e_2 = E₁₂ E₂₃ = E₁₃`: increasing order, the product `e_2 e_0` in the
other order being `0`. -/
theorem uq_posPBWMonomial_vectorRep_010 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) (hφ : IsVectorRep φ) :
    φ (Uq.posPBWMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  have h0 : φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ⟨0, by decide⟩) =
      !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
    rw [uq_posRootVector_zero]
    exact congrFun hφ.1 0
  have h2 := uq_posRootVector_vectorRep_010_2 φ hφ
  simp only [Uq.posPBWMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul, map_pow]
  change φ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨0, by decide⟩) ^ 1 *
      (φ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨1, by decide⟩) ^ 0 *
        φ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨2, by decide⟩) ^ 1) = _
  rw [h0, h2, pow_one, pow_zero, one_mul, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- In every such representation the root vectors `f_0`, `f_1`, `f_2` of the word `[0, 1, 0]`
are the matrix units `E₂₁`, `E₃₁`, `E₃₂`.  The monomial `f^n` at `n = (1, 0, 1)` is
`f_2 f_0 = E₃₂ E₂₁ = E₃₁`: decreasing order, the product `f_0 f_2` in the other order being
`0`. -/
theorem uq_negPBWMonomial_vectorRep_010 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) (hφ : IsVectorRep φ) :
    φ (Uq.negPBWMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
      !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  have h0 : φ (Uq.negRootVector ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ⟨0, by decide⟩) =
      !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
    rw [uq_negRootVector_zero]
    exact congrFun hφ.2.1 0
  have h2 := uq_negRootVector_vectorRep_010_2 φ hφ
  simp only [Uq.negPBWMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul, map_pow]
  change φ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨2, by decide⟩) ^ 1 *
      (φ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨1, by decide⟩) ^ 0 *
        φ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨0, by decide⟩) ^ 1) = _
  rw [h0, h2, pow_one, pow_zero, one_mul, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The monomial `E^(n)` in divided powers takes the root vectors in decreasing order: in every
such representation, at `n = (1, 0, 1)` for the word `[0, 1, 0]`, it is `e_2 e_0 = E₂₃ E₁₂ = 0`,
whereas the monomial `e^m` with the same exponents is `e_0 e_2 = E₁₃`. -/
theorem uq_posDividedMonomial_vectorRep_010 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) (hφ : IsVectorRep φ) :
    φ (Uq.posDividedMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) = 0 := by
  have h0 : φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ⟨0, by decide⟩) =
      !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
    rw [uq_posRootVector_zero]
    exact congrFun hφ.1 0
  have h2 := uq_posRootVector_vectorRep_010_2 φ hφ
  simp only [Uq.posDividedMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul]
  change φ (dividedPowerB _ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨2, by decide⟩) 1) *
      (φ (dividedPowerB _ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨1, by decide⟩) 0) *
        φ (dividedPowerB _ (Uq.posRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨0, by decide⟩) 1)) = _
  rw [dividedPower_one, dividedPower_one, dividedPower_zero, map_one, one_mul, h0, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The monomial `F^(m)` in divided powers takes the root vectors in decreasing order, as `f^n`
does: in every such representation, at `m = (1, 0, 1)` for the word `[0, 1, 0]`, it is
`f_2 f_0 = E₃₂ E₂₁ = E₃₁`. -/
theorem uq_negDividedMonomial_vectorRep_010 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) (hφ : IsVectorRep φ) :
    φ (Uq.negDividedMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
      !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  have h0 : φ (Uq.negRootVector ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ⟨0, by decide⟩) =
      !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
    rw [uq_negRootVector_zero]
    exact congrFun hφ.2.1 0
  have h2 := uq_negRootVector_vectorRep_010_2 φ hφ
  simp only [Uq.negDividedMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul]
  change φ (dividedPowerB _ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨2, by decide⟩) 1) *
      (φ (dividedPowerB _ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨1, by decide⟩) 0) *
        φ (dividedPowerB _ (Uq.negRootVector ℚ _ (typeA 2) [0, 1, 0] ⟨0, by decide⟩) 1)) = _
  rw [dividedPower_one, dividedPower_one, dividedPower_zero, map_one, one_mul, h0, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Such a representation exists, so the tests above are not empty: there is a representation
`φ` of `U_q(𝔰𝔩₃)` at `q = 2` with the values of the vector representation on the generators, and
in it the monomials `e^m` and `f^n` of the word `[0, 1, 0]` with exponents `(1, 0, 1)` are the
matrix units `E₁₃` and `E₃₁`. -/
theorem exists_isVectorRep_uq_pbwMonomial_010 :
    ∃ φ : Uq ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ]
        Matrix (Fin 3) (Fin 3) ℚ, IsVectorRep φ ∧
      φ (Uq.posPBWMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧
      φ (Uq.negPBWMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
        !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  obtain ⟨φ, hφ, -⟩ := exists_isVectorRep
  exact ⟨φ, hφ, uq_posPBWMonomial_vectorRep_010 φ hφ, uq_negPBWMonomial_vectorRep_010 φ hφ⟩

/-- In such a representation of `U_q(𝔰𝔩₃)` at `q = 2`, which exists, the monomials in divided
powers `E^(n)` and `F^(m)` of the word `[0, 1, 0]` with exponents `(1, 0, 1)` are `0` and the
matrix unit `E₃₁`. -/
theorem exists_isVectorRep_uq_dividedMonomial_010 :
    ∃ φ : Uq ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (typeA 2)) →ₐ[ℚ]
        Matrix (Fin 3) (Fin 3) ℚ, IsVectorRep φ ∧
      φ (Uq.posDividedMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
        0 ∧
      φ (Uq.negDividedMonomial ℚ (Units.mk0 2 two_ne_zero) (typeA 2) [0, 1, 0] ![1, 0, 1]) =
        !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  obtain ⟨φ, hφ, -⟩ := exists_isVectorRep
  exact ⟨φ, hφ, uq_posDividedMonomial_vectorRep_010 φ hφ,
    uq_negDividedMonomial_vectorRep_010 φ hφ⟩

end vectorRep

/-! ### A longest word: the monomials of `U_h(𝔰𝔩₃)` in its vector representation -/

section hAdicVectorRep

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : PowerSeries k)

/-- The monomial `E^(n)` of `U_h(𝔰𝔩₃)` takes the root vectors in decreasing order.  For the
longest word `[1, 0, 1]` of type `A₂` the root vectors at the positions `0` and `2` are `E_1` and
`E_0`, and the monomial at `n = (1, 0, 1)` is `E_0 E_1`: in every representation in which `E_0`
and `E_1` act by the matrix units `e_(01)` and `e_(12)` it acts by `e_(01) e_(12) = e_(02)`, the
product `E_1 E_0` in the other order acting by `0`. -/
theorem uh_posDividedMonomial_vectorRep_101
    (φ : UhB k (typeA 2) t →ₐ[PowerSeries k] Matrix (Fin 3) (Fin 3) (PowerSeries k))
    (hφ₀ : φ (UhB.E k (typeA 2) t 0) = Matrix.single 0 1 1)
    (hφ₁ : φ (UhB.E k (typeA 2) t 1) = Matrix.single 1 2 1) :
    φ (UhB.posDividedMonomial k (typeA 2) t [1, 0, 1] ![1, 0, 1]) = Matrix.single 0 2 1 := by
  have h0 : UhB.posRootVector k (typeA 2) t [1, 0, 1] ⟨0, by decide⟩ = UhB.E k (typeA 2) t 1 :=
    RootVectorSanity.uh_posRootVector_zero k (typeA 2) t 1 [0, 1]
  have h2 : UhB.posRootVector k (typeA 2) t [1, 0, 1] ⟨2, by decide⟩ = UhB.E k (typeA 2) t 0 :=
    UhB.rootVectorE_triple_theta k (typeA 2) t (by decide) (by decide) (by decide)
  simp only [UhB.posDividedMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul]
  change φ (dividedPowerB _ (UhB.posRootVector k (typeA 2) t [1, 0, 1] ⟨2, by decide⟩) 1) *
      (φ (dividedPowerB _ (UhB.posRootVector k (typeA 2) t [1, 0, 1] ⟨1, by decide⟩) 0) *
        φ (dividedPowerB _ (UhB.posRootVector k (typeA 2) t [1, 0, 1] ⟨0, by decide⟩) 1)) = _
  rw [dividedPower_one, dividedPower_one, dividedPower_zero, map_one, one_mul, h0, h2, hφ₀,
    hφ₁, Matrix.single_mul_single_same, mul_one]

/-- The monomial `F^(m)` of `U_h(𝔰𝔩₃)` takes the root vectors in decreasing order.  For the
longest word `[0, 1, 0]` of type `A₂` the root vectors at the positions `0` and `2` are `F_0` and
`F_1`, and the monomial at `m = (1, 0, 1)` is `F_1 F_0`: in every representation in which `F_0`
and `F_1` act by the matrix units `e_(10)` and `e_(21)` it acts by `e_(21) e_(10) = e_(20)`, the
product `F_0 F_1` in the other order acting by `0`. -/
theorem uh_negDividedMonomial_vectorRep_010
    (φ : UhB k (typeA 2) t →ₐ[PowerSeries k] Matrix (Fin 3) (Fin 3) (PowerSeries k))
    (hφ₀ : φ (UhB.F k (typeA 2) t 0) = Matrix.single 1 0 1)
    (hφ₁ : φ (UhB.F k (typeA 2) t 1) = Matrix.single 2 1 1) :
    φ (UhB.negDividedMonomial k (typeA 2) t [0, 1, 0] ![1, 0, 1]) = Matrix.single 2 0 1 := by
  have h0 : UhB.negRootVector k (typeA 2) t [0, 1, 0] ⟨0, by decide⟩ = UhB.F k (typeA 2) t 0 :=
    RootVectorSanity.uh_negRootVector_zero k (typeA 2) t 0 [1, 0]
  have h2 : UhB.negRootVector k (typeA 2) t [0, 1, 0] ⟨2, by decide⟩ = UhB.F k (typeA 2) t 1 :=
    UhB.rootVectorF_triple_theta k (typeA 2) t (by decide) (by decide) (by decide)
  simp only [UhB.negDividedMonomial, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul]
  change φ (dividedPowerB _ (UhB.negRootVector k (typeA 2) t [0, 1, 0] ⟨2, by decide⟩) 1) *
      (φ (dividedPowerB _ (UhB.negRootVector k (typeA 2) t [0, 1, 0] ⟨1, by decide⟩) 0) *
        φ (dividedPowerB _ (UhB.negRootVector k (typeA 2) t [0, 1, 0] ⟨0, by decide⟩) 1)) = _
  rw [dividedPower_one, dividedPower_one, dividedPower_zero, map_one, one_mul, h0, h2, hφ₀,
    hφ₁, Matrix.single_mul_single_same, mul_one]

/-- Such representations exist: in the vector representation `UhB.vectorRepA2` of `U_h(𝔰𝔩₃)`,
where `E_0`, `E_1` act by `e_(01)`, `e_(12)`, the monomial `E^(n)` of the word `[1, 0, 1]` at
`n = (1, 0, 1)` acts by the matrix unit `e_(02)`. -/
theorem uh_posDividedMonomial_vectorRepA2 :
    UhB.vectorRepA2 k t (UhB.posDividedMonomial k (typeA 2) t [1, 0, 1] ![1, 0, 1]) =
      Matrix.single 0 2 1 :=
  uh_posDividedMonomial_vectorRep_101 k t _ (UhB.vectorRepA2_E_zero k t) (UhB.vectorRepA2_E_one k t)

/-- In the vector representation `UhB.vectorRepA2` of `U_h(𝔰𝔩₃)`, where `F_0`, `F_1` act by
`e_(10)`, `e_(21)`, the monomial `F^(m)` of the word `[0, 1, 0]` at `m = (1, 0, 1)` acts by the
matrix unit `e_(20)`. -/
theorem uh_negDividedMonomial_vectorRepA2 :
    UhB.vectorRepA2 k t (UhB.negDividedMonomial k (typeA 2) t [0, 1, 0] ![1, 0, 1]) =
      Matrix.single 2 0 1 :=
  uh_negDividedMonomial_vectorRep_010 k t _ (UhB.vectorRepA2_F_zero k t) (UhB.vectorRepA2_F_one k t)

end hAdicVectorRep

end PBWSanity

end QuantumGroup
