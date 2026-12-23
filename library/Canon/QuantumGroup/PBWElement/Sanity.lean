/-
Tests for the elements `x_σ = f^n K_j e^m` of the quantum group over the field of rational
functions.
-/
import Canon.QuantumGroup.PBWElement
import Canon.QuantumGroup.PBW.Sanity
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The elements `x_σ = f^n K_j e^m`: tests

Throughout `v` is the quantum parameter, a unit of `ℚ(v)`, and `U` is the quantum group of a
Cartan datum `C` over `ℚ(v)` at `v`, with torus part indexed by the root lattice.

* The element is the product of the three factors of `U` (`pbwElement_eq`); `x_(0, 0, 0) = 1`
  (`pbwElement_zero`), and the three factors are recovered: `x_(n, 0, 0) = f^n`,
  `x_(0, j, 0) = K_j`, `x_(0, 0, m) = e^m` (`pbwElement_neg`, `pbwElement_torus`,
  `pbwElement_pos`).
* The torus factor: `K_(j + j') = K_j K_(j')`, `K_(-j) K_j = 1` and `K_(n α_i) = K_(α_i) ^ n`,
  so that `K_j` is the product of the `K_(α_i) ^ j_i` (`pbwElement_torus_add`,
  `pbwElement_torus_neg`, `pbwElement_torus_nsmul`).
* Values: for a one-letter word `x_σ = F_i ^ n K_j E_i ^ m` (`pbwElement_singleton`); for a word
  `i, j` with `a i j = -1` the factor `f^n` has the power of the second root vector on the left
  and `e^m` has it on the right (`pbwElement_pair_neg`, `pbwElement_pair_pos`); the same for the
  word `i, i`, which is not reduced (`pbwElement_self`).
* Degrees: `x_σ` is homogeneous of degree `∑ m_r γ_r - ∑ n_r γ_r` (`pbwElement_mem_gradedPart`).
* The statement of the source: for a reduced word of the longest element of the Weyl group the
  `x_σ` are a basis of `U`, the `f^n` a basis of `U⁻` and the `e^m` a basis of `U⁺`
  (`exists_basis_pbwElement`, `exists_basis_pbwElement_neg`, `exists_basis_pbwElement_pos`).
-/

namespace QuantumGroup

namespace PBWElementSanity

open Finsupp

/-- The quantum parameter `v`, as a unit of the field `ℚ(v)` of rational functions. -/
noncomputable abbrev v : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter `v` is not a root of unity. -/
theorem v_pow_ne_one (n : ℕ) (hn : n ≠ 0) : v ^ n ≠ 1 :=
  IntegrableModule.mk0_X_pow_ne_one n hn

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- **The link with the monomials of `U_q(𝔤)`.**  The element `x_(n, j, m)` is the product of
the ordered monomial `f^n`, the element `K_j` of the torus part and the ordered monomial `e^m`
of the quantum group over `ℚ(v)` at the parameter `v`. -/
theorem pbwElement_eq (w : List I) (n : Fin w.length → ℕ) (j : I →₀ ℤ)
    (m : Fin w.length → ℕ) :
    Uq.pbwElement C w (n, j, m) =
      Uq.negPBWMonomial (RatFunc ℚ) v C w n * Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) j *
        Uq.posPBWMonomial (RatFunc ℚ) v C w m :=
  rfl

/-- At the triple `(0, 0, 0)` the element is `1`, for every word. -/
theorem pbwElement_zero (w : List I) : Uq.pbwElement C w (0, 0, 0) = 1 := by
  have h := PBWSanity.uq_monomials_zero (RatFunc ℚ) v C w
  rw [pbwElement_eq, Uq.K_zero, mul_one]
  exact (congrArg₂ (· * ·) h.2.1 h.1).trans (mul_one 1)

/-- With `j = 0` and `m = 0` the element is the monomial `f^n`. -/
theorem pbwElement_neg (w : List I) (n : Fin w.length → ℕ) :
    Uq.pbwElement C w (n, 0, 0) = Uq.negPBWMonomial (RatFunc ℚ) v C w n := by
  have h : Uq.posPBWMonomial (RatFunc ℚ) v C w 0 = 1 :=
    (PBWSanity.uq_monomials_zero (RatFunc ℚ) v C w).1
  rw [pbwElement_eq, Uq.K_zero, mul_one, h, mul_one]

/-- With `n = 0` and `j = 0` the element is the monomial `e^m`. -/
theorem pbwElement_pos (w : List I) (m : Fin w.length → ℕ) :
    Uq.pbwElement C w (0, 0, m) = Uq.posPBWMonomial (RatFunc ℚ) v C w m := by
  have h : Uq.negPBWMonomial (RatFunc ℚ) v C w 0 = 1 :=
    (PBWSanity.uq_monomials_zero (RatFunc ℚ) v C w).2.1
  rw [pbwElement_eq, Uq.K_zero, mul_one, h, one_mul]

/-- With `n = 0` and `m = 0` the element is `K_j`, the element of the torus part of `U` at the
element `j` of the root lattice. -/
theorem pbwElement_torus (w : List I) (j : I →₀ ℤ) :
    Uq.pbwElement C w (0, j, 0) = Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) j := by
  have h := PBWSanity.uq_monomials_zero (RatFunc ℚ) v C w
  have h1 : Uq.posPBWMonomial (RatFunc ℚ) v C w 0 = 1 := h.1
  have h2 : Uq.negPBWMonomial (RatFunc ℚ) v C w 0 = 1 := h.2.1
  rw [pbwElement_eq, h1, h2, one_mul, mul_one]

/-- The torus factor is multiplicative: `K_(j + j') = K_j K_(j')`. -/
theorem pbwElement_torus_add (w : List I) (j j' : I →₀ ℤ) :
    Uq.pbwElement C w (0, j + j', 0) =
      Uq.pbwElement C w (0, j, 0) * Uq.pbwElement C w (0, j', 0) := by
  rw [pbwElement_torus, pbwElement_torus, pbwElement_torus, Uq.K_mul_K]

/-- The torus factor at `-j` is the inverse of the one at `j`: `K_(-j) K_j = 1`. -/
theorem pbwElement_torus_neg (w : List I) (j : I →₀ ℤ) :
    Uq.pbwElement C w (0, -j, 0) * Uq.pbwElement C w (0, j, 0) = 1 := by
  rw [pbwElement_torus, pbwElement_torus, Uq.K_neg_mul_K]

/-- The torus factor at the multiple `n α_i` of a simple root is the `n`-th power of the
generator `K_(α_i)`; with the two preceding tests, `K_j` is the product of the
`K_(α_i) ^ j_i`. -/
theorem pbwElement_torus_nsmul (w : List I) (i : I) (n : ℕ) :
    Uq.pbwElement C w (0, n • single i 1, 0) =
      Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ^ n := by
  rw [pbwElement_torus, Uq.K_nsmul]
  rfl

/-- For a one-letter word the element is `F_i ^ n K_j E_i ^ m`. -/
theorem pbwElement_singleton (i : I) (n : Fin 1 → ℕ) (j : I →₀ ℤ) (m : Fin 1 → ℕ) :
    Uq.pbwElement C [i] (n, j, m) =
      Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ n 0 *
          Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) j *
        Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ m 0 := by
  rw [pbwElement_eq, PBWSanity.uq_negPBWMonomial_singleton,
    PBWSanity.uq_posPBWMonomial_singleton]

/-- For a two-letter word `i, j` with `a i j = -1` the factor `f^n` is
`(F_j F_i - v_i F_i F_j) ^ n_2 F_i ^ n_1`: the power of the second root vector stands on the
left. -/
theorem pbwElement_pair_neg {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (n : Fin 2 → ℕ) :
    Uq.pbwElement C [i, j] (n, 0, 0) =
      (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i -
          ((v ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
              Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j)) ^ n 1 *
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ n 0 := by
  rw [pbwElement_neg, PBWSanity.uq_negPBWMonomial_pair (RatFunc ℚ) v C hij h]

/-- For a two-letter word `i, j` with `a i j = -1` the factor `e^m` is
`E_i ^ m_1 (E_i E_j - v_i⁻¹ E_j E_i) ^ m_2`: the power of the second root vector stands on the
right. -/
theorem pbwElement_pair_pos {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (m : Fin 2 → ℕ) :
    Uq.pbwElement C [i, j] (0, 0, m) =
      Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ m 0 *
        (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j -
          (((v ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j *
              Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i)) ^ m 1 := by
  rw [pbwElement_pos, PBWSanity.uq_posPBWMonomial_pair (RatFunc ℚ) v C hij h]

/-- For the word `i, i`, which is not reduced, the second root vectors are `-K_i⁻¹ E_i` and
`-F_i K_i`, and the element is
`(-K_i⁻¹ E_i) ^ n_2 F_i ^ n_1 K_j E_i ^ m_1 (-F_i K_i) ^ m_2`. -/
theorem pbwElement_self (i : I) (n : Fin 2 → ℕ) (j : I →₀ ℤ) (m : Fin 2 → ℕ) :
    Uq.pbwElement C [i, i] (n, j, m) =
      (-(Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i (-1)) *
              Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i)) ^ n 1 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ n 0 *
          Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) j *
        (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i ^ m 0 *
          (-(Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
            Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i 1))) ^ m 1) := by
  rw [pbwElement_eq, PBWSanity.uq_negPBWMonomial_self, PBWSanity.uq_posPBWMonomial_self]

/-- **Degrees.**  For every word the element `x_(n, j, m)` is homogeneous of degree
`∑ r, m r • γ_r - ∑ r, n r • γ_r` for the grading of `U` by the root lattice, where `γ_r` is the
root of the position `r`. -/
theorem pbwElement_mem_gradedPart (w : List I) (n : Fin w.length → ℕ) (j : I →₀ ℤ)
    (m : Fin w.length → ℕ) :
    Uq.pbwElement C w (n, j, m) ∈
      Uq.gradedPart (RatFunc ℚ) v (RootDatum.rootLattice C)
        (∑ r, m r • C.wordRoot w r - ∑ r, n r • C.wordRoot w r) := by
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (PBWSanity.uq_pbwMonomial_mem_gradedPart (RatFunc ℚ) v C w n).2
    (Uq.K_mem_gradedPart (RatFunc ℚ) v (RootDatum.rootLattice C) j))
    (PBWSanity.uq_pbwMonomial_mem_gradedPart (RatFunc ℚ) v C w m).1
  rw [add_zero, neg_add_eq_sub] at h
  exact h

/-- **The elements `x_σ` of a longest word are a basis of `U`.**  For a reduced word `w` of the
longest element of the Weyl group there is a basis of `U` over `ℚ(v)`, indexed by the triples
`σ` of `S = ℕ^t × ℤ^ℓ × ℕ^t`, whose members are the elements `x_σ`. -/
theorem exists_basis_pbwElement {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (RatFunc ℚ)
        (Uq (RatFunc ℚ) v (RootDatum.rootLattice C)),
      ∀ σ, b σ = Uq.pbwElement C w σ := by
  classical
  have hfin : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨-, -, -, b, hb⟩ := Uq.pbw_basis_of_isLongestWord (k := RatFunc ℚ)
    (CartanDatum.IsLongestWord.isFiniteType C hw) v_pow_ne_one hw
  exact ⟨b, fun σ => hb σ.1 σ.2.1 σ.2.2⟩

/-- **The monomials `f^n` of a longest word are a basis of `U⁻`.**  For a reduced word `w` of
the longest element of the Weyl group there is a basis of the negative part of `U`, indexed by
`ℕ^t`, whose members are the elements `x_(n, 0, 0) = f^n`. -/
theorem exists_basis_pbwElement_neg {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis (Fin w.length → ℕ) (RatFunc ℚ)
        (Uq.negPart (RatFunc ℚ) v (RootDatum.rootLattice C)),
      ∀ n, (b n : Uq (RatFunc ℚ) v (RootDatum.rootLattice C)) = Uq.pbwElement C w (n, 0, 0) := by
  classical
  have hfin : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨-, ⟨b, hb⟩, -, -⟩ := Uq.pbw_basis_of_isLongestWord (k := RatFunc ℚ)
    (CartanDatum.IsLongestWord.isFiniteType C hw) v_pow_ne_one hw
  exact ⟨b, fun n => (hb n).trans (pbwElement_neg C w n).symm⟩

/-- **The monomials `e^m` of a longest word are a basis of `U⁺`.**  For a reduced word `w` of
the longest element of the Weyl group there is a basis of the positive part of `U`, indexed by
`ℕ^t`, whose members are the elements `x_(0, 0, m) = e^m`. -/
theorem exists_basis_pbwElement_pos {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis (Fin w.length → ℕ) (RatFunc ℚ)
        (Uq.posPart (RatFunc ℚ) v (RootDatum.rootLattice C)),
      ∀ m, (b m : Uq (RatFunc ℚ) v (RootDatum.rootLattice C)) = Uq.pbwElement C w (0, 0, m) := by
  classical
  have hfin : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨-, -, ⟨b, hb⟩, -⟩ := Uq.pbw_basis_of_isLongestWord (k := RatFunc ℚ)
    (CartanDatum.IsLongestWord.isFiniteType C hw) v_pow_ne_one hw
  exact ⟨b, fun m => (hb m).trans (pbwElement_pos C w m).symm⟩

end PBWElementSanity

end QuantumGroup
