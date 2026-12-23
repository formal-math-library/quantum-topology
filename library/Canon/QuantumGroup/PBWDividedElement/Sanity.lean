/-
Tests for the elements `e^ev(n)` and `e(n, δ)` of the quantum group over a field of rational
functions.
-/
import Canon.QuantumGroup.PBWDividedElement
import Canon.QuantumGroup.CartanQ.Sanity
import Canon.QuantumGroup.CartanQEv.Sanity
import Canon.QuantumGroup.EvenPart.Sanity
import Canon.QuantumGroup.PBW.Sanity
import Canon.QuantumGroup.PBWCartan.Sanity
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.Data.Complex.Basic

/-!
# The elements `e^ev(n)` and `e(n, δ)`: tests

Throughout `v` is the quantum parameter, a unit of `k(v)`, and `U` is the quantum group of a
Cartan datum `C` over `k(v)` at `v`, with torus part indexed by the root lattice.

* The map from the Laurent polynomials in the `K_j`: a monomial goes to the element of the torus
  part with the same exponents, `K_j` to `K_(α_j)`, `K_j ^ 2` to its square and `K_j⁻¹` to its
  inverse (`ofLaurent_single`, `ofLaurent_single_unit`, `ofLaurent_single_two_neg`); the map is
  injective and its image has degree `0` (`ofLaurent_injective`, `ofLaurent_mem_gradedPart`).
* The elements are the products of their four factors (`pbwDividedElementEv_eq`,
  `pbwDividedElement_eq`); `e(n, 0) = e^ev(n)` and `e(n, δ)` is `e^ev(n)` with the monomial `K^δ`
  inserted after `Q^ev(n₂)` (`pbwDividedElement_zero_right`, `pbwDividedElement_eq_mul`).
* Values: `e^ev(0) = 1`; `e^ev(0, 0, m) = E^(m)`; `e^ev(n, 0, 0) = F^(n) K_n`; `e^ev(0, n, 0)` is
  the image of `Q^ev(n)`, which is `(1 - K_(α_j) ^ 2) / (1 - q_j)` at a unit vector; `e(0, δ)` is
  `K^δ`, which is `K_(α_j)` at a unit vector; `e^ev(n)` is the product of its three blocks.
* Words: for a one-letter word `e^ev(n) = F_i^((a)) K_(α_i) ^ a Q^ev(n₂) E_i^((b))`, in
  particular `F_i K_(α_i)` and `F_i K_(α_i) E_i`, and `e(n, δ)` has `K^δ` after `Q^ev(n₂)`, in
  particular `F_i K_(α_i) ^ 2` and `K_(α_i) E_i`; for a word `i, j` with `a i j = -1` the second
  root vector is followed by `K` at the root `α_i + α_j` (`pbwDividedElementEv_singleton`,
  `pbwDividedElementEv_singleton_one`, `pbwDividedElement_singleton`,
  `pbwDividedElement_singleton_unit`, `pbwDividedElementEv_pair`); the quantum factorials at `v_i`
  are not zero, so no divided power takes its default value
  (`qFactorial_smul_pbwDividedElementEv_singleton`).
* Degrees: both elements are homogeneous of degree `∑ (n₃)_r γ_r - ∑ (n₁)_r γ_r`.
* The even part: the factor `Q^ev(n₂)` is even, and for a one-letter word so is `e^ev(n)`; the
  element `e(0, e_j) = K_(α_j)` is not, in characteristic different from `2`.
* Separation: `e(0, e_j) ≠ e^ev(0)` and `e^ev(0, e_j, 0) ≠ e^ev(0)`.
* For a longest word the elements `e^ev(0, 0, m)` are a basis of the positive part
  (`pbwDividedElementEv_pos_linearIndependent_span`).
* The case of the source: `𝔰𝔩_2` over `ℂ` (`pbwDividedElementEv_typeA_one`).
-/

namespace QuantumGroup

namespace PBWDividedElementSanity

/-! ### The map from the Laurent polynomials in the `K_j` -/

section Laurent

variable (K : Type) [Field K] (q : Kˣ) {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The monomial with exponent vector `μ` and coefficient `a` goes to `a K_μ`, where `K_μ` is the
element of the torus part at `∑ μ_j α_j`. -/
theorem ofLaurent_single (μ : I → ℤ) (a : K) :
    Uq.ofLaurent K q C (AddMonoidAlgebra.single μ a) =
      a • Uq.K K q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ) := by
  rw [Uq.ofLaurent, AddMonoidAlgebra.lift_single]
  rfl

/-- The generator `K_j` of the Laurent polynomials, the monomial of the `j`-th unit vector, goes
to the generator `K_(α_j)` of the quantum group. -/
theorem ofLaurent_single_unit (j : I) :
    Uq.ofLaurent K q C (AddMonoidAlgebra.single (Pi.single j 1) 1) =
      Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) := by
  rw [ofLaurent_single, one_smul]
  congr 1
  ext i
  simp [RootDatum.rootLattice, Finsupp.single_apply]

/-- The square `K_j ^ 2` goes to `K_(α_j) ^ 2` and the inverse `K_j⁻¹`, the monomial of minus the
`j`-th unit vector, to the inverse `K_(-α_j)` of `K_(α_j)`. -/
theorem ofLaurent_single_two_neg (j : I) :
    Uq.ofLaurent K q C (AddMonoidAlgebra.single (Pi.single j 2) 1) =
        Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ^ 2 ∧
      Uq.ofLaurent K q C (AddMonoidAlgebra.single (Pi.single j (-1)) 1) *
        Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) = 1 := by
  have h2 : (AddMonoidAlgebra.single (Pi.single j 2) 1 : AddMonoidAlgebra K (I → ℤ)) =
      AddMonoidAlgebra.single (Pi.single j 1) 1 ^ 2 := by
    rw [AddMonoidAlgebra.single_pow, one_pow, ← Pi.single_smul]
    rfl
  have h3 : (AddMonoidAlgebra.single (Pi.single j (-1)) 1 : AddMonoidAlgebra K (I → ℤ)) *
      AddMonoidAlgebra.single (Pi.single j 1) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, neg_add_cancel,
      Pi.single_zero]
    rfl
  refine ⟨by rw [h2, map_pow, ofLaurent_single_unit], ?_⟩
  rw [← ofLaurent_single_unit, ← map_mul, h3, map_one]

omit [DecidableEq I] in
/-- The map is injective: the quantum group contains the Laurent polynomial algebra in the
`K_(α_j)`. -/
theorem ofLaurent_injective : Function.Injective (Uq.ofLaurent K q C) := by
  have hli : LinearIndependent K (fun μ : I → ℤ =>
      Uq.K K q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ)) :=
    (Uq.linearIndependent_K (k := K) (q := q) (R := RootDatum.rootLattice C)).comp _
      Finsupp.equivFunOnFinite.symm.injective
  have h : ∀ x : AddMonoidAlgebra K (I → ℤ), Uq.ofLaurent K q C x =
      Finsupp.linearCombination K (fun μ : I → ℤ =>
        Uq.K K q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ)) x.coeff := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, AddMonoidAlgebra.coeff_zero, map_zero]
    | add f g hf hg => rw [map_add, AddMonoidAlgebra.coeff_add, map_add, hf, hg]
    | single μ a =>
      rw [ofLaurent_single, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  intro x y hxy
  rw [h, h] at hxy
  exact AddMonoidAlgebra.coeff_injective (hli hxy)

omit [DecidableEq I] in
/-- The image of a Laurent polynomial has degree `0` for the grading by the root lattice. -/
theorem ofLaurent_mem_gradedPart (x : AddMonoidAlgebra K (I → ℤ)) :
    Uq.ofLaurent K q C x ∈ Uq.gradedPart K q (RootDatum.rootLattice C) 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single μ a =>
    rw [ofLaurent_single]
    exact Submodule.smul_mem _ _ (Uq.K_mem_gradedPart K q (RootDatum.rootLattice C) _)

omit [DecidableEq I] in
/-- A monomial with even exponents goes into the even part of the quantum group. -/
theorem ofLaurent_single_two_nsmul_mem (μ : I → ℤ) (c : K) :
    Uq.ofLaurent K q C (AddMonoidAlgebra.single (2 • μ) c) ∈
      Uq.evenPart K q (RootDatum.rootLattice C) := by
  have h : (Finsupp.equivFunOnFinite.symm (2 • μ) : I →₀ ℤ) =
      2 • Finsupp.equivFunOnFinite.symm μ := DFunLike.ext _ _ fun _ => rfl
  rw [ofLaurent_single, h]
  exact Subalgebra.smul_mem _ (EvenPartSanity.K_two_nsmul_mem _) _

end Laurent

/-! ### The elements `e^ev(n)` and `e(n, δ)` -/

section Elements

open Finsupp

variable (k : Type) [Field k] {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The quantum parameter `v`, as a unit of the field `k(v)` of rational functions. -/
noncomputable abbrev v : (RatFunc k)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter `v` is not a root of unity. -/
theorem v_pow_ne_one (n : ℕ) (hn : n ≠ 0) : v k ^ n ≠ 1 := by
  intro h
  have h1 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  exact HabiroLe.CartanQEvSanity.X_pow_ne_one k hn h1

/-- **The link with the factors.**  The element `e^ev(n₁, n₂, n₃)` is the product of the monomial
`F^(n₁)` in divided powers, the element `K` of the torus part at `∑ (n₁)_r γ_r`, the image of the
Laurent polynomial `Q^ev(n₂)` and the monomial `E^(n₃)` in divided powers: the second factor
`K_(n₁) = ∏ K_(γ_r) ^ (n₁)_r` is `K` at minus the degree of `F^(n₁)`. -/
theorem pbwDividedElementEv_eq (w : List I) (n₁ : Fin w.length → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin w.length → ℕ) :
    Uq.pbwDividedElementEv k C w (n₁, n₂, n₃) =
      Uq.negDividedMonomial (RatFunc k) (v k) C w n₁ *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (∑ r, n₁ r • C.wordRoot w r) *
          Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n₂) *
        Uq.posDividedMonomial (RatFunc k) (v k) C w n₃ := by
  rw [Uq.pbwDividedElementEv, Uq.PBWCartanSanity.pbwCartan_eq_K]

/-- **The link with the factors.**  The element `e(n, δ)` is the same product with the image of
the Laurent polynomial `Q(n₂, δ)` in the third place. -/
theorem pbwDividedElement_eq (w : List I) (n₁ : Fin w.length → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin w.length → ℕ) (δ : I → Fin 2) :
    Uq.pbwDividedElement k C w (n₁, n₂, n₃) δ =
      Uq.negDividedMonomial (RatFunc k) (v k) C w n₁ *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (∑ r, n₁ r • C.wordRoot w r) *
          Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQ k C.d n₂ δ) *
        Uq.posDividedMonomial (RatFunc k) (v k) C w n₃ := by
  rw [Uq.pbwDividedElement, Uq.PBWCartanSanity.pbwCartan_eq_K]

/-- With `δ = 0` the element `e(n, δ)` is `e^ev(n)`. -/
theorem pbwDividedElement_zero_right (w : List I)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    Uq.pbwDividedElement k C w n 0 = Uq.pbwDividedElementEv k C w n := by
  rw [Uq.pbwDividedElement, HabiroLe.CartanQSanity.cartanQ_zero_right, Uq.pbwDividedElementEv]

/-- The element `e(n, δ)` is `e^ev(n)` with the monomial `K^δ = ∏ K_(α_j) ^ δ_j` inserted after
the factor `Q^ev(n₂)`: `e(n, δ) = F^(n₁) K_(n₁) Q^ev(n₂) K^δ E^(n₃)`. -/
theorem pbwDividedElement_eq_mul (w : List I) (n₁ : Fin w.length → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin w.length → ℕ) (δ : I → Fin 2) :
    Uq.pbwDividedElement k C w (n₁, n₂, n₃) δ =
      Uq.negDividedMonomial (RatFunc k) (v k) C w n₁ *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (∑ r, n₁ r • C.wordRoot w r) *
          (Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n₂) *
            Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
              (equivFunOnFinite.symm fun j => ((δ j : ℕ) : ℤ))) *
        Uq.posDividedMonomial (RatFunc k) (v k) C w n₃ := by
  rw [pbwDividedElement_eq, HabiroLe.CartanQSanity.cartanQ_eq_mul_single, map_mul,
    ofLaurent_single, one_smul]

/-- At the triple `(0, 0, 0)` the element `e^ev` is `1`, for every word. -/
theorem pbwDividedElementEv_zero (w : List I) : Uq.pbwDividedElementEv k C w (0, 0, 0) = 1 := by
  have h := PBWSanity.uq_monomials_zero (RatFunc k) (v k) C w
  have h3 : Uq.posDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.1
  have h4 : Uq.negDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.2
  rw [pbwDividedElementEv_eq, h3, h4, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]
  simp [Uq.K_zero]

/-- With `n₁ = 0` and `n₂ = 0` the element `e^ev` is the monomial `E^(n₃)`. -/
theorem pbwDividedElementEv_pos (w : List I) (m : Fin w.length → ℕ) :
    Uq.pbwDividedElementEv k C w (0, 0, m) = Uq.posDividedMonomial (RatFunc k) (v k) C w m := by
  have h4 : Uq.negDividedMonomial (RatFunc k) (v k) C w 0 = 1 :=
    (PBWSanity.uq_monomials_zero (RatFunc k) (v k) C w).2.2.2
  rw [pbwDividedElementEv_eq, h4, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]
  simp [Uq.K_zero]

/-- With `n₂ = 0` and `n₃ = 0` the element `e^ev` is `F^(n₁) K_(n₁)`: the monomial `F^(n₁)`
followed by the element of the torus part at `∑ (n₁)_r γ_r`, minus the degree of `F^(n₁)`. -/
theorem pbwDividedElementEv_neg (w : List I) (n : Fin w.length → ℕ) :
    Uq.pbwDividedElementEv k C w (n, 0, 0) =
      Uq.negDividedMonomial (RatFunc k) (v k) C w n *
        Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (∑ r, n r • C.wordRoot w r) := by
  have h3 : Uq.posDividedMonomial (RatFunc k) (v k) C w 0 = 1 :=
    (PBWSanity.uq_monomials_zero (RatFunc k) (v k) C w).2.2.1
  rw [pbwDividedElementEv_eq, h3, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one, mul_one,
    mul_one]

/-- With `n₁ = 0` and `n₃ = 0` the element `e^ev` is the image of the Laurent polynomial
`Q^ev(n₂)`. -/
theorem pbwDividedElementEv_cartan (w : List I) (n : I → ℕ) :
    Uq.pbwDividedElementEv k C w (0, n, 0) =
      Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n) := by
  have h := PBWSanity.uq_monomials_zero (RatFunc k) (v k) C w
  have h3 : Uq.posDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.1
  have h4 : Uq.negDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.2
  rw [pbwDividedElementEv_eq, h3, h4]
  simp [Uq.K_zero]

/-- **Value.**  `e^ev(0, e_j, 0) = (1 - K_(α_j) ^ 2) / (1 - q_j)` with `q_j = v ^ (2 d_j)`: the
parameter of the factor `Q^ev` at the index `j` is the square of `v_j = v ^ d_j`. -/
theorem pbwDividedElementEv_cartan_unit (w : List I) (j : I) :
    Uq.pbwDividedElementEv k C w (0, Pi.single j 1, 0) =
      (1 - (RatFunc.X : RatFunc k) ^ (2 * C.d j))⁻¹ •
        (1 - Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
          ((RootDatum.rootLattice C).root j) ^ 2) := by
  rw [pbwDividedElementEv_cartan, HabiroLe.CartanQEvSanity.cartanQEv_single_one, map_mul, map_sub,
    map_one, (ofLaurent_single_two_neg (RatFunc k) (v k) C j).1, ofLaurent_single,
    show (equivFunOnFinite.symm (0 : I → ℤ) : I →₀ ℤ) = 0 from
      DFunLike.ext _ _ fun _ => rfl, Uq.K_zero, mul_smul_comm, mul_one]

/-- At the triple `(0, 0, 0)` and `δ = 0` the element `e(n, δ)` is `1`, for every word. -/
theorem pbwDividedElement_zero (w : List I) : Uq.pbwDividedElement k C w (0, 0, 0) 0 = 1 := by
  rw [pbwDividedElement_zero_right, pbwDividedElementEv_zero]

/-- At the triple `(0, 0, 0)` the element `e(n, δ)` is the monomial `K^δ = ∏ K_(α_j) ^ δ_j`: the
element of the torus part at `∑ δ_j α_j`. -/
theorem pbwDividedElement_torus (w : List I) (δ : I → Fin 2) :
    Uq.pbwDividedElement k C w (0, 0, 0) δ =
      Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
        (equivFunOnFinite.symm fun j => ((δ j : ℕ) : ℤ)) := by
  have h := PBWSanity.uq_monomials_zero (RatFunc k) (v k) C w
  have h3 : Uq.posDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.1
  have h4 : Uq.negDividedMonomial (RatFunc k) (v k) C w 0 = 1 := h.2.2.2
  rw [pbwDividedElement_eq_mul, h3, h4, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]
  simp [Uq.K_zero]

/-- **Value.**  At the triple `(0, 0, 0)` and the `j`-th unit vector `δ = e_j` the element
`e(n, δ)` is the generator `K_(α_j)`. -/
theorem pbwDividedElement_torus_unit (w : List I) (j : I) :
    Uq.pbwDividedElement k C w (0, 0, 0) (Pi.single j 1) =
      Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) := by
  rw [pbwDividedElement_torus]
  congr 1
  ext i
  by_cases hij : i = j
  · subst hij
    simp [RootDatum.rootLattice]
  · simp [RootDatum.rootLattice, Pi.single_apply, hij]

/-- **Value: a one-letter word.**  For the word `i` the element `e^ev(n)` is
`F_i^((n₁)) K_(α_i) ^ n₁ Q^ev(n₂) E_i^((n₃))`, with the divided powers taken at
`v_i = v ^ d_i`. -/
theorem pbwDividedElementEv_singleton (i : I) (n₁ : Fin 1 → ℕ) (n₂ : I → ℕ) (n₃ : Fin 1 → ℕ) :
    Uq.pbwDividedElementEv k C [i] (n₁, n₂, n₃) =
      dividedPowerB (v k ^ C.d i) (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i) (n₁ 0) *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i) ^ n₁ 0 *
          Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n₂) *
        dividedPowerB (v k ^ C.d i) (Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i)
          (n₃ 0) := by
  have hroot : C.wordRoot [i] ⟨0, Nat.succ_pos _⟩ = (RootDatum.rootLattice C).root i :=
    C.wordRoot_zero i []
  have hsum : ∑ r : Fin [i].length, n₁ r • C.wordRoot [i] r =
      n₁ 0 • (RootDatum.rootLattice C).root i := by
    rw [← hroot]
    exact Fin.sum_univ_one _
  rw [pbwDividedElementEv_eq, PBWSanity.uq_negDividedMonomial_singleton,
    PBWSanity.uq_posDividedMonomial_singleton, hsum, Uq.K_nsmul]

/-- **No default value.**  The parameter `v` is not a root of unity, so the quantum factorials at
`v_i` are not zero and the divided powers are quotients by them: for the word `i`,
`[n₁]! [n₃]! e^ev(n) = F_i ^ n₁ K_(α_i) ^ n₁ Q^ev(n₂) E_i ^ n₃`. -/
theorem qFactorial_smul_pbwDividedElementEv_singleton (i : I) (n₁ : Fin 1 → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin 1 → ℕ) :
    (qFactorial (v k ^ C.d i) (n₁ 0) * qFactorial (v k ^ C.d i) (n₃ 0)) •
        Uq.pbwDividedElementEv k C [i] (n₁, n₂, n₃) =
      Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i ^ n₁ 0 *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i) ^ n₁ 0 *
          Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n₂) *
        Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i ^ n₃ 0 := by
  have h1 := qFactorial_smul_dividedPower (v k ^ C.d i)
    (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i)
    (KBinomial.qFactorial_ne_zero (Uq.pow_d_ne_one (v_pow_ne_one k) i) (n₁ 0))
  have h3 := qFactorial_smul_dividedPower (v k ^ C.d i)
    (Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i)
    (KBinomial.qFactorial_ne_zero (Uq.pow_d_ne_one (v_pow_ne_one k) i) (n₃ 0))
  rw [pbwDividedElementEv_singleton, ← h1, ← h3]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm]

/-- **Value: the generators of the even part.**  For the word `i`, at `n₁ = 1` the element
`e^ev` is the product `F_i K_(α_i)`, and at `n₁ = n₃ = 1` it is `F_i K_(α_i) E_i`. -/
theorem pbwDividedElementEv_singleton_one (i : I) :
    Uq.pbwDividedElementEv k C [i] (fun _ => 1, 0, 0) =
        Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ∧
      Uq.pbwDividedElementEv k C [i] (fun _ => 1, 0, fun _ => 1) =
        Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i *
            Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) *
          Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i := by
  constructor
  · rw [pbwDividedElementEv_singleton, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]
    simp [dividedPower_zero, dividedPower_one]
  · rw [pbwDividedElementEv_singleton, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]
    simp [dividedPower_one]

/-- **Value: a one-letter word.**  For the word `i` the element `e(n, δ)` is
`F_i^((n₁)) K_(α_i) ^ n₁ Q^ev(n₂) K^δ E_i^((n₃))`. -/
theorem pbwDividedElement_singleton (i : I) (n₁ : Fin 1 → ℕ) (n₂ : I → ℕ) (n₃ : Fin 1 → ℕ)
    (δ : I → Fin 2) :
    Uq.pbwDividedElement k C [i] (n₁, n₂, n₃) δ =
      dividedPowerB (v k ^ C.d i) (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i) (n₁ 0) *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i) ^ n₁ 0 *
          (Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n₂) *
            Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
              (equivFunOnFinite.symm fun j => ((δ j : ℕ) : ℤ))) *
        dividedPowerB (v k ^ C.d i) (Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i)
          (n₃ 0) := by
  have hroot : C.wordRoot [i] ⟨0, Nat.succ_pos _⟩ = (RootDatum.rootLattice C).root i :=
    C.wordRoot_zero i []
  have hsum : ∑ r : Fin [i].length, n₁ r • C.wordRoot [i] r =
      n₁ 0 • (RootDatum.rootLattice C).root i := by
    rw [← hroot]
    exact Fin.sum_univ_one _
  rw [pbwDividedElement_eq_mul, PBWSanity.uq_negDividedMonomial_singleton,
    PBWSanity.uq_posDividedMonomial_singleton, hsum, Uq.K_nsmul]

/-- **Value: the place of `K^δ`.**  For the word `i` and `δ = e_i`: at `n₁ = 1` the element
`e(n, δ)` is `F_i K_(α_i) ^ 2`, the monomial `K^δ` standing next to `K_(n₁)`; at `n₃ = 1` it is
`K_(α_i) E_i`, the monomial `K^δ` standing to the left of the positive factor. -/
theorem pbwDividedElement_singleton_unit (i : I) :
    Uq.pbwDividedElement k C [i] (fun _ => 1, 0, 0) (Pi.single i 1) =
        Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ^ 2 ∧
      Uq.pbwDividedElement k C [i] (0, 0, fun _ => 1) (Pi.single i 1) =
        Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) *
          Uq.E (RatFunc k) (v k) (RootDatum.rootLattice C) i := by
  have hδ : (equivFunOnFinite.symm fun j => (((Pi.single i 1 : I → Fin 2) j : ℕ) : ℤ)) =
      (RootDatum.rootLattice C).root i := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp [RootDatum.rootLattice]
    · simp [RootDatum.rootLattice, Pi.single_apply, hij]
  constructor
  · rw [pbwDividedElement_singleton, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one, hδ]
    simp [dividedPower_zero, dividedPower_one, pow_two, mul_assoc]
  · rw [pbwDividedElement_singleton, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one, hδ]
    simp [dividedPower_zero, dividedPower_one]

/-- **Value: a two-letter word.**  For the word `i, j` with `a i j = -1`, at the second unit
vector `n₁ = (0, 1)` the element `e^ev` is `(F_j F_i - v_i F_i F_j) K_(α_i + α_j)`: the second
root vector of the word followed by `K` at its root `γ_2 = α_i + α_j`, which is not simple. -/
theorem pbwDividedElementEv_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) :
    Uq.pbwDividedElementEv k C [i, j] (Pi.single 1 1, 0, 0) =
      (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) j *
            Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i -
          ((v k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) •
            (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i *
              Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) j)) *
        Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (single i 1 + single j 1) := by
  have hroot : C.wordRoot [i, j] (1 : Fin 2) = single i 1 + single j 1 := by
    have h1 : C.wordRoot [i, j] (1 : Fin 2) = C.rootLatticeReflection i (single j 1) := rfl
    rw [h1, C.rootLatticeReflection_single, one_mul, h, sub_eq_add_neg, ← Finsupp.single_neg,
      neg_neg, add_comm]
  have hsum : ∑ r : Fin [i, j].length, (Pi.single 1 1 : Fin 2 → ℕ) r • C.wordRoot [i, j] r =
      single i 1 + single j 1 := by
    rw [← hroot]
    refine (Fin.sum_univ_two _).trans ?_
    simp
  rw [pbwDividedElementEv_neg, PBWSanity.uq_negDividedMonomial_pair (RatFunc k) (v k) C hij h,
    hsum]
  simp [dividedPower_zero, dividedPower_one]

/-- **Degrees.**  For every word the elements `e^ev(n)` and `e(n, δ)` are homogeneous of degree
`∑ r, (n₃)_r • γ_r - ∑ r, (n₁)_r • γ_r` for the grading of the quantum group by the root
lattice: the factors from the torus part have degree `0`. -/
theorem pbwDividedElement_mem_gradedPart (w : List I) (n₁ : Fin w.length → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin w.length → ℕ) (δ : I → Fin 2) :
    Uq.pbwDividedElementEv k C w (n₁, n₂, n₃) ∈
        Uq.gradedPart (RatFunc k) (v k) (RootDatum.rootLattice C)
          (∑ r, n₃ r • C.wordRoot w r - ∑ r, n₁ r • C.wordRoot w r) ∧
      Uq.pbwDividedElement k C w (n₁, n₂, n₃) δ ∈
        Uq.gradedPart (RatFunc k) (v k) (RootDatum.rootLattice C)
          (∑ r, n₃ r • C.wordRoot w r - ∑ r, n₁ r • C.wordRoot w r) := by
  have key : ∀ x : AddMonoidAlgebra (RatFunc k) (I → ℤ),
      Uq.negDividedMonomial (RatFunc k) (v k) C w n₁ *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) (∑ r, n₁ r • C.wordRoot w r) *
          Uq.ofLaurent (RatFunc k) (v k) C x *
        Uq.posDividedMonomial (RatFunc k) (v k) C w n₃ ∈
        Uq.gradedPart (RatFunc k) (v k) (RootDatum.rootLattice C)
          (∑ r, n₃ r • C.wordRoot w r - ∑ r, n₁ r • C.wordRoot w r) := by
    intro x
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (PBWSanity.uq_dividedMonomial_mem_gradedPart (RatFunc k) (v k) C w n₁).2
      (Uq.K_mem_gradedPart (RatFunc k) (v k) (RootDatum.rootLattice C)
        (∑ r, n₁ r • C.wordRoot w r)))
      (ofLaurent_mem_gradedPart (RatFunc k) (v k) C x))
      (PBWSanity.uq_dividedMonomial_mem_gradedPart (RatFunc k) (v k) C w n₃).1
    rw [add_zero, add_zero, neg_add_eq_sub] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [pbwDividedElementEv_eq]
    exact key _
  · rw [pbwDividedElement_eq]
    exact key _

/-! ### The even part -/

/-- The factor `Q^ev(n₂)` lies in the even part of the quantum group, the subalgebra generated by
the `E_i`, the `F_i K_(α_i)` and the squares of the `K_μ`: it is a Laurent polynomial in the
squares `K_(α_j) ^ 2`. -/
theorem ofLaurent_cartanQEv_mem_evenPart (n : I → ℕ) :
    Uq.ofLaurent (RatFunc k) (v k) C (HabiroLe.cartanQEv k C.d n) ∈
      Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C) := by
  have hS : ∀ (j : I) (m : ℤ) (c : RatFunc k),
      (AddMonoidAlgebra.single (Pi.single j (2 * m)) c : AddMonoidAlgebra (RatFunc k) (I → ℤ)) ∈
        (Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C)).comap
          (Uq.ofLaurent (RatFunc k) (v k) C) := by
    intro j m c
    have h : (Pi.single j (2 * m) : I → ℤ) = 2 • Pi.single j m := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp [two_mul]
      · simp [Pi.single_eq_of_ne hij]
    rw [h]
    exact ofLaurent_single_two_nsmul_mem (RatFunc k) (v k) C _ c
  show HabiroLe.cartanQEv k C.d n ∈
    (Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C)).comap
      (Uq.ofLaurent (RatFunc k) (v k) C)
  refine Subalgebra.prod_mem _ fun j _ => ?_
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
  · rw [← mul_neg]
    exact hS j _ 1
  · refine Subalgebra.prod_mem _ fun i _ => Subalgebra.sub_mem _ (Subalgebra.one_mem _) ?_
    have h := hS j 1 ((RatFunc.X ^ (2 * C.d j)) ^ (-⌊((n j : ℚ) - 1) / 2⌋) *
      (RatFunc.X ^ (2 * C.d j)) ^ i)
    rw [mul_one] at h
    exact h
  · have h := hS j 0
      (∏ i ∈ Finset.range (n j), (1 - RatFunc.X ^ (2 * C.d j) * (RatFunc.X ^ (2 * C.d j)) ^ i))⁻¹
    rw [mul_zero, Pi.single_zero] at h
    exact h

/-- For a one-letter word the element `e^ev(n)` lies in the even part of the quantum group:
`F_i^((a)) K_(α_i) ^ a` is a multiple of `(F_i K_(α_i)) ^ a`.  The factor `K_(n₁)` is what makes
the negative factor even. -/
theorem pbwDividedElementEv_singleton_mem_evenPart (i : I) (n₁ : Fin 1 → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin 1 → ℕ) :
    Uq.pbwDividedElementEv k C [i] (n₁, n₂, n₃) ∈
      Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C) := by
  have hFK : ∀ a : ℕ, Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i ^ a *
      Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ^ a ∈
        Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C) := by
    intro a
    induction a with
    | zero => rw [pow_zero, pow_zero, one_mul]; exact Subalgebra.one_mem _
    | succ a ih =>
      have hconj := EvenPartSanity.K_mul_mul_K_neg_mem (-(a • (RootDatum.rootLattice C).root i))
        (EvenPartSanity.F_mul_K_mem (k := RatFunc k) (q := v k) (R := RootDatum.rootLattice C) i)
      have hid : Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i ^ (a + 1) *
          Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i) ^ (a + 1) =
          Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i ^ a *
            Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root i) ^ a *
            (Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
                (-(a • (RootDatum.rootLattice C).root i)) *
              (Uq.F (RatFunc k) (v k) (RootDatum.rootLattice C) i *
                Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
                  ((RootDatum.rootLattice C).root i)) *
              Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
                (-(-(a • (RootDatum.rootLattice C).root i)))) := by
        rw [neg_neg, ← Uq.K_nsmul, ← Uq.K_nsmul, pow_succ]
        simp only [mul_assoc]
        rw [← mul_assoc (Uq.K (RatFunc k) (v k) (RootDatum.rootLattice C)
          (a • (RootDatum.rootLattice C).root i)), Uq.K_mul_K, add_neg_cancel, Uq.K_zero, one_mul,
          Uq.K_mul_K, succ_nsmul']
      rw [hid]
      exact Subalgebra.mul_mem _ ih hconj
  rw [pbwDividedElementEv_singleton]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ (ofLaurent_cartanQEv_mem_evenPart k C n₂)) ?_
  · rw [dividedPowerB, smul_mul_assoc]
    exact Subalgebra.smul_mem _ (hFK (n₁ 0)) _
  · rw [dividedPowerB]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (EvenPartSanity.E_mem i) _) _

/-- **A non-example.**  In characteristic different from `2` the element `e(0, e_j)`, the
generator `K_(α_j)`, does not lie in the even part: the elements `e(n, δ)` with `δ ≠ 0` are not
among the elements `e^ev(n)`. -/
theorem pbwDividedElement_torus_unit_notMem_evenPart (h2 : (2 : k) ≠ 0) (w : List I) (j : I) :
    Uq.pbwDividedElement k C w (0, 0, 0) (Pi.single j 1) ∉
      Uq.evenPart (RatFunc k) (v k) (RootDatum.rootLattice C) := by
  have h2' : (2 : RatFunc k) ≠ 0 := by
    have h := (map_ne_zero (algebraMap k (RatFunc k))).mpr h2
    rwa [map_ofNat] at h
  rw [pbwDividedElement_torus_unit]
  exact EvenPartSanity.K_single_notMem_evenPart h2' j

/-! ### Separation -/

/-- **A non-example.**  The element `e(0, e_j) = K_(α_j)` is not `e^ev(0) = 1`: the tuple `δ`
is not ignored. -/
theorem pbwDividedElement_torus_unit_ne (w : List I) (j : I) :
    Uq.pbwDividedElement k C w (0, 0, 0) (Pi.single j 1) ≠
      Uq.pbwDividedElementEv k C w (0, 0, 0) := by
  rw [pbwDividedElement_torus_unit, pbwDividedElementEv_zero, ← Uq.K_zero]
  intro h
  have h1 : (single j 1 : I →₀ ℤ) = 0 := Uq.K_injective _ _ _ h
  rw [Finsupp.single_eq_zero] at h1
  exact one_ne_zero h1

/-- **A non-example.**  The element `e^ev(0, e_j, 0) = (1 - K_(α_j) ^ 2) / (1 - q_j)` is not
`e^ev(0) = 1`: the middle block of the index is not ignored. -/
theorem pbwDividedElementEv_cartan_unit_ne (w : List I) (j : I) :
    Uq.pbwDividedElementEv k C w (0, Pi.single j 1, 0) ≠
      Uq.pbwDividedElementEv k C w (0, 0, 0) := by
  rw [pbwDividedElementEv_cartan, pbwDividedElementEv_zero]
  intro h
  exact HabiroLe.CartanQEvSanity.cartanQEv_single_one_ne_one k C.d j (C.d_pos j).ne'
    (ofLaurent_injective (RatFunc k) (v k) C (h.trans (map_one _).symm))

/-! ### Blocks, bases and the case of the source -/

/-- The element `e^ev(n)` is the product of its three blocks:
`e^ev(n₁, n₂, n₃) = e^ev(n₁, 0, 0) e^ev(0, n₂, 0) e^ev(0, 0, n₃)`. -/
theorem pbwDividedElementEv_eq_mul_blocks (w : List I) (n₁ : Fin w.length → ℕ) (n₂ : I → ℕ)
    (n₃ : Fin w.length → ℕ) :
    Uq.pbwDividedElementEv k C w (n₁, n₂, n₃) =
      Uq.pbwDividedElementEv k C w (n₁, 0, 0) * Uq.pbwDividedElementEv k C w (0, n₂, 0) *
        Uq.pbwDividedElementEv k C w (0, 0, n₃) := by
  rw [pbwDividedElementEv_neg, pbwDividedElementEv_cartan, pbwDividedElementEv_pos,
    pbwDividedElementEv_eq]

/-- **The positive block of a longest word is a basis of `U⁺`.**  For a reduced word `w` of the
longest element of the Weyl group the elements `e^ev(0, 0, m) = E^(m)` are linearly independent
over `k(v)` and span the positive part of the quantum group. -/
theorem pbwDividedElementEv_pos_linearIndependent_span {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent (RatFunc k)
        (fun m : Fin w.length → ℕ => Uq.pbwDividedElementEv k C w (0, 0, m)) ∧
      Submodule.span (RatFunc k)
          (Set.range fun m : Fin w.length → ℕ => Uq.pbwDividedElementEv k C w (0, 0, m)) =
        Subalgebra.toSubmodule (Uq.posPart (RatFunc k) (v k) (RootDatum.rootLattice C)) := by
  have h : (fun m : Fin w.length → ℕ => Uq.pbwDividedElementEv k C w (0, 0, m)) =
      Uq.posDividedMonomial (RatFunc k) (v k) C w := funext fun m => pbwDividedElementEv_pos k C w m
  rw [h]
  exact (PBWSanity.uq_dividedMonomial_linearIndependent_span (RatFunc k) (v k) C
    (CartanDatum.IsLongestWord.isFiniteType C hw) (v_pow_ne_one k) hw).1

/-- **The case of the source: `𝔰𝔩_2` over the complex numbers.**  For the Cartan datum of type
`A₁` and its longest reduced word, the one-letter word, the element `e^ev(1, 1, 1)` of the
quantum group over `ℂ(v)` is `F K (1 - K ^ 2) E / (1 - v ^ 2)` with `K = K_α`. -/
theorem pbwDividedElementEv_typeA_one :
    (CartanDatum.typeA 1).IsLongestWord [0] ∧
      Uq.pbwDividedElementEv ℂ (CartanDatum.typeA 1) [0] (fun _ => 1, Pi.single 0 1, fun _ => 1) =
        (1 - (RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ •
          (Uq.F (RatFunc ℂ) (v ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
              Uq.K (RatFunc ℂ) (v ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1)) (single 0 1) *
              (1 - Uq.K (RatFunc ℂ) (v ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1))
                (single 0 1) ^ 2) *
            Uq.E (RatFunc ℂ) (v ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) := by
  refine ⟨CartanDatum.isLongestWord_typeA_one, ?_⟩
  have hQ := pbwDividedElementEv_cartan_unit ℂ (CartanDatum.typeA 1) [0] 0
  rw [pbwDividedElementEv_cartan] at hQ
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [pbwDividedElementEv_singleton, hQ, hd, dividedPower_one, dividedPower_one, pow_one, mul_one,
    mul_smul_comm, smul_mul_assoc]
  rfl

end Elements

end PBWDividedElementSanity

end QuantumGroup
