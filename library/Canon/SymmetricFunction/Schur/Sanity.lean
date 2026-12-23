/-
Tests for Schur functions.
-/
import Canon.SymmetricFunction.Schur
import Canon.Lemmas.ComplementaryLemmas.SchurColumn
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.SymmetricFunction.HomogeneousPolynomials
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Tests for Schur functions

* the complete functions are the variables, with `h₀ = 1` and `h₋₁ = 0`, and in finitely many
  variables they are the complete homogeneous symmetric polynomials of Mathlib;
* the values for the empty diagram, a row, two and three cells in a column and the hook `(2, 1)`;
* the source's quotient of alternants in any finite number of variables, and the vanishing when
  the diagram has more rows than there are variables;
* a column of `k` cells gives the elementary symmetric polynomial `e_k`;
* the polynomials in the complete functions are the limit of the rings of symmetric polynomials, and
  the Schur functions are a basis.
-/

namespace SymmetricFunction.Sanity

open MvPolynomial YoungDiagram

variable {R : Type*} [CommRing R]

/-- A row length is determined by the cells of the row. -/
theorem rowLen_eq {μ : YoungDiagram} {i k : ℕ} (H : ∀ j, (i, j) ∈ μ ↔ j < k) : μ.rowLen i = k :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen, H]

/-- A column length is determined by the cells of the column. -/
theorem colLen_eq {μ : YoungDiagram} {j k : ℕ} (H : ∀ i, (i, j) ∈ μ ↔ i < k) : μ.colLen j = k :=
  eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen, H]

/-- The functions `h_(m+1)` are the variables, `h₀ = 1` and `h_k = 0` for negative `k`. -/
theorem complete_values (m : ℕ) :
    complete R ((m : ℤ) + 1) = X m ∧ complete R 0 = 1 ∧ complete R (-((m : ℤ) + 1)) = 0 := by
  refine ⟨?_, by simp [complete], by rw [complete, if_pos (by omega)]⟩
  rw [complete, if_neg (by omega), if_neg (by omega)]
  congr 1

/-- In finitely many variables `h_k` is the complete homogeneous function, the coefficient of
`Tᵏ` in `∏ (1 - x_a T)⁻¹`, and it vanishes for negative `k`. -/
theorem complete_eq_completeHom {C : Type*} [CommRing C] {N : ℕ} (x : Fin N → C)
    (φ : MvPolynomial ℕ R →+* C) (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom x (m + 1)) (n : ℕ) :
    φ (complete R n) = JacobiTrudi.completeHom x n ∧ φ (complete R (-((n : ℤ) + 1))) = 0 := by
  refine ⟨?_, by rw [(complete_values (R := R) n).2.2, map_zero]⟩
  cases n with
  | zero => simp [complete, JacobiTrudi.completeHom_zero]
  | succ m => rw [Nat.cast_succ, (complete_values (R := R) m).1, hφ]

/-- In the variables of a polynomial ring `h_k` is the complete homogeneous symmetric polynomial of
degree `k` of Mathlib. -/
theorem complete_eq_hsymm {N : ℕ} (φ : MvPolynomial ℕ R →+* MvPolynomial (Fin N) R)
    (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom X (m + 1)) (k : ℕ) :
    φ (complete R k) = hsymm (Fin N) R k :=
  (complete_eq_completeHom X φ hφ k).1.trans (JacobiTrudi.completeHom_X_eq_hsymm R k)

/-- A Schur function may be computed with any number of rows that is large enough. -/
theorem schur_eq_jtDet (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    schur R μ = JacobiTrudi.jtDet (fun k : ℕ => complete R (k : ℤ))
      fun i : Fin N => μ.rowLen i := by
  refine JacobiTrudi.map_schur (RingHom.id _) (by simp [complete]) (fun m => ?_) μ hN
  rw [RingHom.id_apply]
  exact_mod_cast (complete_values (R := R) m).1.symm

/-- The Schur function of the empty diagram is `1`. -/
theorem schur_bot : schur R ⊥ = 1 := by
  rw [schur_eq_jtDet ⊥ (N := 0) (le_of_eq (colLen_eq fun i => by simp))]
  simp [JacobiTrudi.jtDet]

/-- The Schur function of a row of `n + 1` cells is `h_(n+1)`. -/
theorem schur_row (n : ℕ) : schur R (ofRowLens [n + 1] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))) = X n := by
  have hc : (ofRowLens [n + 1] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))).colLen 0 = 1 :=
    colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [n + 1] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))).rowLen 0 = n + 1 :=
    rowLen_eq fun j => by simp [mem_ofRowLens]
  rw [schur_eq_jtDet _ hc.le, JacobiTrudi.jtDet]
  simp [Matrix.det_unique, h0, JacobiTrudi.extend, complete]
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]

/-- Two cells in a column give `h₁² - h₂`, which is `e₂`. -/
theorem schur_column_two : schur R (ofRowLens [1, 1] (by decide)) = X 0 * X 0 - X 1 := by
  have hc : (ofRowLens [1, 1] (by decide)).colLen 0 = 2 := colLen_eq fun i => by rcases i with _ | _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1, 1] (by decide)).rowLen 0 = 1 := rowLen_eq fun j => by simp [mem_ofRowLens]
  have h1 : (ofRowLens [1, 1] (by decide)).rowLen 1 = 1 := rowLen_eq fun j => by simp [mem_ofRowLens]
  rw [schur_eq_jtDet _ hc.le, JacobiTrudi.jtDet, Matrix.det_fin_two]
  simp [h0, h1, JacobiTrudi.extend, complete]

/-- Three cells in a column give `h₁³ - 2 h₁ h₂ + h₃`, which is `e₃`. -/
theorem schur_column_three :
    schur R (ofRowLens [1, 1, 1] (by decide)) = X 0 ^ 3 - 2 * (X 0 * X 1) + X 2 := by
  have hc : (ofRowLens [1, 1, 1] (by decide)).colLen 0 = 3 := colLen_eq fun i => by rcases i with _ | _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1, 1, 1] (by decide)).rowLen 0 = 1 := rowLen_eq fun j => by simp [mem_ofRowLens]
  have h1 : (ofRowLens [1, 1, 1] (by decide)).rowLen 1 = 1 := rowLen_eq fun j => by simp [mem_ofRowLens]
  have h2 : (ofRowLens [1, 1, 1] (by decide)).rowLen 2 = 1 := rowLen_eq fun j => by simp [mem_ofRowLens]
  rw [schur_eq_jtDet _ hc.le, JacobiTrudi.jtDet, Matrix.det_fin_three]
  simp [h0, h1, h2, JacobiTrudi.extend, complete]
  ring

/-- The hook `(2, 1)` gives `h₁ h₂ - h₃`. -/
theorem schur_hook : schur R (ofRowLens [2, 1] (by decide)) = X 1 * X 0 - X 2 := by
  have hc : (ofRowLens [2, 1] (by decide)).colLen 0 = 2 := colLen_eq fun i => by
    rcases i with _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [2, 1] (by decide)).rowLen 0 = 2 := rowLen_eq fun j => by
    rcases j with _ | _ | j <;> simp [mem_ofRowLens]
  have h1 : (ofRowLens [2, 1] (by decide)).rowLen 1 = 1 := rowLen_eq fun j => by
    rcases j with _ | j <;> simp [mem_ofRowLens]
  rw [schur_eq_jtDet _ hc.le, JacobiTrudi.jtDet, Matrix.det_fin_two]
  simp [h0, h1, JacobiTrudi.extend, complete]

/-- The source's definition: in `N` variables, at least as many as the rows, a Schur function
times the alternant of the exponents `N - 1 - i` is the alternant of `μ_i + N - 1 - i`. -/
theorem schur_mul_alternant {C : Type*} [CommRing C] {N : ℕ} (x : Fin N → C)
    (φ : MvPolynomial ℕ R →+* C) (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom x (m + 1))
    (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    φ (schur R μ) * Matrix.det (Matrix.of fun i j : Fin N => x j ^ (N - 1 - (i : ℕ))) =
      Matrix.det (Matrix.of fun i j : Fin N => x j ^ (μ.rowLen i + (N - 1 - (i : ℕ)))) := by
  rw [JacobiTrudi.map_schur φ (JacobiTrudi.completeHom_zero x) hφ μ hN]
  exact JacobiTrudi.jtDet_completeHom_mul_alternant x fun i : Fin N => μ.rowLen i

/-- With fewer variables than rows a Schur function vanishes. -/
theorem schur_eq_zero_of_lt {C : Type*} [CommRing C] {N : ℕ} (x : Fin N → C)
    (φ : MvPolynomial ℕ R →+* C) (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom x (m + 1))
    (μ : YoungDiagram) (hN : N < μ.colLen 0) : φ (schur R μ) = 0 :=
  JacobiTrudi.map_schur_completeHom_eq_zero φ x hφ μ hN

/-- The Schur function of a column of `k` cells is the elementary symmetric polynomial `e_k`. -/
theorem schur_column_eq_esymm {N : ℕ} (φ : MvPolynomial ℕ R →+* MvPolynomial (Fin N) R)
    (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom X (m + 1)) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 = 1) : φ (schur R μ) = esymm (Fin N) R (μ.colLen 0) :=
  ComplementaryLemmas.SchurColumn.map_schur_column φ hφ μ hμ

/-- The polynomials in `h₁, h₂, …` are the symmetric functions: sending `h_k` to the sum of all
monomials of degree `k` is an isomorphism with the limit of the rings of symmetric polynomials. -/
theorem exists_algEquiv_limit : ∃ e : MvPolynomial ℕ R ≃ₐ[R] SymmetricFunctionRing R,
    ∀ k N : ℕ, (e (complete R k)).1 N = hsymm (Fin N) R k := by
  refine ⟨AlgEquiv.ofBijective _ (FurtherTheory.SymmetricLimit.bijective_ofComplete R),
    fun k N => ?_⟩
  rw [AlgEquiv.ofBijective_apply]
  cases k with
  | zero =>
    rw [Nat.cast_zero, (complete_values (R := R) 0).2.1, map_one, hsymm_zero]
    rfl
  | succ k =>
    rw [Nat.cast_succ, (complete_values (R := R) k).1, SymmetricFunctionRing.ofComplete, aeval_X]
    rfl

/-- The Schur functions are a basis of the symmetric functions. -/
theorem schur_linearIndependent_and_span :
    LinearIndependent R (schur R) ∧ Submodule.span R (Set.range (schur R)) = ⊤ :=
  ⟨linearIndependent_schur R, span_range_schur R⟩

/-- The Schur functions of a row and of a column of two cells differ. -/
theorem schur_row_ne_column [Nontrivial R] :
    schur R (ofRowLens [2] (by decide)) ≠ schur R (ofRowLens [1, 1] (by decide)) := by
  intro h
  rw [schur_row 1, schur_column_two] at h
  have := congrArg (eval fun m => if m = 0 then (1 : R) else 0) h
  simp at this

end SymmetricFunction.Sanity
