import Canon.Soergel.DotSlidingRelations
import Canon.Lemmas.Soergel.SymmetricValues.PowerSums
import Canon.Lemmas.Soergel.TwistedRing
import Canon.Soergel.TwistedAction
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Tests for the relations of the twisted dot-sliding algebra

The model of a crossing in two by two matrices satisfies the relations for the transposition and
not for the identity; the relations force `ξ` to be a homotopy, `∑ ξ i` to be the commutator
`[d, u 1]`, and on one strand the two variables to be equal. Two opposite nilpotents with vanishing
higher homotopies fail the relation of `u 2`, so the polynomial coefficients cannot be left out.
With as many higher homotopies as strands these are `u 1, …, u n` and nothing else: an action is
determined by them, and the relation of `u 3` is not among those of two strands. For each of the
relations `d_d`, `ξ_sq`, `ξ_ξ`, `u_zero`, `u_u` and `u_ξ`, and for the commutation of the `x i`
with the `u k`, there are elements that fail it and meet the others, and these are no action.

With degrees: the crossing over the polynomials in one variable and the truncation of the algebra
of one strand spanned by `1, ξ, u 1` are graded actions, and the unit as a variable is none. A dg
module, `Soergel.TwistedAction`, is an action for the bidegrees of the endomorphisms of its
complex. In a rational algebra the base relations are the power sums of degree at most `n`, and
over any coefficient ring they are the symmetric polynomials with those coefficients.

For the twist: the twisted counit is an action for the inverse of its permutation and no other;
actions twist on either side by a permutation of the variables, so that the two presentations of
the twisted algebra agree, and multiply along shared variables. The full twist of two strands and
the braid of two crossings on three strands, whose permutation is a three-cycle, are graded actions
with a nonzero second higher homotopy, which is none for the inverse cycle.
-/

namespace Soergel.DotSlidingRelationsSanity

open Soergel

/-- The values of the polynomials that enter the relations of the model. -/
theorem hTwo_model (l : ℕ) :
    hTwo l (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 = hTwo l 0 (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  (Commute.one_left (0 : Matrix (Fin 2) (Fin 2) ℤ)).geom_sum₂_comm l

/-- The model of a crossing satisfies the relations for the transposition of the two strands,
with all higher homotopies zero. -/
theorem model_isTwistedAction :
    IsTwistedAction (Equiv.swap (0 : Fin 2) 1) (![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      (![!![0, 0; 1, 0], !![0, 0; -1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (fun _ => 0) (fun _ => ⊤) ⊤ := by
  have hx : ∀ i (a : Matrix (Fin 2) (Fin 2) ℤ), Commute ((![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) i) a := by
    intro i a
    fin_cases i
    · exact Commute.one_left a
    · exact Commute.zero_left a
  exact
    { x_x := fun i j => hx i _
      y_y := fun i j => hx i _
      x_y := fun i j => hx i _
      map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
      x_d := fun i => hx i _
      y_d := fun i => hx i _
      x_ξ := fun i j => hx i _
      y_ξ := fun i j => hx i _
      x_u := fun _ _ => Commute.zero_right _
      y_u := fun _ _ => Commute.zero_right _
      u_u := fun _ _ => Commute.zero_right _
      u_ξ := fun _ _ => Commute.zero_left _
      d_d := by decide
      ξ_sq := by decide
      ξ_ξ := by decide
      d_ξ := by decide
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => by
        rw [mul_zero, zero_mul, sub_zero, Fin.sum_univ_two, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        have h : (![!![0, 0; 1, 0], !![0, 0; -1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) 1 =
            -(![!![0, 0; 1, 0], !![0, 0; -1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) 0 := by decide
        rw [h]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hTwo_model, mul_neg, add_neg_cancel] }

/-- The same elements do not satisfy the relations for the identity permutation. -/
theorem model_not_one :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      (![!![0, 0; 1, 0], !![0, 0; -1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (fun _ => 0) (fun _ => ⊤) ⊤ := by
  intro h
  exact absurd (h.d_ξ 0) (by decide)

/-- The sum of the `ξ i` is the commutator of `d` with `u 1`. -/
theorem sum_xi {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x y : ι → A} {d : A}
    {ξ : ι → A} {u : ℕ → A} {deg : ℤ × ℤ → AddSubgroup A} (h : IsTwistedAction σ x y d ξ u deg ⊤) :
    d * u 1 - u 1 * d = ∑ i, ξ i := by
  rw [h.d_u 1 le_top]
  simp [hTwo]

/-- On one strand the two actions of the variable are equal. -/
theorem one_strand {A : Type*} [Ring A] {x y : Fin 1 → A} {d : A} {ξ : Fin 1 → A} {u : ℕ → A}
    {deg : ℤ × ℤ → AddSubgroup A} (h : IsTwistedAction 1 x y d ξ u deg ⊤) : x 0 = y 0 := by
  have h1 : ξ 0 = d * u 1 - u 1 * d := by rw [sum_xi h, Fin.sum_univ_one]
  have h2 := h.d_ξ 0
  rw [h1, Equiv.Perm.one_apply] at h2
  have h3 : d * (d * u 1 - u 1 * d) + (d * u 1 - u 1 * d) * d =
      d * d * u 1 - u 1 * (d * d) := by noncomm_ring
  rw [h3, h.d_d, zero_mul, mul_zero, sub_zero] at h2
  exact sub_eq_zero.mp h2.symm

open DualNumber in
/-- With `d = 0`, `x = y = (1, 0)` and `ξ = (ε, -ε)` the relations fail at `u 2`, though the sum
of the `ξ i` vanishes. -/
theorem not_isTwistedAction_eps :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (![1, 0] : Fin 2 → DualNumber ℤ) ![1, 0] 0
      ![ε, -ε] (fun _ => 0) (fun _ => ⊤) ⊤ := by
  intro h
  have h2 := congrArg TrivSqZeroExt.snd (h.d_u 2 le_top)
  simp [hTwo, Fin.sum_univ_two, Finset.sum_range_succ] at h2

/-- With as many higher homotopies as strands, `u 1, …, u n` are all the data: two families that
agree there are equal. -/
theorem eq_of_range {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x y : ι → A} {d : A}
    {ξ : ι → A} {u u' : ℕ → A} {deg : ℤ × ℤ → AddSubgroup A} (h : IsTwistedAction σ x y d ξ u deg (Fintype.card ι))
    (h' : IsTwistedAction σ x y d ξ u' deg (Fintype.card ι))
    (huu : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → u k = u' k) : u = u' := by
  funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [h.u_zero, h'.u_zero]
  rcases le_or_gt k (Fintype.card ι) with hle | hlt
  · exact huu k hk hle
  · rw [h.u_eq_zero k (Nat.cast_lt.mpr hlt), h'.u_eq_zero k (Nat.cast_lt.mpr hlt)]

open DualNumber in
/-- Modulo two, `x = y = (1, 0)` and `ξ = (ε, ε)` satisfy the relations of two strands, which are
those of `u 1` and `u 2`, and would fail that of a third higher homotopy. -/
theorem eps_two_strands :
    IsTwistedAction (1 : Equiv.Perm (Fin 2)) (![1, 0] : Fin 2 → DualNumber (ZMod 2)) ![1, 0] 0
        ![ε, ε] (fun _ => 0) (fun _ => ⊤) 2 ∧
      ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (![1, 0] : Fin 2 → DualNumber (ZMod 2)) ![1, 0] 0
        ![ε, ε] (fun _ => 0) (fun _ => ⊤) ⊤ := by
  refine ⟨
    { x_x := fun _ _ => Commute.all _ _
      y_y := fun _ _ => Commute.all _ _
      x_y := fun _ _ => Commute.all _ _
      map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
      x_d := fun _ => Commute.all _ _
      y_d := fun _ => Commute.all _ _
      x_ξ := fun _ _ => Commute.all _ _
      y_ξ := fun _ _ => Commute.all _ _
      x_u := fun _ _ => Commute.all _ _
      y_u := fun _ _ => Commute.all _ _
      u_u := fun _ _ => Commute.all _ _
      u_ξ := fun _ _ => Commute.all _ _
      d_d := mul_zero 0
      ξ_sq := fun i => by fin_cases i <;> simp [eps_mul_eps]
      ξ_ξ := fun i j => by fin_cases i <;> fin_cases j <;> simp [eps_mul_eps]
      d_ξ := fun i => by simp
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l hl => ?_ }, fun h => ?_⟩
  · have hl' : l ≤ 2 := by exact_mod_cast hl
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals
      refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [hTwo, Fin.sum_univ_two, Finset.sum_range_succ, h2]
  · have h3 := congrArg TrivSqZeroExt.snd (h.d_u 3 le_top)
    simp [hTwo, Fin.sum_univ_two, Finset.sum_range_succ] at h3
    revert h3
    decide

/-- The sums of the two families of variables agree whatever the bound, as they do in the ring
`B` over which the algebra is built. -/
theorem sum_variables {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x y : ι → A} {d : A}
    {ξ : ι → A} {u : ℕ → A} {deg : ℤ × ℤ → AddSubgroup A} (h : IsTwistedAction σ x y d ξ u
      deg 0) : ∑ i, x i = ∑ i, y i := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_X h.x_x
  obtain ⟨ψ, hψ⟩ := exists_ringHom_X h.y_y
  simpa [MvPolynomial.psum, hφ, hψ] using
    h.map_symmetric φ ψ hφ hψ _ (MvPolynomial.psum_isSymmetric ι ℤ 1)

/-- The products of the two families of two variables agree, as they do in `B`. -/
theorem prod_variables {A : Type*} [Ring A] {σ : Equiv.Perm (Fin 2)} {x y : Fin 2 → A} {d : A}
    {ξ : Fin 2 → A} {u : ℕ → A} {N : ℕ∞} {deg : ℤ × ℤ → AddSubgroup A} (h : IsTwistedAction σ x y d ξ u deg N) :
    x 0 * x 1 = y 0 * y 1 := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_X h.x_x
  obtain ⟨ψ, hψ⟩ := exists_ringHom_X h.y_y
  have hs : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).IsSymmetric := fun e => by
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
    rcases show (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) by
      have h := e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      revert h
      generalize e 0 = a, e 1 = b
      decide +revert with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    exact mul_comm _ _
  simpa [hφ, hψ] using h.map_symmetric φ ψ hφ hψ _ hs

/-- Modulo two the power sums do not present the symmetric polynomials: on two strands the
actions `1` and `0` of all the variables have the same power sums and both the relations of
`u 1` and `u 2`, but their products differ, so they are no module over the algebra. -/
theorem not_isTwistedAction_char_two :
    (∀ k : ℕ, ∑ _i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ k =
        ∑ _i : Fin 2, (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ k) ∧
      ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (fun _ => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
        (fun _ => 0) !![0, 1; 0, 0] (fun _ => !![0, 0; 1, 0]) (fun _ => 0) (fun _ => ⊤) 2 := by
  refine ⟨fun k => ?_, fun h => absurd (prod_variables h) (by decide)⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  cases k with
  | zero => rfl
  | succ k => rw [one_pow, zero_pow k.succ_ne_zero, add_zero]; decide

/-- With no higher homotopy a dot-sliding homotopy alone does not make an action: on one strand
`d = E₁₂` and `ξ = E₂₁` have commutator `1`, but `1` and `0` cannot be the two actions. -/
theorem not_isTwistedAction_one_zero :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 1)) (![1] : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ) ![0]
      !![0, 1; 0, 0] ![!![0, 0; 1, 0]] (fun _ => 0) (fun _ => ⊤) 0 := fun h =>
  absurd (sum_variables h) (by decide)

/-- The elementary integer matrix of size three with entry `1` at `(a, b)`. -/
abbrev E (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single a b 1

/-- The differential of a module must square to zero: without strands, `2` in `ℤ / 5` is none. -/
theorem not_isTwistedAction_differential :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 0)) Fin.elim0 Fin.elim0 (2 : ZMod 5) Fin.elim0 0
      (fun _ => ⊤) ⊤ :=
  fun h => absurd h.d_d (by decide)

/-- The homotopies are exterior generators: with both actions `5` in `ℤ / 8` the
element `2` is none. -/
theorem not_isTwistedAction_exterior_square :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 1)) ![(5 : ZMod 8)] ![5] 0 ![2] 0 (fun _ => ⊤) 0 :=
  fun h => absurd (h.ξ_sq 0) (by decide)

open DualNumber in
/-- Two commuting elements `ε`, `ε'` with square zero and `2 ε ε' ≠ 0` do not anticommute. -/
theorem not_isTwistedAction_exterior_product :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (0 : Fin 2 → DualNumber (DualNumber ℤ)) 0 0
      ![ε, TrivSqZeroExt.inl ε] 0 (fun _ => ⊤) 0 := fun h => by
  have h' := congrArg (fun t => TrivSqZeroExt.snd (TrivSqZeroExt.snd t)) (h.ξ_ξ 0 1)
  simp at h'

/-- The higher homotopies are polynomial generators: `E₀₁` and `E₁₂` do not commute. -/
theorem not_isTwistedAction_polynomial :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 0)) Fin.elim0 Fin.elim0 0 Fin.elim0
      (Function.update (Function.update 0 1 (E 0 1)) 2 (E 1 2)) (fun _ => ⊤) 2 :=
  fun h => absurd (h.u_u 1 2).eq (by decide)

/-- With the opposite homotopies `E₀₁` and `-E₀₁` on two strands, `E₁₂` is no `u 1`. -/
theorem not_isTwistedAction_mixed :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (0 : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ) 0 0
      ![E 0 1, -E 0 1] (Function.update 0 1 (E 1 2)) (fun _ => ⊤) 1 :=
  fun h => absurd (h.u_ξ 1 0).eq (by decide)

/-- The higher homotopies are linear over the variables: `E₁₂` does not commute with `E₁₁`. -/
theorem not_isTwistedAction_linear :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 1)) ![E 1 1] ![E 1 1] 0 0
      (Function.update 0 1 (E 1 2)) (fun _ => ⊤) 1 :=
  fun h => absurd (h.x_u 0 1).eq (by decide)

/-- The differential is linear over the variables: `E₁₂` does not commute with `E₁₁`. -/
theorem not_isTwistedAction_linear_differential :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 1)) ![E 1 1] ![E 1 1] (E 1 2) 0 0 (fun _ => ⊤) 1 :=
  fun h => absurd (h.x_d 0).eq (by decide)

/-- The dot-sliding homotopies are linear over the variables: the opposite homotopies `E₁₂` and
`-E₁₂` on two strands do not commute with `E₁₁`. -/
theorem not_isTwistedAction_linear_homotopy :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2)) (fun _ => E 1 1) (fun _ => E 1 1) 0
      ![E 1 2, -E 1 2] 0 (fun _ => ⊤) ⊤ :=
  fun h => absurd (h.x_ξ 0 0).eq (by decide)

/-- There is no higher homotopy of index zero. -/
theorem not_isTwistedAction_zeroth :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 0)) Fin.elim0 Fin.elim0 (0 : ℤ) Fin.elim0
      (fun k => if k = 0 then 1 else 0) (fun _ => ⊤) 0 := fun h =>
  absurd h.u_zero (by decide)

/-- The subgroup of matrices whose entry `(i, j)` has degree `p + w j - w i`, for coefficients
graded by `c` and basis vectors of bidegrees `w`. -/
def matrixDeg {n : ℕ} {R : Type*} [Ring R] (w : Fin n → ℤ × ℤ) (c : ℤ × ℤ → AddSubgroup R)
    (p : ℤ × ℤ) : AddSubgroup (Matrix (Fin n) (Fin n) R) where
  carrier := {m | ∀ i j, m i j ∈ c (p + w j - w i)}
  add_mem' ha hb i j := (c _).add_mem (ha i j) (hb i j)
  zero_mem' _ _ := (c _).zero_mem
  neg_mem' ha i j := (c _).neg_mem (ha i j)

/-- The polynomials in one variable of bidegree `p`, the variable having bidegree `(2, 0)`. -/
noncomputable def polyDeg (p : ℤ × ℤ) : AddSubgroup (Polynomial ℤ) where
  carrier := {f | ∀ k : ℕ, f.coeff k ≠ 0 → p = (2 * (k : ℤ), 0)}
  add_mem' {f g} hf hg k hk := by
    by_contra h
    exact hk (by simp [not_not.mp fun h' => h (hf k h'), not_not.mp fun h' => h (hg k h')])
  zero_mem' k hk := absurd (Polynomial.coeff_zero k) hk
  neg_mem' hf k hk := hf k (by simpa using hk)

/-- The bidegrees of a crossing model: the basis vectors lie in `(0, 0)` and `(2, 1)`. -/
noncomputable def crossingDeg : ℤ × ℤ → AddSubgroup (Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :=
  matrixDeg ![(0, 0), (2, 1)] polyDeg

open Polynomial in
/-- A graded crossing: over `ℤ[X]`, with `x = y = (X, 0)`, the differential is `X` times the map
from degree `(2, 1)` to degree `(0, 0)` and the homotopies are the maps back with opposite
signs. -/
theorem crossing_isTwistedAction :
    IsTwistedAction (Equiv.swap (0 : Fin 2) 1)
      (![Matrix.scalar (Fin 2) X, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
      ![Matrix.scalar (Fin 2) X, 0] !![0, X; 0, 0] ![!![0, 0; 1, 0], !![0, 0; -1, 0]]
      (fun _ => 0) crossingDeg ⊤ := by
  have hx : ∀ i (a : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)),
      Commute ((![Matrix.scalar (Fin 2) X, 0] : Fin 2 → _) i) a := by
    intro i a
    fin_cases i
    · exact Matrix.scalar_commute _ (fun r => Commute.all _ r) _
    · exact Commute.zero_left a
  have hX : ∀ k : ℕ, (X : Polynomial ℤ).coeff k ≠ 0 → k = 1 := fun k hk => by
    by_contra h
    exact hk (Polynomial.coeff_X_of_ne_one h)
  have h1 : ∀ k : ℕ, (1 : Polynomial ℤ).coeff k ≠ 0 → k = 0 := fun k hk => by
    by_contra h
    exact hk (by simp [Polynomial.coeff_one, h])
  have hd : ∀ (k : ℕ), (fun k => hTwo k ((![Matrix.scalar (Fin 2) X, 0] : Fin 2 →
        Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) 0) 0) k =
      hTwo k 0 (![Matrix.scalar (Fin 2) X, 0] 0) := fun k => hTwo_comm (Commute.zero_right _) k
  exact
    { x_x := fun i j => hx i _
      y_y := fun i j => hx i _
      x_y := fun i j => hx i _
      map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
      x_d := fun i => hx i _
      y_d := fun i => hx i _
      x_ξ := fun i j => hx i _
      y_ξ := fun i j => hx i _
      x_u := fun _ _ => Commute.zero_right _
      y_u := fun _ _ => Commute.zero_right _
      u_u := fun _ _ => Commute.zero_right _
      u_ξ := fun _ _ => Commute.zero_left _
      d_d := by ext a b; fin_cases a <;> fin_cases b <;> simp
      ξ_sq := fun i => by
        fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
      ξ_ξ := fun i j => by
        fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
      d_ξ := fun i => by
        fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun i a b => by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> intro k hk <;> simp at hk ⊢ <;>
          have := hX k hk <;> simp [this, Prod.zero_eq_mk]
      y_deg := fun i a b => by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> intro k hk <;> simp at hk ⊢ <;>
          have := hX k hk <;> simp [this, Prod.zero_eq_mk]
      d_deg := fun a b => by
        fin_cases a <;> fin_cases b <;> intro k hk <;> simp at hk ⊢ <;>
          have := hX k hk <;> simp [this, Prod.zero_eq_mk]
      ξ_deg := fun i a b => by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> intro k hk <;> simp at hk ⊢ <;>
          have := h1 k hk <;> simp [this, Prod.zero_eq_mk]
      u_deg := fun _ => zero_mem _
      d_u := fun l _ => by
        rw [mul_zero, zero_mul, sub_zero, Fin.sum_univ_two, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        have := hd l
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
        rw [this, show (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) =
          -!![0, 0; 1, 0] by simp, mul_neg, add_neg_cancel] }

/-- A variable has degree `(2, 0)`, so the unit is no variable of a graded crossing. -/
theorem not_isTwistedAction_unit_variable :
    ¬ IsTwistedAction (Equiv.swap (0 : Fin 2) 1)
      (![1, 0] : Fin 2 → Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![1, 0] !![0, 1; 0, 0]
      ![!![0, 0; 1, 0], !![0, 0; -1, 0]] (fun _ => 0) crossingDeg ⊤ := fun h => by
  have := h.x_deg 0 0 0 0 (by simp)
  simp at this

/-- The bidegrees of the basis `1, ξ, u 1` of the truncated algebra of one strand, over the
integers in degree zero. -/
def truncationDeg : ℤ × ℤ → AddSubgroup (Matrix (Fin 3) (Fin 3) ℤ) :=
  matrixDeg ![(0, 0), (2, 1), (2, 2)] fun p => if p = (0, 0) then ⊤ else ⊥

/-- The differential lowers the homological degree by one: on the same basis the map from `ξ` to
`u 1` raises it, and is no differential of a graded action. -/
theorem not_isTwistedAction_raising_differential :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 0)) Fin.elim0 Fin.elim0 (E 2 1) Fin.elim0 0
      truncationDeg ⊤ := fun h => by
  have := h.d_deg 2 1
  simp [E, Prod.ext_iff] at this

/-- The algebra of one strand modulo its variables, `ξ u 1` and `(u 1) ^ 2` is a graded action on
`1, ξ, u 1`, with `d u 1 = ξ` and the range of higher homotopies of `A_w`. -/
theorem truncation_isTwistedAction :
    IsTwistedAction (1 : Equiv.Perm (Fin 1)) (0 : Fin 1 → Matrix (Fin 3) (Fin 3) ℤ) 0
      (Matrix.single 1 2 1) ![Matrix.single 1 0 1]
      (Function.update 0 1 (Matrix.single 2 0 1)) truncationDeg where
  x_x _ _ := Commute.zero_left _
  y_y _ _ := Commute.zero_left _
  x_y _ _ := Commute.zero_left _
  map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
  x_d _ := Commute.zero_left _
  y_d _ := Commute.zero_left _
  x_ξ _ _ := Commute.zero_left _
  y_ξ _ _ := Commute.zero_left _
  x_u _ _ := Commute.zero_left _
  y_u _ _ := Commute.zero_left _
  u_u k l := by
    rcases eq_or_ne k 1 with rfl | hk <;> rcases eq_or_ne l 1 with rfl | hl <;>
      simp [Function.update_of_ne, *]
  u_ξ k i := by
    rcases eq_or_ne k 1 with rfl | hk
    · fin_cases i; rw [Function.update_self]; change _ * _ = _ * _; decide
    · simp [Function.update_of_ne, hk]
  d_d := by decide
  ξ_sq := by decide
  ξ_ξ := by decide
  d_ξ := by decide
  u_zero := rfl
  u_eq_zero k hk := by
    have hk' : 1 < k := by simpa using hk
    rw [Function.update_of_ne (by omega)]
    rfl
  x_deg _ := zero_mem _
  y_deg _ := zero_mem _
  d_deg a b := by fin_cases a <;> fin_cases b <;> simp [Prod.zero_eq_mk]
  ξ_deg i a b := by fin_cases i; fin_cases a <;> fin_cases b <;> simp [Prod.zero_eq_mk]
  u_deg k := by
    rcases eq_or_ne k 1 with rfl | hk
    · intro a b; rw [Function.update_self]; fin_cases a <;> fin_cases b <;> simp [Prod.zero_eq_mk]
    · rw [Function.update_of_ne hk]; exact zero_mem _
  d_u k hk := by
    have hk' : k ≤ 1 := by simpa using hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp [hTwo]
    · rw [Function.update_self]; simp [hTwo]

/-- The endomorphisms of bidegree `p` of a complex of bimodules, whose differential raises the
homological degree. -/
def bimoduleDeg {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (p : ℤ × ℤ) :
    AddSubgroup (Module.End k M.carrier) where
  carrier := {f | M.HasBidegree f p.1 (-p.2)}
  add_mem' hf hg := hf.add hg
  zero_mem' := BimoduleComplex.hasBidegree_zero
  neg_mem' {f} hf := by simpa using hf.zsmul (-1)

/-- A dg module over `A_w` on a complex of graded bimodules is the same as an action of `n`
higher homotopies in the bigraded ring of its endomorphisms. -/
theorem twistedAction_iff {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)
    (σ : Equiv.Perm (Fin n)) (ξ : Fin n → Module.End k M.carrier)
    (u : ℕ → Module.End k M.carrier) :
    (∃ T : TwistedAction M σ n, T.ξ = ξ ∧ T.u = u) ↔
      IsTwistedAction σ M.xl M.xr M.d ξ u (bimoduleDeg M) := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    exact { T.isTwistedAction with
      x_deg := fun i => by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_xl (M := M) i
      y_deg := fun i => by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_xr (M := M) i
      d_deg := by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_d (M := M)
      ξ_deg := fun i => by simpa [bimoduleDeg] using T.hasBidegree_ξ i
      u_deg := fun l => by simpa [bimoduleDeg] using T.hasBidegree_u l
      u_eq_zero := by simpa using T.isTwistedAction.u_eq_zero
      d_u := by simpa using T.isTwistedAction.d_u }
  · intro h
    exact ⟨⟨ξ, u, { h with
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      u_eq_zero := by simpa using h.u_eq_zero
      d_u := by simpa using h.d_u },
      fun i => by simpa [bimoduleDeg] using h.ξ_deg i,
      fun l => by simpa [bimoduleDeg] using h.u_deg l⟩, rfl, rfl⟩

/-- Over the rationals the relations of the base ring are those of the source's presentation,
the power sums of degree at most the number of variables. -/
theorem map_symmetric_iff_psum {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℚ A] {x y : ι → A}
    (hx : ∀ i j, Commute (x i) (x j)) (hy : ∀ i j, Commute (y i) (y j)) :
    (∀ φ ψ : MvPolynomial ι ℤ →+* A, (∀ i, φ (.X i) = x i) → (∀ i, ψ (.X i) = y i) →
      ∀ p : MvPolynomial ι ℤ, p.IsSymmetric → φ p = ψ p) ↔
    ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ∑ i, x i ^ k = ∑ i, y i ^ k := by
  refine ⟨fun h k _ _ => ?_, fun h φ ψ hφ hψ => map_symmetric_of_psum h φ ψ hφ hψ⟩
  obtain ⟨φ, hφ⟩ := exists_ringHom_X hx
  obtain ⟨ψ, hψ⟩ := exists_ringHom_X hy
  simpa [MvPolynomial.psum, hφ, hψ] using
    h φ ψ hφ hψ _ (MvPolynomial.psum_isSymmetric ι ℤ k)

/-- In an algebra over any coefficient ring the integral relations of the base ring are those of
all symmetric polynomials with coefficients in that ring: the two actions factor through `B` over
it. So `A` need only be a ring, and an action in an algebra over `ℂ` is one of `B` over `ℂ`. -/
theorem map_symmetric_iff_coefficients {k ι A : Type*} [CommRing k] [Fintype ι] [Ring A]
    [Algebra k A] (Φ Ψ : MvPolynomial ι k →ₐ[k] A) :
    (∀ φ ψ : MvPolynomial ι ℤ →+* A, (∀ i, φ (.X i) = Φ (.X i)) →
      (∀ i, ψ (.X i) = Ψ (.X i)) → ∀ p : MvPolynomial ι ℤ, p.IsSymmetric → φ p = ψ p) ↔
    ∀ p : MvPolynomial ι k, p.IsSymmetric → Φ p = Ψ p := by
  classical
  constructor
  · intro h p hp
    obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := ι) (R := k)
      (n := Fintype.card ι) le_rfl ⟨p, hp⟩
    have hq' := congrArg Subtype.val hq
    rw [MvPolynomial.esymmAlgHom_apply] at hq'
    subst hq'
    let e : MvPolynomial (Fin (Fintype.card ι)) k →ₐ[k] MvPolynomial ι k :=
      MvPolynomial.aeval fun i => MvPolynomial.esymm ι k (i + 1)
    suffices h' : Φ.comp e = Ψ.comp e from DFunLike.congr_fun h' q
    refine MvPolynomial.algHom_ext fun i => ?_
    simpa [e, MvPolynomial.map_esymm] using
      h (Φ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)))
        (Ψ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k))) (fun _ => by simp)
        (fun _ => by simp) _ (MvPolynomial.esymm_isSymmetric ι ℤ (i + 1))
  · intro h φ ψ hφ hψ p hp
    have e1 : φ = Φ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) :=
      MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by simp [hφ]
    have e2 : ψ = Ψ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) :=
      MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by simp [hψ]
    rw [e1, e2]
    exact h _ (hp.map _)

section Twists

variable {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x y : ι → A} {d : A} {ξ : ι → A}
  {u : ℕ → A} {deg : ℤ × ℤ → AddSubgroup A} {N : ℕ∞}

/-- The twisted counit of a permutation `v`, with the `i`th right variable acting as the left one
numbered `v i` and all homotopies zero, is an action for `v⁻¹`; for distinct variables it is one
for no other permutation. -/
theorem counit_iff {R : Type*} [CommRing R] {a : ι → R} (ha : Function.Injective a)
    (v : Equiv.Perm ι) :
    IsTwistedAction σ a (fun i => a (v i)) 0 0 0 (fun _ => ⊤) N ↔ σ = v⁻¹ := by
  constructor
  · intro h
    ext i
    have h1 := h.d_ξ i
    simp only [Pi.zero_apply, mul_zero, add_zero] at h1
    exact v.injective (by simpa using (ha (sub_eq_zero.mp h1.symm)).symm)
  · rintro rfl
    exact
      { x_x := fun _ _ => Commute.all _ _
        y_y := fun _ _ => Commute.all _ _
        x_y := fun _ _ => Commute.all _ _
        map_symmetric := map_symmetric_of_perm v fun _ => rfl
        x_d := fun _ => Commute.all _ _
        y_d := fun _ => Commute.all _ _
        x_ξ := fun _ _ => Commute.all _ _
        y_ξ := fun _ _ => Commute.all _ _
        x_u := fun _ _ => Commute.all _ _
        y_u := fun _ _ => Commute.all _ _
        u_u := fun _ _ => Commute.all _ _
        u_ξ := fun _ _ => Commute.all _ _
        d_d := mul_zero 0
        ξ_sq := fun _ => mul_zero _
        ξ_ξ := fun _ _ => by simp
        d_ξ := fun _ => by simp
        u_zero := rfl
        u_eq_zero := fun _ _ => rfl
        x_deg := fun _ => trivial
        y_deg := fun _ => trivial
        d_deg := trivial
        ξ_deg := fun _ => trivial
        u_deg := fun _ => trivial
        d_u := fun _ _ => by simp }

/-- Tensoring on the right with the twisted counit permutes the right variables and composes the
twist with the same permutation. -/
theorem twist_right (h : IsTwistedAction σ x y d ξ u deg N) (π : Equiv.Perm ι) :
    IsTwistedAction (π * σ) x (fun i => y (π⁻¹ i)) d ξ u deg N where
  x_x := h.x_x
  y_y i j := h.y_y _ _
  x_y i j := h.x_y _ _
  map_symmetric φ ψ hφ hψ p hp := by
    obtain ⟨μ, hμ⟩ := exists_ringHom_X h.y_y
    exact (h.map_symmetric φ μ hφ hμ p hp).trans
      (map_symmetric_of_perm π⁻¹ (fun _ => rfl) μ ψ hμ hψ p hp)
  x_d := h.x_d
  y_d i := h.y_d _
  x_ξ := h.x_ξ
  y_ξ i j := h.y_ξ _ j
  x_u := h.x_u
  y_u i k := h.y_u _ k
  u_u := h.u_u
  u_ξ := h.u_ξ
  d_d := h.d_d
  ξ_sq := h.ξ_sq
  ξ_ξ := h.ξ_ξ
  d_ξ i := by simpa using h.d_ξ i
  u_zero := h.u_zero
  u_eq_zero := h.u_eq_zero
  x_deg := h.x_deg
  y_deg i := h.y_deg _
  d_deg := h.d_deg
  ξ_deg := h.ξ_deg
  u_deg := h.u_deg
  d_u k hk := by simpa using h.d_u k hk

/-- Tensoring on the left with the twisted counit permutes the left variables and the homotopies
with them, and composes the twist on the other side. -/
theorem twist_left (h : IsTwistedAction σ x y d ξ u deg N) (π : Equiv.Perm ι) :
    IsTwistedAction (σ * π) (fun i => x (π i)) y d (fun i => ξ (π i)) u deg N where
  x_x i j := h.x_x _ _
  y_y := h.y_y
  x_y i j := h.x_y _ _
  map_symmetric φ ψ hφ hψ p hp := by
    obtain ⟨μ, hμ⟩ := exists_ringHom_X h.x_x
    exact (map_symmetric_of_perm π (fun _ => rfl) μ φ hμ hφ p hp).symm.trans
      (h.map_symmetric μ ψ hμ hψ p hp)
  x_d i := h.x_d _
  y_d := h.y_d
  x_ξ i j := h.x_ξ _ _
  y_ξ i j := h.y_ξ i _
  x_u i k := h.x_u _ k
  y_u := h.y_u
  u_u := h.u_u
  u_ξ k i := h.u_ξ k _
  d_d := h.d_d
  ξ_sq i := h.ξ_sq _
  ξ_ξ i j := h.ξ_ξ _ _
  d_ξ i := h.d_ξ _
  u_zero := h.u_zero
  u_eq_zero := h.u_eq_zero
  x_deg i := h.x_deg _
  y_deg := h.y_deg
  d_deg := h.d_deg
  ξ_deg i := h.ξ_deg _
  u_deg := h.u_deg
  d_u k hk := by
    rw [h.d_u k hk]
    exact (Equiv.sum_comp π fun j => hTwo k (x j) (y (σ j)) * ξ j).symm

/-- The two presentations of the algebra twisted by a permutation `w` agree: numbered by the left
variable or, after the substitution of `w i` for `i`, by the right variable, the homotopies satisfy
the relations `d ξ i = x (w i) - y i` and those of the `u k` with these arguments. -/
theorem twist_other_side {w : Equiv.Perm ι} (h : IsTwistedAction w⁻¹ x y d ξ u deg N) :
    (∀ i, d * ξ (w i) + ξ (w i) * d = x (w i) - y i) ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ N →
        d * u k - u k * d = ∑ i, hTwo k (x (w i)) (y i) * ξ (w i) := by
  have h' := twist_left h w
  rw [inv_mul_cancel] at h'
  exact ⟨fun i => by simpa using h'.d_ξ i, fun k hk => by simpa using h'.d_u k hk⟩

/-- Reading an action from the right to the left inverts the permutation. -/
theorem twist_opposite (h : IsTwistedAction σ x y d ξ u deg N) :
    IsTwistedAction σ⁻¹ y x d (fun i => -ξ (σ⁻¹ i)) (fun k => -u k) deg N where
  x_x := h.y_y
  y_y := h.x_x
  x_y i j := (h.x_y j i).symm
  map_symmetric φ ψ hφ hψ p hp := (h.map_symmetric ψ φ hψ hφ p hp).symm
  x_d := h.y_d
  y_d := h.x_d
  x_ξ i j := (h.y_ξ i _).neg_right
  y_ξ i j := (h.x_ξ i _).neg_right
  x_u i k := (h.y_u i k).neg_right
  y_u i k := (h.x_u i k).neg_right
  u_u k l := ((h.u_u k l).neg_left).neg_right
  u_ξ k i := ((h.u_ξ k _).neg_left).neg_right
  d_d := h.d_d
  ξ_sq i := by simpa using h.ξ_sq (σ⁻¹ i)
  ξ_ξ i j := by simpa using h.ξ_ξ (σ⁻¹ i) (σ⁻¹ j)
  d_ξ i := by
    have h1 : d * ξ (σ⁻¹ i) + ξ (σ⁻¹ i) * d = x (σ⁻¹ i) - y i := by simpa using h.d_ξ (σ⁻¹ i)
    rw [mul_neg, neg_mul, ← neg_add, h1, neg_sub]
  u_zero := by simp [h.u_zero]
  u_eq_zero k hk := by simp [h.u_eq_zero k hk]
  x_deg := h.y_deg
  y_deg := h.x_deg
  d_deg := h.d_deg
  ξ_deg i := neg_mem (h.ξ_deg _)
  u_deg k := neg_mem (h.u_deg k)
  d_u k hk := by
    rw [mul_neg, neg_mul, ← neg_sub', h.d_u k hk, ← Finset.sum_neg_distrib,
      ← Equiv.sum_comp σ⁻¹ fun i => -(hTwo k (x i) (y (σ i)) * ξ i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_neg, hTwo_comm (h.x_y _ _).symm k]
      simp

/-- The right sides of the relations of the higher homotopies are cycles, by the base relations:
so the twist in them is the one of the dot-sliding homotopies. -/
theorem higher_relation_closed (h : IsTwistedAction σ x y d ξ u deg N) (k : ℕ) :
    d * (∑ i, hTwo k (x i) (y (σ i)) * ξ i) + (∑ i, hTwo k (x i) (y (σ i)) * ξ i) * d = 0 := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_X h.x_x
  obtain ⟨ψ, hψ⟩ := exists_ringHom_X h.y_y
  have hs : ∑ i, x i ^ k = ∑ i, y (σ i) ^ k := by
    rw [Equiv.sum_comp σ fun i => y i ^ k]
    simpa [MvPolynomial.psum, hφ, hψ] using
      h.map_symmetric φ ψ hφ hψ _ (MvPolynomial.psum_isSymmetric ι ℤ k)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    ((Finset.sum_sub_distrib _ _).trans (sub_eq_zero.mpr hs))
  rw [← mul_assoc, (commute_hTwo (h.x_d i).symm (h.y_d (σ i)).symm k).eq, mul_assoc, mul_assoc,
    ← mul_add, h.d_ξ, hTwo_mul_sub (h.x_y i (σ i))]

/-- Two actions with a common middle family that commute in the graded sense combine, as in a
tensor product over the variables, into one for the composite of the twists in that order, with
the higher homotopies of the coproduct. -/
theorem tensor_property {τ : Equiv.Perm ι} {z : ι → A} {d' : A} {η : ι → A} {v : ℕ → A}
    (h : IsTwistedAction σ x y d ξ u (fun _ => ⊤) N)
    (h' : IsTwistedAction τ y z d' η v (fun _ => ⊤) N)
    (hxz : ∀ i j, Commute (x i) (z j)) (hxd : ∀ i, Commute (x i) d')
    (hzd : ∀ i, Commute (z i) d) (hxη : ∀ i j, Commute (x i) (η j))
    (hzξ : ∀ i j, Commute (z i) (ξ j)) (hxv : ∀ i k, Commute (x i) (v k))
    (hzu : ∀ i k, Commute (z i) (u k)) (huv : ∀ k l, Commute (u k) (v l))
    (hdv : ∀ k, Commute d (v k)) (hud : ∀ k, Commute (u k) d')
    (hξv : ∀ i k, Commute (ξ i) (v k)) (huη : ∀ k i, Commute (u k) (η i))
    (hdd : d * d' = -(d' * d)) (hdη : ∀ j, d * η j = -(η j * d))
    (hξd : ∀ i, ξ i * d' = -(d' * ξ i)) (hξη : ∀ i j, ξ i * η j = -(η j * ξ i)) :
    IsTwistedAction (τ * σ) x z (d + d') (fun i => ξ i + η (σ i))
      (fun k => if (k : ℕ∞) ≤ N then u k + v k +
        ∑ i, hThree k (x i) (y (σ i)) (z (τ (σ i))) * (ξ i * η (σ i)) else 0) (fun _ => ⊤) N :=
  h.mul h' hxz hxd hzd hxη hzξ hxv hzu huv hdv hud hξv huη hdd hdη hξd hξη

end Twists

section Squares

variable {R : Type*} [CommRing R]

/-- The differential of the tensor product of two crossings: a square with sides `a` and `b`. -/
def squareD (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, b, a, 0; 0, 0, 0, a; 0, 0, 0, -b; 0, 0, 0, 0]

/-- The map back along the first factor of a square. -/
def squareA : Matrix (Fin 4) (Fin 4) R := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The map back along the second factor of a square, with the sign of the first. -/
def squareB : Matrix (Fin 4) (Fin 4) R := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0]

/-- The composite of the two maps back of a square. -/
def squareU : Matrix (Fin 4) (Fin 4) R := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

/-- The permutation of the product of the two generators on three strands, the three-cycle
`0 ↦ 2 ↦ 1 ↦ 0`. -/
abbrev threeCycle : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- The three-cycle is not its own inverse. -/
theorem threeCycle_ne_inv : threeCycle ≠ threeCycle⁻¹ := by decide

theorem scalar_commute' (r : R) (m : Matrix (Fin 4) (Fin 4) R) :
    Commute (Matrix.scalar (Fin 4) r) m :=
  Matrix.scalar_commute _ (fun s => Commute.all _ s) _

theorem scalar_mul' (r : R) (m : Matrix (Fin 4) (Fin 4) R) :
    Matrix.scalar (Fin 4) r * m = r • m :=
  (Matrix.smul_eq_diagonal_mul m r).symm

/-- The products of the maps of a square: the maps back are exterior with product `U`, and the
commutators with the differential are the two sides. -/
theorem square_rules (a b : R) :
    squareD a b * squareD a b = 0 ∧ squareA * squareA = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareB * squareB = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareA * squareB = (squareU : Matrix (Fin 4) (Fin 4) R) ∧
      squareB * squareA = -(squareU : Matrix (Fin 4) (Fin 4) R) ∧
      squareU * squareA = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareA * squareU = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareU * squareB = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareB * squareU = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareU * squareU = (0 : Matrix (Fin 4) (Fin 4) R) ∧
      squareD a b * squareA + squareA * squareD a b = a • 1 ∧
      squareD a b * squareB + squareB * squareD a b = b • 1 ∧
      squareD a b * squareU - squareU * squareD a b = a • squareB - b • squareA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [squareD, squareA, squareB, squareU, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring

/-- The braid of two crossings on three strands, over the middle variables: the dot-sliding
homotopies are those of the coproduct and the higher homotopies are `0`, `U` and
`(x 0 + x 1 + x 2) U`, for the three-cycle. -/
theorem threeStrand_isTwistedAction (x : Fin 3 → R) :
    IsTwistedAction threeCycle (fun i => Matrix.scalar (Fin 4) (x i))
      (fun i => Matrix.scalar (Fin 4) (x i)) (squareD (x 0 - x 1) (x 1 - x 2))
      ![squareA + squareB, -squareA, -squareB]
      (fun k => if k = 2 then squareU else if k = 3 then (x 0 + x 1 + x 2) • squareU else 0)
      (fun _ => ⊤) where
  x_x _ _ := scalar_commute' _ _
  y_y _ _ := scalar_commute' _ _
  x_y _ _ := scalar_commute' _ _
  map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
  x_d _ := scalar_commute' _ _
  y_d _ := scalar_commute' _ _
  x_ξ _ _ := scalar_commute' _ _
  y_ξ _ _ := scalar_commute' _ _
  x_u _ _ := scalar_commute' _ _
  y_u _ _ := scalar_commute' _ _
  u_u k l := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hUU, -⟩ := square_rules (0 : R) 0
    unfold Commute SemiconjBy
    split_ifs <;> simp only [mul_zero, zero_mul, Matrix.smul_mul, Matrix.mul_smul, hUU, smul_zero]
  u_ξ k i := by
    obtain ⟨-, -, -, -, -, hUA, hAU, hUB, hBU, -⟩ := square_rules (0 : R) 0
    unfold Commute SemiconjBy
    fin_cases i <;> split_ifs <;>
      simp [mul_add, add_mul, hUA, hAU, hUB, hBU]
  d_d := (square_rules _ _).1
  ξ_sq i := by
    obtain ⟨-, hA, hB, hAB, hBA, -⟩ := square_rules (0 : R) 0
    fin_cases i <;> simp [mul_add, add_mul, hA, hB, hAB, hBA]
  ξ_ξ i j := by
    obtain ⟨-, hA, hB, hAB, hBA, -⟩ := square_rules (0 : R) 0
    fin_cases i <;> fin_cases j <;> simp [mul_add, add_mul, hA, hB, hAB, hBA]
  d_ξ i := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hDA, hDB, -⟩ :=
      square_rules (x 0 - x 1) (x 1 - x 2)
    rw [← map_sub, ← mul_one (Matrix.scalar (Fin 4) (x i - x (threeCycle i))), scalar_mul']
    fin_cases i <;>
      simp [threeCycle, Equiv.swap_apply_def, mul_add, add_mul, mul_neg, neg_mul]
    · rw [add_add_add_comm, hDA, hDB]; module
    · rw [← neg_add, hDA]; module
    · rw [← neg_add, hDB]; module
  u_zero := rfl
  u_eq_zero k hk := by
    have hk' : 3 < k := by simpa using hk
    rw [if_neg (by omega), if_neg (by omega)]
  x_deg _ := trivial
  y_deg _ := trivial
  d_deg := trivial
  ξ_deg _ := trivial
  u_deg _ := trivial
  d_u k hk := by
    have hk' : k ≤ 3 := by simpa using hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hDU⟩ := square_rules (x 0 - x 1) (x 1 - x 2)
    simp only [Fin.sum_univ_three, ← map_hTwo, scalar_mul']
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals simp [threeCycle, Equiv.swap_apply_def, hTwo, Finset.sum_range_succ,
        ← smul_sub, hDU]
    all_goals module

/-- The same operators with the inverse three-cycle are no action, whatever the higher
homotopies: the twist is the inverse of the permutation of the source. -/
theorem threeStrand_not_inverse (u : ℕ → Matrix (Fin 4) (Fin 4) ℤ) :
    ¬ IsTwistedAction threeCycle⁻¹ (fun i => Matrix.scalar (Fin 4) ((![4, 1, 0] : Fin 3 → ℤ) i))
      (fun i => Matrix.scalar (Fin 4) ((![4, 1, 0] : Fin 3 → ℤ) i)) (squareD 3 1)
      ![squareA + squareB, -squareA, -squareB] u (fun _ => ⊤) := fun h =>
  absurd (h.d_ξ 0) (by decide)

/-- Twisted once more by the three-cycle on the right, the two families of variables differ; the
relation of `u 2` then determines which variable is paired with which. -/
theorem threeStrand_twisted :
    IsTwistedAction (threeCycle * threeCycle)
      (fun i => Matrix.scalar (Fin 4) ((![4, 1, 0] : Fin 3 → ℤ) i))
      (fun i => Matrix.scalar (Fin 4) ((![1, 0, 4] : Fin 3 → ℤ) i)) (squareD 3 1)
      ![squareA + squareB, -squareA, -squareB]
      (fun k => if k = 2 then squareU else if k = 3 then (5 : ℤ) • squareU else 0)
      (fun _ => ⊤) := by
  have h := twist_right (threeStrand_isTwistedAction (![4, 1, 0] : Fin 3 → ℤ)) threeCycle
  have hy : ∀ i, (![4, 1, 0] : Fin 3 → ℤ) (threeCycle⁻¹ i) = (![1, 0, 4] : Fin 3 → ℤ) i := by
    decide
  simp only [hy] at h
  simpa using h

/-- The full twist on two strands: the permutation is trivial, `ξ` is nonzero and `u 2` is
`-2 U`, the sum of the composites of the homotopies of the two crossings. -/
theorem fullTwist_isTwistedAction (x : Fin 2 → R) :
    IsTwistedAction (1 : Equiv.Perm (Fin 2)) (fun i => Matrix.scalar (Fin 4) (x i))
      (fun i => Matrix.scalar (Fin 4) (x i)) (squareD (x 0 - x 1) (x 0 - x 1))
      ![squareA - squareB, squareB - squareA]
      (fun k => if k = 2 then (-2 : R) • squareU else 0) (fun _ => ⊤) where
  x_x _ _ := scalar_commute' _ _
  y_y _ _ := scalar_commute' _ _
  x_y _ _ := scalar_commute' _ _
  map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
  x_d _ := scalar_commute' _ _
  y_d _ := scalar_commute' _ _
  x_ξ _ _ := scalar_commute' _ _
  y_ξ _ _ := scalar_commute' _ _
  x_u _ _ := scalar_commute' _ _
  y_u _ _ := scalar_commute' _ _
  u_u k l := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hUU, -⟩ := square_rules (0 : R) 0
    unfold Commute SemiconjBy
    split_ifs <;> simp only [mul_zero, zero_mul, Matrix.smul_mul, Matrix.mul_smul, hUU, smul_zero]
  u_ξ k i := by
    obtain ⟨-, -, -, -, -, hUA, hAU, hUB, hBU, -⟩ := square_rules (0 : R) 0
    unfold Commute SemiconjBy
    fin_cases i <;> split_ifs <;>
      simp [mul_sub, sub_mul, hUA, hAU, hUB, hBU]
  d_d := (square_rules _ _).1
  ξ_sq i := by
    obtain ⟨-, hA, hB, hAB, hBA, -⟩ := square_rules (0 : R) 0
    fin_cases i <;> simp [mul_sub, sub_mul, hA, hB, hAB, hBA]
  ξ_ξ i j := by
    obtain ⟨-, hA, hB, hAB, hBA, -⟩ := square_rules (0 : R) 0
    fin_cases i <;> fin_cases j <;> simp [mul_sub, sub_mul, hA, hB, hAB, hBA]
  d_ξ i := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hDA, hDB, -⟩ :=
      square_rules (x 0 - x 1) (x 0 - x 1)
    fin_cases i <;>
      simp [mul_sub, sub_mul, sub_add_sub_comm, hDA, hDB]
  u_zero := rfl
  u_eq_zero k hk := by
    have hk' : 2 < k := by simpa using hk
    rw [if_neg (by omega)]
  x_deg _ := trivial
  y_deg _ := trivial
  d_deg := trivial
  ξ_deg _ := trivial
  u_deg _ := trivial
  d_u k hk := by
    have hk' : k ≤ 2 := by simpa using hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hDU⟩ := square_rules (x 0 - x 1) (x 0 - x 1)
    simp only [Fin.sum_univ_two, ← map_hTwo, scalar_mul']
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · simp [hTwo]
    · simp [hTwo]
    · simp only [if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hDU, hTwo_two,
        Equiv.Perm.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      module

/-- In the full twist `u 2` cannot be left out: it has to compensate the difference of the two
variables. -/
theorem fullTwist_needs_u_two :
    ¬ IsTwistedAction (1 : Equiv.Perm (Fin 2))
      (fun i => Matrix.scalar (Fin 4) ((![1, 0] : Fin 2 → ℤ) i))
      (fun i => Matrix.scalar (Fin 4) ((![1, 0] : Fin 2 → ℤ) i)) (squareD 1 1)
      ![squareA - squareB, squareB - squareA] 0 (fun _ => ⊤) := fun h =>
  absurd (h.d_u 2 (by simp)) (by
    simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, hTwo_two, Pi.zero_apply]
    decide)

/-- The polynomials of bidegree `p`, each variable having bidegree `(2, 0)`. -/
noncomputable def polyDegThree (p : ℤ × ℤ) : AddSubgroup (MvPolynomial (Fin 3) ℚ) where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → p = (2 * (m.degree : ℤ), 0)}
  add_mem' {f g} hf hg m hm := by
    by_contra h
    exact hm (by rw [MvPolynomial.coeff_add, not_not.mp fun h' => h (hf m h'),
      not_not.mp fun h' => h (hg m h'), add_zero])
  zero_mem' m hm := absurd (MvPolynomial.coeff_zero m) hm
  neg_mem' hf m hm := hf m (by simpa using hm)

open MvPolynomial in
/-- Over the polynomials in three variables and a field the braid of two crossings is a bigraded
module over the algebra twisted by a three-cycle, with the range of higher homotopies of that
algebra, and its second higher homotopy is not zero. -/
theorem threeStrand_graded :
    IsTwistedAction threeCycle
        (fun i => Matrix.scalar (Fin 4) (X i : MvPolynomial (Fin 3) ℚ))
        (fun i => Matrix.scalar (Fin 4) (X i : MvPolynomial (Fin 3) ℚ))
        (squareD (X 0 - X 1) (X 1 - X 2)) ![squareA + squareB, -squareA, -squareB]
        (fun k => if k = 2 then squareU else
          if k = 3 then (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) • squareU else 0)
        (matrixDeg ![(0, 0), (2, 1), (2, 1), (4, 2)] polyDegThree) ∧
      (squareU : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) ℚ)) ≠ 0 := by
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℚ) ∈ polyDegThree (2, 0) := fun i m hm => by
    rw [coeff_X] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ polyDegThree (0, 0) := fun m hm => by
    rw [coeff_one] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm
  have hab := fun i j => sub_mem (hX i) (hX j)
  have hs := add_mem (add_mem (hX 0) (hX 1)) (hX 2)
  have h1' := neg_mem h1
  refine ⟨
    { threeStrand_isTwistedAction (fun i => (X i : MvPolynomial (Fin 3) ℚ)) with
      x_deg := fun i a b => ?_
      y_deg := fun i a b => ?_
      d_deg := fun a b => ?_
      ξ_deg := fun i a b => ?_
      u_deg := fun k => ?_ }, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, hX]
  · fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, hX]
  · fin_cases a <;> fin_cases b <;> simp [squareD, hab]
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [squareA, squareB, h1, h1', Prod.zero_eq_mk]
  · split_ifs with h2 h3
    · subst h2; intro a b; fin_cases a <;> fin_cases b <;> simp [squareU, h1, Prod.zero_eq_mk]
    · subst h3; intro a b; fin_cases a <;> fin_cases b <;> simp [squareU, hs]
    · exact zero_mem _
  · have := congrFun (congrFun h 3) 0
    simp [squareU] at this

end Squares

/-- The complexes of the braid words, with their bidegrees, are such actions; for the product of
the two generators on three strands the twist is the three-cycle. -/
theorem rouquier_threeStrand (k : Type) [CommRing k] :
    let w : List (Fin (3 - 1) × Bool) := [(0, true), (1, true)]
    IsTwistedAction threeCycle (rouquierEH k 3 w).xl (rouquierEH k 3 w).xr (rouquierEH k 3 w).d
      (rouquierAction k 3 w).ξ (rouquierAction k 3 w).u (bimoduleDeg (rouquierEH k 3 w)) ⊤ := by
  intro w
  have h := ((TwistedAction.word k 3 w).cast
    (show Braid.strandPerm w = threeCycle by decide)).isTwistedAction
  exact
    { h with
      x_deg := fun i => by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_xl i
      y_deg := fun i => by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_xr i
      d_deg := by simpa [bimoduleDeg] using BimoduleComplex.hasBidegree_d
      ξ_deg := fun i => by
        simpa [bimoduleDeg] using (rouquierAction k 3 w).hasBidegree_ξ i
      u_deg := fun l => by
        simpa [bimoduleDeg] using (rouquierAction k 3 w).hasBidegree_u l }

end Soergel.DotSlidingRelationsSanity
