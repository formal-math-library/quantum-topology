import Canon.Skein.TemperleyLieb.Word
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

open Polynomial

namespace TemperleyLieb

variable {R : Type*} [CommRing R]

/-- The one-letter word `u_{k+1}` of `TL_n`. -/
abbrev ltr (n k : ℕ) (h : k < n - 1 := by decide) : FreeMonoid (Fin (n - 1)) := .of ⟨k, h⟩

/-- `u_i² = δ u_i` in `TL_n(δ)`. -/
theorem e_mul_self_aux (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    e R δ n i * e R δ n i = δ • e R δ n i := by
  have := RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inl ⟨i, rfl, rfl⟩)
  simpa only [map_mul, map_smul, TemperleyLieb.e] using this

/-- The word `u_i u_i` evaluates to `δ u_i`.
Catalogue: qt-def-word-in-generators. -/
theorem wordEval_of_mul_self (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    wordEval R δ n (.of i * .of i) = δ • wordEval R δ n (.of i) := by
  simp only [wordEval, map_mul, FreeMonoid.lift_eval_of]
  exact e_mul_self_aux δ n i

/-- In `TL_3`, the word `u_1 u_2 u_1` evaluates to `u_1`.
Catalogue: qt-def-word-in-generators. -/
theorem wordEval_adj (δ : R) :
    wordEval R δ 3 (ltr 3 0 * ltr 3 1 * ltr 3 0) = wordEval R δ 3 (ltr 3 0) := by
  have := RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ 3)
    (Or.inr (Or.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, rfl, rfl⟩))
  simpa only [ltr, wordEval, map_mul, FreeMonoid.lift_eval_of, TemperleyLieb.e] using this

/-- The monoid map sending every letter to `0 ∈ (ℕ, ·)` respects the relations. -/
def zeroHom (n : ℕ) : FreeMonoid (Fin (n - 1)) →* ℕ := FreeMonoid.lift fun _ => 0

/-- `wordCon` is finer than the kernel of `zeroHom`. -/
theorem wordCon_le_ker (n : ℕ) : wordCon n ≤ Con.ker (zeroHom n) :=
  Con.conGen_le.2 fun x y h => by
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ <;>
      simp [Con.ker_rel, zeroHom]

/-- In `TL_4`, far commutation relates `u_1 u_3` and `u_3 u_1`.
Catalogue: qt-def-reduced-word. -/
theorem wordCon_far : wordCon 4 (ltr 4 0 * ltr 4 2) (ltr 4 2 * ltr 4 0) :=
  ConGen.Rel.of _ _ (Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, rfl, rfl⟩))

/-- In `TL_3`, `u_1 u_2 u_1` is related to `u_1`.
Catalogue: qt-def-reduced-word. -/
theorem wordCon_adj : wordCon 3 (ltr 3 0 * ltr 3 1 * ltr 3 0) (ltr 3 0) :=
  ConGen.Rel.of _ _ (Or.inr (Or.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, rfl, rfl⟩))

/-- The empty word is related to no one-letter word (no relation deletes every generator).
Catalogue: qt-def-reduced-word. -/
theorem not_wordCon_one_of (n : ℕ) (i : Fin (n - 1)) : ¬ wordCon n 1 (.of i) := fun h => by
  have := wordCon_le_ker n h
  simp [Con.ker_rel, zeroHom] at this

/-- The empty word is reduced.
Catalogue: qt-def-reduced-word. -/
theorem isReducedWord_one (n : ℕ) : IsReducedWord (1 : FreeMonoid (Fin (n - 1))) :=
  fun w' _ => by simp

/-- Every one-letter word `u_i` is reduced.
Catalogue: qt-def-reduced-word. -/
theorem isReducedWord_of (n : ℕ) (i : Fin (n - 1)) : IsReducedWord (.of i) := by
  intro w' h
  have := wordCon_le_ker n h
  rw [Con.ker_rel] at this
  rw [FreeMonoid.length_of, Nat.one_le_iff_ne_zero]
  intro h0
  rw [FreeMonoid.length_eq_zero] at h0
  subst h0
  simp [zeroHom] at this

/-- `u_i u_i` is not reduced (it rewrites to `u_i`).
Catalogue: qt-def-reduced-word. -/
theorem not_isReducedWord_of_mul_self (n : ℕ) (i : Fin (n - 1)) :
    ¬ IsReducedWord (.of i * .of i) := fun h => by
  have := h (.of i) (ConGen.Rel.of _ _ (Or.inl ⟨i, rfl, rfl⟩))
  simp [FreeMonoid.length_mul] at this

/-- In `TL_4`, `u_1 u_3 u_1` is not reduced (`u_1 u_3 u_1 ~ u_1 u_1 u_3 ~ u_1 u_3`).
Catalogue: qt-def-reduced-word. -/
theorem not_isReducedWord_far : ¬ IsReducedWord (ltr 4 0 * ltr 4 2 * ltr 4 0) := fun h => by
  have h2 : wordCon 4 (ltr 4 0 * ltr 4 0) (ltr 4 0) := ConGen.Rel.of _ _ (Or.inl ⟨_, rfl, rfl⟩)
  have key : wordCon 4 (ltr 4 0 * ltr 4 2 * ltr 4 0) (ltr 4 0 * ltr 4 2) := by
    rw [mul_assoc]
    refine (wordCon 4).trans
      ((wordCon 4).mul ((wordCon 4).refl _) ((wordCon 4).symm wordCon_far)) ?_
    rw [← mul_assoc]
    exact (wordCon 4).mul h2 ((wordCon 4).refl _)
  have := h _ key
  simp [FreeMonoid.length_mul] at this

/-- The empty word is in Jones' normal form (`r = 0`).
Catalogue: qt-def-jones-normal-form. -/
theorem isJonesNormalForm_one (n : ℕ) : IsJonesNormalForm (1 : FreeMonoid (Fin (n - 1))) :=
  ⟨[], by simp, by simp, by simp, rfl⟩

/-- In `TL_3`, `u_2 u_1` is in Jones' normal form (one run `j = 2, k = 1`).
Catalogue: qt-def-jones-normal-form. -/
theorem isJonesNormalForm_desc : IsJonesNormalForm (ltr 3 1 * ltr 3 0) :=
  ⟨[(1, 0)], by decide, by decide, by decide, rfl⟩

/-- In `TL_4`, `u_3 u_1` is not in Jones' normal form (run starts must increase).
Catalogue: qt-def-jones-normal-form. -/
theorem not_isJonesNormalForm : ¬ IsJonesNormalForm (ltr 4 2 * ltr 4 0) := by
  rintro ⟨runs, hk, hj, -, hw⟩
  change [2, 0] = _ at hw
  have hl := congrArg List.length hw
  rcases runs with _ | ⟨⟨j, k⟩, _ | ⟨⟨j', k'⟩, _ | ⟨⟨j'', k''⟩, rest⟩⟩⟩
  · simp at hw
  · have := hk (j, k) (by simp)
    simp at hl this
    have e2 : j + 1 - k = 2 := by omega
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      e2, show List.range 2 = [0, 1] from rfl] at hw
    simp at hw
    omega
  · have := hk (j, k) (by simp)
    have := hk (j', k') (by simp)
    simp at hl
    obtain rfl : k = j := by omega
    obtain rfl : k' = j' := by omega
    simp at hw hj
    omega
  · have := hk (j, k) (by simp)
    have := hk (j', k') (by simp)
    have := hk (j'', k'') (by simp)
    simp at hl
    omega

/-- In `TL_4`, `u_3 u_1` is in reverse Jones' normal form (runs `(3)(1)`).
Catalogue: qt-def-jones-normal-form. -/
theorem isReverseJonesNormalForm_far : IsReverseJonesNormalForm (ltr 4 2 * ltr 4 0) :=
  ⟨[(2, 2), (0, 0)], by decide, by decide, by decide, rfl⟩

/-- In `TL_4`, `u_1 u_3` is not in reverse Jones' normal form (run starts must decrease).
Catalogue: qt-def-jones-normal-form. -/
theorem not_isReverseJonesNormalForm : ¬ IsReverseJonesNormalForm (ltr 4 0 * ltr 4 2) := by
  rintro ⟨runs, hk, hj, -, hw⟩
  change [0, 2] = _ at hw
  have hl := congrArg List.length hw
  rcases runs with _ | ⟨⟨j, k⟩, _ | ⟨⟨j', k'⟩, _ | ⟨⟨j'', k''⟩, rest⟩⟩⟩
  · simp at hw
  · have := hk (j, k) (by simp)
    simp at hl this
    have e2 : k + 1 - j = 2 := by omega
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      e2, show List.range 2 = [0, 1] from rfl] at hw
    simp at hw
    omega
  · have := hk (j, k) (by simp)
    have := hk (j', k') (by simp)
    simp at hl
    obtain rfl : k = j := by omega
    obtain rfl : k' = j' := by omega
    simp at hw hj
    omega
  · have := hk (j, k) (by simp)
    have := hk (j', k') (by simp)
    have := hk (j'', k'') (by simp)
    simp at hl
    omega

/-- Degenerate case: `C_1 = 1` (no generators).
Catalogue: qt-def-central-element-cn-of-the-temperley-lieb-algebra. -/
theorem fullTwist_one (q : Rˣ) : fullTwist R 1 q = 1 := by
  rw [fullTwist, pow_one]
  rfl

/-- Test (Ridout–Saint-Aubin, Appendix A): `C_2 = 1 + q²(q − q⁻¹) u_1` in `TL_2(q + q⁻¹)`.
Catalogue: qt-def-central-element-cn-of-the-temperley-lieb-algebra. -/
theorem fullTwist_two (q : Rˣ) :
    fullTwist R 2 q = 1 + ((q : R) ^ 2 * (q - ↑q⁻¹)) • e R _ 2 ⟨0, by decide⟩ := by
  have hl : List.finRange (2 - 1) = [⟨0, by decide⟩] := rfl
  have hu := e_mul_self_aux ((q : R) + ↑q⁻¹) 2 ⟨0, by decide⟩
  have hs : (q : R) ^ 2 * (q - ↑q⁻¹) = q * (q * (q + ↑q⁻¹)) - 2 * q := by
    linear_combination (-2 * (q : R)) * q.mul_inv
  rw [fullTwist, hl, hs]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sq, sub_mul,
    mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, hu, smul_smul]
  module

/-- `T_3 = 1 − x`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem jonesT_three : jonesT R 3 = 1 - X := by
  simp [jonesT]

/-- `T_4 = 1 − 2x`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem jonesT_four : jonesT R 4 = 1 - 2 * X := by
  simp [jonesT]
  ring

/-- Agreement with the Chebyshev `U_n` (Mathlib's `Polynomial.Chebyshev.S`):
`δ^n T_{n+1}(δ⁻²) = S_n(δ)` for every unit `δ`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem pow_mul_eval_jonesT (d : Rˣ) (n : ℕ) :
    (d : R) ^ n * (jonesT R (n + 1)).eval ((↑d⁻¹ : R) ^ 2) = (Chebyshev.S R n).eval (d : R) := by
  have key : ∀ n : ℕ,
      (d : R) ^ n * (jonesT R (n + 1)).eval ((↑d⁻¹ : R) ^ 2) = (Chebyshev.S R n).eval (d : R) ∧
      (d : R) ^ (n + 1) * (jonesT R (n + 2)).eval ((↑d⁻¹ : R) ^ 2) =
        (Chebyshev.S R ((n : ℤ) + 1)).eval (d : R) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [jonesT, Chebyshev.S_zero], by simp [jonesT, Chebyshev.S_one]⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have h3 : jonesT R (n + 1 + 2) = jonesT R (n + 2) - X * jonesT R (n + 1) := rfl
      have hS : Chebyshev.S R (((n + 1 : ℕ) : ℤ) + 1) =
          X * Chebyshev.S R ((n : ℤ) + 1) - Chebyshev.S R n := by
        rw [show (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 by push_cast; ring]
        exact Chebyshev.S_add_two R n
      rw [h3, hS]
      simp only [eval_sub, eval_mul, eval_X]
      linear_combination (d : R) * ih.2 - ih.1 -
        (d : R) ^ n * (jonesT R (n + 1)).eval ((↑d⁻¹ : R) ^ 2) * ((d : R) * ↑d⁻¹ + 1) * d.mul_inv
  exact (key n).1

/-- The printed initial values, at the edge of the printed domain `n ≥ 1`: `T_1 = 1`, `T_2 = 1`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem jonesT_one_two : jonesT R 1 = 1 ∧ jonesT R 2 = 1 := by
  refine ⟨rfl, ?_⟩
  change jonesT R 1 - X * jonesT R 0 = 1
  rw [show jonesT R 1 = 1 from rfl, show jonesT R 0 = 0 from rfl, mul_zero, sub_zero]

/-- The printed recursion (printed for `n ≥ 2`; at `n = 1` it uses our `T_0 = 0`):
`T_{n+1} = T_n − x T_{n−1}` for every `n ≥ 1`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem jonesT_succ_of_one_le (n : ℕ) (hn : 1 ≤ n) :
    jonesT R (n + 1) = jonesT R n - X * jonesT R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- The index regime: the extension `T_0 = 0` is the zero polynomial, while every printed
`T_j` (`j ≥ 1`) has constant term `1`, so `T_j(0) = 1 ≠ 0` over a nontrivial ring. A hypothesis
`T_j(t) ≠ 0` for all `j < k`, with `k ≥ 1`, is therefore never satisfiable unless `j` ranges
over `1 ≤ j`.
Catalogue: qt-def-the-polynomials-t-n-x. -/
theorem jonesT_zero_eq_and_eval_zero :
    jonesT R 0 = 0 ∧ ∀ j : ℕ, 1 ≤ j → (jonesT R j).eval 0 = 1 := by
  refine ⟨rfl, ?_⟩
  have key : ∀ m : ℕ, (jonesT R (m + 1)).eval 0 = 1 ∧ (jonesT R (m + 2)).eval 0 = 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by rw [show jonesT R (0 + 1) = 1 from rfl, eval_one], ?_⟩
      rw [show jonesT R (0 + 2) = 1 from jonesT_one_two.2, eval_one]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show jonesT R (m + 1 + 2) = jonesT R (m + 2) - X * jonesT R (m + 1) from rfl,
        eval_sub, eval_mul, eval_X, zero_mul, sub_zero, ih.2]
  intro j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (key m).1

end TemperleyLieb

namespace HeckeAlgebra

variable {Λ : Type*} [CommRing Λ]

/-- Hecke relation on matrices: `Ř² = (s − s⁻¹) Ř + 1`, on any two tensor factors.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboMatrix_mul_self (s : Λˣ) {N n : ℕ} (p p' : Fin n) :
    jimboMatrix Λ s (N := N) p p' * jimboMatrix Λ s p p' =
      ((s : Λ) - ↑s⁻¹) • jimboMatrix Λ s p p' + 1 := by
  set M := jimboMatrix Λ s (N := N) p p' with hM
  have ττ : ∀ c : Fin n → Fin N, (c ∘ Equiv.swap p p') ∘ Equiv.swap p p' = c := fun c => by
    funext y; simp [Equiv.swap_apply_self]
  ext b a
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy (a p) (a p') with h | h | h
  · have hcol : ∀ c, M c a = if c = a ∘ Equiv.swap p p' then 1 else 0 := fun c => by
      simp [hM, jimboMatrix, h.ne, not_lt.2 h.le]
    have hcol' : ∀ c, M c (a ∘ Equiv.swap p p') =
        (if c = a then 1 else 0) + if c = a ∘ Equiv.swap p p' then (s : Λ) - ↑s⁻¹ else 0 :=
      fun c => by simp [hM, jimboMatrix, ττ, h.ne', h]
    simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      hcol']
    split_ifs <;> ring
  · have hfix : a ∘ Equiv.swap p p' = a := by
      funext y
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact h.symm
      · rw [h2]; exact h
      · rfl
    have hcol : ∀ c, M c a = if c = a then (s : Λ) else 0 := fun c => by
      simp [hM, jimboMatrix, h]
    simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs
    · linear_combination s.mul_inv
    · ring
  · have hcol : ∀ c, M c a =
        (if c = a ∘ Equiv.swap p p' then 1 else 0) + if c = a then (s : Λ) - ↑s⁻¹ else 0 :=
      fun c => by simp [hM, jimboMatrix, h.ne', h]
    have hcol' : ∀ c, M c (a ∘ Equiv.swap p p') = if c = a then 1 else 0 := fun c => by
      simp [hM, jimboMatrix, ττ, h.ne, not_lt.2 h.le]
    simp only [hcol, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hcol']
    split_ifs <;> ring

/-- `Ř e_a = e_{τa}` when `a p < a p'` (a pure flip, no `s − s⁻¹` term).
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem toLin'_jimboMatrix_single_of_lt (s : Λˣ) {N n : ℕ} (p p' : Fin n) (a : Fin n → Fin N)
    (h : a p < a p') :
    Matrix.toLin' (jimboMatrix Λ s p p') (Pi.single a 1) = Pi.single (a ∘ Equiv.swap p p') 1 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext b
  show jimboMatrix Λ s p p' b a = _
  simp [jimboMatrix, h.ne, not_lt.2 h.le, Pi.single_apply]

/-- `Ř e_a = e_{τa} + (s − s⁻¹) e_a` when `a p > a p'`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem toLin'_jimboMatrix_single_of_gt (s : Λˣ) {N n : ℕ} (p p' : Fin n) (a : Fin n → Fin N)
    (h : a p' < a p) :
    Matrix.toLin' (jimboMatrix Λ s p p') (Pi.single a 1) =
      Pi.single (a ∘ Equiv.swap p p') 1 + ((s : Λ) - ↑s⁻¹) • Pi.single a 1 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext b
  show jimboMatrix Λ s p p' b a = _
  simp [jimboMatrix, h.ne', h, Pi.single_apply]

/-- The quadratic relation `Ř_i² = (s − s⁻¹) Ř_i + 1` in `End(V^{⊗n})`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboR_mul_self (s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    jimboR Λ s N n i * jimboR Λ s N n i = ((s : Λ) - ↑s⁻¹) • jimboR Λ s N n i + 1 := by
  rw [jimboR, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, jimboMatrix_mul_self, map_add,
    map_smul, Matrix.toLin'_one, Module.End.one_eq_id]

/-- In `V^{⊗2}`, `Ř_1` acts on the factors `1, 2` in that order: `Ř_1 e_a = e_{a ∘ (0 1)}` when
`a 0 < a 1`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboR_two_single (s : Λˣ) (N : ℕ) (a : Fin 2 → Fin N) (h : a 0 < a 1) :
    jimboR Λ s N 2 ⟨0, by decide⟩ (Pi.single a 1) = Pi.single (a ∘ Equiv.swap 0 1) 1 := by
  change Matrix.toLin' (jimboMatrix Λ s (0 : Fin 2) 1) (Pi.single a 1) = _
  exact toLin'_jimboMatrix_single_of_lt s 0 1 a h

/-- Test (Aiston–Morton Prop. 6.2 at `n = 2`, `λ = (2)`): `Φ(σ_1 − a) = x (Ř + s⁻¹)` is a scalar
multiple of an idempotent: `(Ř + s⁻¹)² = (s + s⁻¹)(Ř + s⁻¹)`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboR_add_inv_mul_self (s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    (jimboR Λ s N n i + (↑s⁻¹ : Λ) • 1) * (jimboR Λ s N n i + (↑s⁻¹ : Λ) • 1) =
      ((s : Λ) + ↑s⁻¹) • (jimboR Λ s N n i + (↑s⁻¹ : Λ) • 1) := by
  have hq : jimboR Λ s N n i * jimboR Λ s N n i =
      ((s : Λ) - ↑s⁻¹) • jimboR Λ s N n i + ((s : Λ) * ↑s⁻¹) • 1 := by
    rw [jimboR_mul_self, s.mul_inv, one_smul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hq]
  module

/-- For `N = 1` every `Ř_i` is the scalar `s`. -/
theorem jimboR_fin_one (s : Λˣ) (n : ℕ) (i : Fin (n - 1)) : jimboR Λ s 1 n i = (s : Λ) • 1 := by
  have hM : ∀ p p' : Fin n, jimboMatrix Λ s (N := 1) p p' = (s : Λ) • 1 := fun p p' => by
    ext b a
    obtain rfl : b = a := Subsingleton.elim _ _
    simp [jimboMatrix, Subsingleton.elim (b p) (b p')]
  rw [jimboR, hM, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]

/-- The braid group maps to a commutative group by `σ_i ↦ u`. -/
def constBraidHomW {G : Type*} [CommGroup G] (n : ℕ) (u : G) : BraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => u) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have key : ∀ l : List (Fin (n - 1)),
        FreeGroup.lift (fun _ : Fin (n - 1) => u) (l.map FreeGroup.of).prod = u ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of,
          List.length_cons, pow_succ, mul_comm]
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, key,
      CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
    rw [(CoxeterMatrix.A (n - 1)).symmetric j i, mul_inv_cancel]

/-- A unit `u` with `x⁻¹ u − x u⁻¹ = z` gives a character of `H_n(x, z)`. -/
theorem exists_algHom_of_unitW {x : Λˣ} {z : Λ} {n : ℕ} (u : Λˣ)
    (hu : (↑x⁻¹ : Λ) * u - x * ↑u⁻¹ = z) :
    ∃ f : HeckeAlgebra Λ x z n →ₐ[Λ] Λ, ∀ i, f (T i) = u := by
  let F : MonoidAlgebra Λ (BraidGroup n) →ₐ[Λ] Λ :=
    MonoidAlgebra.lift Λ Λ (BraidGroup n) ((Units.coeHom Λ).comp (constBraidHomW n u))
  have hF : ∀ b, F (MonoidAlgebra.of Λ _ b) = (constBraidHomW n u b : Λ) := fun b => by
    simp only [F, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]
  have hσ : ∀ i : Fin (n - 1), constBraidHomW n u (BraidGroup.sigma i) = u := fun i =>
    PresentedGroup.toGroup.of _
  refine ⟨RingQuot.liftAlgHom Λ ⟨F, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i⟩
    rw [map_sub, map_smul, map_smul, hF, hF, map_inv, hσ, AlgHom.commutes,
      Algebra.algebraMap_self_apply, smul_eq_mul, smul_eq_mul, hu]
  · change RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hF, hσ]

/-- Degenerate rank `N = 1` (`V^{⊗n} = Λ`): Jimbo's `Φ` exists and `Φ(σ_i) = x s`, the
one-dimensional (index) representation of `H_n(x, s − s⁻¹)`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_fin_one (x s : Λˣ) (n : ℕ) (i : Fin (n - 1)) :
    jimboRep Λ x s 1 n (T i) = ((x : Λ) * s) • 1 := by
  obtain ⟨f, hf⟩ := exists_algHom_of_unitW (x := x) (z := (s : Λ) - ↑s⁻¹) (n := n) (x * s) (by
    simp only [Units.val_mul, mul_inv_rev]
    have hx := Units.inv_mul x
    linear_combination (s : Λ) * hx - (↑s⁻¹ : Λ) * hx)
  have h : ∃ Φ : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n →ₐ[Λ] Module.End Λ ((Fin n → Fin 1) → Λ),
      ∀ i, Φ (T i) = (x : Λ) • jimboR Λ s 1 n i :=
    ⟨(Algebra.ofId Λ _).comp f, fun i => by
      rw [AlgHom.comp_apply, hf, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        jimboR_fin_one, smul_smul, Units.val_mul]⟩
  unfold jimboRep
  rw [dif_pos h]
  exact (h.choose_spec i).trans (by rw [jimboR_fin_one, smul_smul])

/-- The braid group maps to any group by `σ_i ↦ u` (the braid relations are
length-homogeneous). -/
def unitBraidHomW {G : Type*} [Group G] (n : ℕ) (u : G) : BraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => u) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have key : ∀ l : List (Fin (n - 1)),
        FreeGroup.lift (fun _ : Fin (n - 1) => u) (l.map FreeGroup.of).prod = u ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of,
          List.length_cons, pow_succ']
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, key,
      CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
    rw [(CoxeterMatrix.A (n - 1)).symmetric j i, mul_inv_cancel]

/-- `x Ř_i` is a unit of `End(V^{⊗n})`, with inverse `x⁻¹ (Ř_i − (s − s⁻¹))`
(by `jimboR_mul_self`). -/
def jimboRUnitW (x s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    (Module.End Λ ((Fin n → Fin N) → Λ))ˣ where
  val := (x : Λ) • jimboR Λ s N n i
  inv := (↑x⁻¹ : Λ) • (jimboR Λ s N n i - ((s : Λ) - ↑s⁻¹) • 1)
  val_inv := by
    rw [smul_mul_smul_comm, x.mul_inv, one_smul, mul_sub, mul_smul_comm, mul_one,
      jimboR_mul_self, add_sub_cancel_left]
  inv_val := by
    rw [smul_mul_smul_comm, x.inv_mul, one_smul, sub_mul, smul_mul_assoc, one_mul,
      jimboR_mul_self, add_sub_cancel_left]

/-- At `n = 2` an algebra map `Φ : H_2(x, s − s⁻¹) → End(V^{⊗2})` with `Φ(σ_1) = x Ř_0`
exists for every rank `N`: `B_2` has no braid relation, so `σ_1 ↦ x Ř_0` is a group map to the
units, and it descends through the quadratic relation. -/
theorem exists_jimboRep_two (x s : Λˣ) (N : ℕ) :
    ∃ Φ : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 2 →ₐ[Λ] Module.End Λ ((Fin 2 → Fin N) → Λ),
      ∀ i, Φ (T i) = (x : Λ) • jimboR Λ s N 2 i := by
  set u := jimboRUnitW x s N 2 ⟨0, by decide⟩
  let F : MonoidAlgebra Λ (BraidGroup 2) →ₐ[Λ] Module.End Λ ((Fin 2 → Fin N) → Λ) :=
    MonoidAlgebra.lift Λ _ (BraidGroup 2) ((Units.coeHom _).comp (unitBraidHomW 2 u))
  have hF : ∀ b, F (MonoidAlgebra.of Λ _ b) = (unitBraidHomW 2 u b : Module.End Λ _) :=
    fun b => by simp only [F, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]
  have hσ : ∀ i : Fin (2 - 1), unitBraidHomW 2 u (BraidGroup.sigma i) = u := fun i =>
    PresentedGroup.toGroup.of _
  have h0 : ∀ i : Fin (2 - 1), i = ⟨0, by decide⟩ := fun i => Fin.ext (by have := i.isLt; omega)
  refine ⟨RingQuot.liftAlgHom Λ ⟨F, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i⟩
    rw [map_sub, map_smul, map_smul, hF, hF, map_inv, hσ, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    change (↑x⁻¹ : Λ) • ((x : Λ) • jimboR Λ s N 2 _) -
      (x : Λ) • ((↑x⁻¹ : Λ) • (jimboR Λ s N 2 _ - ((s : Λ) - ↑s⁻¹) • 1)) = _
    rw [smul_smul, smul_smul, x.inv_mul, x.mul_inv, one_smul, one_smul, sub_sub_cancel]
  · change RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hF, hσ, h0 i]
    rfl

/-- `jimboRep` takes its existence branch at `n = 2` for every rank `N`: `Φ(σ_1) = x Ř_0`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_two_T (x s : Λˣ) (N : ℕ) :
    jimboRep Λ x s N 2 (T ⟨0, by decide⟩) = (x : Λ) • jimboR Λ s N 2 ⟨0, by decide⟩ := by
  unfold jimboRep
  rw [dif_pos (exists_jimboRep_two x s N)]
  exact (exists_jimboRep_two x s N).choose_spec _

/-- Test (Aiston–Morton Prop. 6.2 at `n = 2`, `λ = (2)`) through `jimboRep` itself: with
`E = σ_1 + x s⁻¹`, `Φ(E)² = x (s + s⁻¹) Φ(E)`, a scalar multiple of an idempotent.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_two_add_mul_self (x s : Λˣ) (N : ℕ) :
    let E : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 2 := T ⟨0, by decide⟩ + ((x : Λ) * ↑s⁻¹) • 1
    jimboRep Λ x s N 2 E * jimboRep Λ x s N 2 E =
      ((x : Λ) * ((s : Λ) + ↑s⁻¹)) • jimboRep Λ x s N 2 E := by
  intro E
  have hE : jimboRep Λ x s N 2 E =
      (x : Λ) • (jimboR Λ s N 2 ⟨0, by decide⟩ + (↑s⁻¹ : Λ) • 1) := by
    unfold jimboRep
    rw [dif_pos (exists_jimboRep_two x s N)]
    simp only [E, map_add, map_smul, map_one, (exists_jimboRep_two x s N).choose_spec, smul_add,
      smul_smul]
  rw [hE, smul_mul_smul_comm, jimboR_add_inv_mul_self, smul_smul, smul_smul]
  ring_nf

/-- The coefficient of `e_a` in `Ř e_a`, as a function of `(a p, a p')`. -/
def jimboCoeffW (s : Λˣ) {N : ℕ} (u v : Fin N) : Λ :=
  if u = v then (s : Λ) else if v < u then (s : Λ) - ↑s⁻¹ else 0

/-- The coefficient of `e_{τa}` in `Ř e_a`, as a function of `(a p, a p')`. -/
def jimboFlipW (Λ : Type*) [CommRing Λ] {N : ℕ} (u v : Fin N) : Λ := if u = v then 0 else 1

/-- The column of `Ř` at `e_a`. -/
theorem toLin'_jimboMatrix_singleW (s : Λˣ) {N n : ℕ} (p p' : Fin n) (a : Fin n → Fin N) :
    Matrix.toLin' (jimboMatrix Λ s p p') (Pi.single a 1) =
      jimboFlipW Λ (a p) (a p') • Pi.single (a ∘ Equiv.swap p p') 1 +
        jimboCoeffW s (a p) (a p') • Pi.single a 1 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext b
  change jimboMatrix Λ s p p' b a = _
  by_cases h : a p = a p'
  · have hfix : a ∘ Equiv.swap p p' = a := by
      funext y
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact h.symm
      · rw [h2]; exact h
      · rfl
    simp [jimboMatrix, jimboFlipW, jimboCoeffW, h, hfix, Pi.single_apply]
  · have hne : a ∘ Equiv.swap p p' ≠ a := fun he => h (by
      have := congrFun he p'
      simpa [Equiv.swap_apply_right] using this)
    have hF : jimboFlipW Λ (a p) (a p') = 1 := if_neg h
    rw [hF, one_smul]
    by_cases hlt : a p' < a p
    · have hC : jimboCoeffW s (a p) (a p') = (s : Λ) - ↑s⁻¹ := by
        rw [jimboCoeffW, if_neg h, if_pos hlt]
      rw [hC]
      by_cases hb : b = a
      · subst hb
        simp [jimboMatrix, h, hlt, Ne.symm hne]
      · simp [jimboMatrix, h, Pi.single_apply, hb]
    · have hC : jimboCoeffW s (a p) (a p') = 0 := by
        rw [jimboCoeffW, if_neg h, if_neg hlt]
      rw [hC, zero_smul, add_zero]
      simp [jimboMatrix, h, hlt, Pi.single_apply]

/-- The scalar identities behind the Yang–Baxter relation for `Ř`. -/
theorem jimbo_coeff_identitiesW (s : Λˣ) {N : ℕ} (u v w : Fin N) :
    jimboFlipW Λ u v * (jimboCoeffW s u w * jimboCoeffW s v u +
        jimboCoeffW s u v * jimboCoeffW s v w) =
      jimboFlipW Λ u v * (jimboCoeffW s v w * jimboCoeffW s u w) ∧
    jimboFlipW Λ v w * (jimboCoeffW s u v * jimboCoeffW s u w) =
      jimboFlipW Λ v w * (jimboCoeffW s u w * jimboCoeffW s w v +
        jimboCoeffW s v w * jimboCoeffW s u v) ∧
    jimboFlipW Λ u v * jimboFlipW Λ v u * jimboCoeffW s u w +
        jimboCoeffW s u v * jimboCoeffW s u v * jimboCoeffW s v w =
      jimboFlipW Λ v w * jimboFlipW Λ w v * jimboCoeffW s u w +
        jimboCoeffW s v w * jimboCoeffW s v w * jimboCoeffW s u v := by
  have hs := s.mul_inv
  unfold jimboFlipW jimboCoeffW
  simp only [Fin.lt_def, Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    first
    | omega
    | ring1
    | linear_combination ((s : Λ) - ↑s⁻¹) * hs
    | linear_combination ((↑s⁻¹ : Λ) - s) * hs

/-- A linear endomorphism of `(Fin n → Fin N) → Λ` is fixed by the basis vectors. -/
theorem end_ext_singleW {N n : ℕ} (f g : Module.End Λ ((Fin n → Fin N) → Λ))
    (h : ∀ a, f (Pi.single a 1) = g (Pi.single a 1)) : f = g := by
  refine LinearMap.pi_ext fun a r => ?_
  have hr : (Pi.single a r : (Fin n → Fin N) → Λ) = r • Pi.single a 1 := by
    funext b
    simp [Pi.single_apply]
  rw [hr, map_smul, map_smul, h a]

/-- Yang–Baxter for `Ř` on three distinct tensor factors. -/
theorem jimboMatrix_braidW (s : Λˣ) {N n : ℕ} (p q r : Fin n) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) :
    Matrix.toLin' (jimboMatrix Λ s (N := N) p q) * Matrix.toLin' (jimboMatrix Λ s q r) *
        Matrix.toLin' (jimboMatrix Λ s p q) =
      Matrix.toLin' (jimboMatrix Λ s q r) * Matrix.toLin' (jimboMatrix Λ s p q) *
        Matrix.toLin' (jimboMatrix Λ s q r) := by
  refine end_ext_singleW _ _ fun a => ?_
  have hσσ : ∀ b : Fin n → Fin N, (b ∘ Equiv.swap p q) ∘ Equiv.swap p q = b := fun b => by
    funext y
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  have hρρ : ∀ b : Fin n → Fin N, (b ∘ Equiv.swap q r) ∘ Equiv.swap q r = b := fun b => by
    funext y
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  have hbr : ((a ∘ Equiv.swap p q) ∘ Equiv.swap q r) ∘ Equiv.swap p q =
      ((a ∘ Equiv.swap q r) ∘ Equiv.swap p q) ∘ Equiv.swap q r := by
    funext y
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (exfalso; subst_vars; contradiction)
  have hqp := hpq.symm
  have hrq := hqr.symm
  have hrp := hpr.symm
  simp only [Module.End.mul_apply, toLin'_jimboMatrix_singleW, map_add, map_smul,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne, hpq, hpr, hrq, hrp, ne_eq, not_false_eq_true,
    hσσ, hρρ, hbr]
  obtain ⟨hA, hB, hC⟩ := jimbo_coeff_identitiesW s (a p) (a q) (a r)
  linear_combination (norm := module) hA • Pi.single (a ∘ Equiv.swap p q) (1 : Λ) +
    hB • Pi.single (a ∘ Equiv.swap q r) (1 : Λ) + hC • Pi.single a (1 : Λ)

/-- `Ř` on disjoint pairs of tensor factors commute. -/
theorem jimboMatrix_commW (s : Λˣ) {N n : ℕ} (p p' q q' : Fin n) (h1 : p ≠ q) (h2 : p ≠ q')
    (h3 : p' ≠ q) (h4 : p' ≠ q') :
    Matrix.toLin' (jimboMatrix Λ s (N := N) p p') * Matrix.toLin' (jimboMatrix Λ s q q') =
      Matrix.toLin' (jimboMatrix Λ s q q') * Matrix.toLin' (jimboMatrix Λ s p p') := by
  refine end_ext_singleW _ _ fun a => ?_
  have hw : (a ∘ Equiv.swap q q') ∘ Equiv.swap p p' = (a ∘ Equiv.swap p p') ∘ Equiv.swap q q' := by
    funext y
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (exfalso; subst_vars; contradiction)
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  simp only [Module.End.mul_apply, toLin'_jimboMatrix_singleW, map_add, map_smul,
    Function.comp_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4, h1', h2', h3', h4', ne_eq,
    not_false_eq_true, hw]
  module

/-- The braid relation `Ř_i Ř_{i+1} Ř_i = Ř_{i+1} Ř_i Ř_{i+1}` in `End(V^{⊗n})`. -/
theorem jimboR_braidW (s : Λˣ) (N n : ℕ) (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    jimboR Λ s N n i * jimboR Λ s N n j * jimboR Λ s N n i =
      jimboR Λ s N n j * jimboR Λ s N n i * jimboR Λ s N n j := by
  have hi := i.isLt
  have hj := j.isLt
  have hRj : jimboR Λ s N n j =
      Matrix.toLin' (jimboMatrix Λ s (N := N) ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩) := by
    rw [jimboR]
    congr 2 <;> exact Fin.ext (by dsimp only; omega)
  rw [hRj]
  exact jimboMatrix_braidW s _ _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)

/-- Far commutation `Ř_i Ř_j = Ř_j Ř_i` for `|i − j| ≥ 2`. -/
theorem jimboR_commW (s : Λˣ) (N n : ℕ) (i j : Fin (n - 1)) (h1 : (i : ℕ) ≠ j)
    (h2 : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) :
    jimboR Λ s N n i * jimboR Λ s N n j = jimboR Λ s N n j * jimboR Λ s N n i :=
  jimboMatrix_commW s _ _ _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (by simp only [ne_eq, Fin.mk.injEq]; omega)

/-- The units `x Ř_i` satisfy the braid relations of `B_n`. -/
theorem jimboR_braid_relW (x s : Λˣ) (N n : ℕ) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
      FreeGroup.lift (jimboRUnitW x s N n) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have key : ∀ l : List (Fin (n - 1)),
      FreeGroup.lift (jimboRUnitW x s N n) (l.map FreeGroup.of).prod =
        (l.map (jimboRUnitW x s N n)).prod := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, map_one]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of, List.map_cons,
        List.prod_cons]
  have hM : ∀ i j : Fin (n - 1), (CoxeterMatrix.A (n - 1)) i j =
      if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := fun _ _ => rfl
  have hval : ∀ k : Fin (n - 1), ((jimboRUnitW x s N n k : (Module.End Λ _)ˣ) :
      Module.End Λ ((Fin n → Fin N) → Λ)) = (x : Λ) • jimboR Λ s N n k := fun _ => rfl
  change FreeGroup.lift _ (CoxeterMatrix.braidRelation _ i j) = 1
  rw [CoxeterMatrix.braidRelation, map_mul, map_inv, mul_inv_eq_one, key, key,
    CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM i j, hM j i]
  by_cases hij : i = j
  · subst hij
    rfl
  rw [if_neg hij, if_neg (Ne.symm hij)]
  by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
  · rw [if_pos hadj, if_pos hadj.symm]
    change ([j, i, j].map (jimboRUnitW x s N n)).prod = ([i, j, i].map (jimboRUnitW x s N n)).prod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply Units.ext
    simp only [Units.val_mul, hval, smul_mul_smul_comm, ← mul_assoc]
    rcases hadj with h | h
    · rw [jimboR_braidW s N n j i h]
    · rw [jimboR_braidW s N n i j h]
  · rw [if_neg hadj, if_neg (fun h => hadj h.symm)]
    change ([i, j].map (jimboRUnitW x s N n)).prod = ([j, i].map (jimboRUnitW x s N n)).prod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply Units.ext
    simp only [Units.val_mul, hval, smul_mul_smul_comm]
    rw [jimboR_commW s N n i j (fun h => hij (Fin.ext h)) hadj]

/-- An algebra map `Φ : H_n(x, s − s⁻¹) → End(V^{⊗n})` with `Φ(σ_i) = x Ř_i` exists for
every rank `N` and every `n`. -/
theorem exists_jimboRepW (x s : Λˣ) (N n : ℕ) :
    ∃ Φ : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n →ₐ[Λ] Module.End Λ ((Fin n → Fin N) → Λ),
      ∀ i, Φ (T i) = (x : Λ) • jimboR Λ s N n i := by
  let g : BraidGroup n →* (Module.End Λ ((Fin n → Fin N) → Λ))ˣ :=
    PresentedGroup.toGroup (jimboR_braid_relW x s N n)
  let F : MonoidAlgebra Λ (BraidGroup n) →ₐ[Λ] Module.End Λ ((Fin n → Fin N) → Λ) :=
    MonoidAlgebra.lift Λ _ (BraidGroup n) ((Units.coeHom _).comp g)
  have hF : ∀ b, F (MonoidAlgebra.of Λ _ b) = (g b : Module.End Λ _) :=
    fun b => by simp only [F, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]
  have hσ : ∀ i : Fin (n - 1), g (BraidGroup.sigma i) = jimboRUnitW x s N n i := fun i =>
    PresentedGroup.toGroup.of _
  refine ⟨RingQuot.liftAlgHom Λ ⟨F, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i⟩
    rw [map_sub, map_smul, map_smul, hF, hF, map_inv, hσ, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    change (↑x⁻¹ : Λ) • ((x : Λ) • jimboR Λ s N n i) -
      (x : Λ) • ((↑x⁻¹ : Λ) • (jimboR Λ s N n i - ((s : Λ) - ↑s⁻¹) • 1)) = _
    rw [smul_smul, smul_smul, x.inv_mul, x.mul_inv, one_smul, one_smul, sub_sub_cancel]
  · change RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hF, hσ]
    rfl

/-- `jimboRep` takes its existence branch for every rank `N` and every `n`: `Φ(σ_i) = x Ř_i`.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_T_eq (x s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    jimboRep Λ x s N n (T i) = (x : Λ) • jimboR Λ s N n i := by
  unfold jimboRep
  rw [dif_pos (exists_jimboRepW x s N n)]
  exact (exists_jimboRepW x s N n).choose_spec i

/-- Crossing dictionary, diagonal part (`n = 2`, every rank `N`): the positive generator `σ_1`
acts by `x s` on `e_a = e_i ⊗ e_i` (`a 0 = a 1`), a vector of the symmetric square.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_two_T_single_of_eq (x s : Λˣ) (N : ℕ) (a : Fin 2 → Fin N) (h : a 0 = a 1) :
    jimboRep Λ x s N 2 (T ⟨0, by decide⟩) (Pi.single a 1) = ((x : Λ) * s) • Pi.single a 1 := by
  rw [jimboRep_two_T]
  change (x : Λ) • Matrix.toLin' (jimboMatrix Λ s (0 : Fin 2) 1) (Pi.single a 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, mul_smul]
  congr 1
  funext b
  change jimboMatrix Λ s (0 : Fin 2) 1 b a = _
  by_cases hb : b = a
  · subst hb
    simp only [jimboMatrix, h, ne_eq, not_true_eq_false, and_false, if_false, zero_add, if_true,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · simp only [jimboMatrix, h, ne_eq, not_true_eq_false, and_false, if_false, zero_add, hb,
      Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero]

/-- Crossing dictionary, off-diagonal part (`n = 2`, every rank `N`, `a 0 < a 1`, `τa = a ∘ (0 1)`):
`σ_1` acts by `x s` on the symmetric vector `e_a + s e_{τa}` and by `−x s⁻¹` on the antisymmetric
vector `e_a − s⁻¹ e_{τa}`. With the diagonal part: the eigenvalue `x s` of `σ_1` lies on the
symmetric square, so `σ_1 + x s⁻¹` (the row idempotent's factor for `λ = (2)`) has image there.
Catalogue: qt-def-jimbo-s-representation-of-the-hecke-algebra-on-tensor-space. -/
theorem jimboRep_two_T_symm_antisymm (x s : Λˣ) (N : ℕ) (a : Fin 2 → Fin N) (h : a 0 < a 1) :
    jimboRep Λ x s N 2 (T ⟨0, by decide⟩)
        (Pi.single a 1 + (s : Λ) • Pi.single (a ∘ Equiv.swap 0 1) 1) =
      ((x : Λ) * s) • (Pi.single a 1 + (s : Λ) • Pi.single (a ∘ Equiv.swap 0 1) 1) ∧
    jimboRep Λ x s N 2 (T ⟨0, by decide⟩)
        (Pi.single a 1 - (↑s⁻¹ : Λ) • Pi.single (a ∘ Equiv.swap 0 1) 1) =
      (-((x : Λ) * ↑s⁻¹)) • (Pi.single a 1 - (↑s⁻¹ : Λ) • Pi.single (a ∘ Equiv.swap 0 1) 1) := by
  have h1 := toLin'_jimboMatrix_single_of_lt s (0 : Fin 2) 1 a h
  have h' : (a ∘ Equiv.swap 0 1) 1 < (a ∘ Equiv.swap 0 1) 0 := by
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact h
  have h2 := toLin'_jimboMatrix_single_of_gt s (0 : Fin 2) 1 (a ∘ Equiv.swap 0 1) h'
  have hτ : (a ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = a := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  rw [hτ] at h2
  rw [jimboRep_two_T]
  change (x : Λ) • Matrix.toLin' (jimboMatrix Λ s (0 : Fin 2) 1) _ = _ ∧
    (x : Λ) • Matrix.toLin' (jimboMatrix Λ s (0 : Fin 2) 1) _ = _
  rw [map_add, map_sub, map_smul, map_smul, h1, h2]
  have hs := s.mul_inv
  constructor <;>
    linear_combination (norm := module) (-(x : Λ)) • hs • Pi.single (a ∘ Equiv.swap 0 1) (1 : Λ)

end HeckeAlgebra

end

namespace TemperleyLieb

/-- Mathlib agreement for the Birman–Ko–Lee word length and identity word: for a freely reduced
word `W` (`FreeGroup.reduce W = W`) over any alphabet (in the source, the band letters
`BraidGroup.BandLetter n`), `|W| = FreeGroup.norm (FreeGroup.mk W)` is the number of letters of
`W`, `FreeGroup.toWord` gives `W` back, the identity word `e = 1` has `|e| = 0`, and `|W| = 0`
exactly when `W` is the identity word.
Catalogue: qt-not-word-length-and-the-identity-word. -/
theorem freeGroup_norm_agreement {α : Type*} [DecidableEq α] (W : List (α × Bool))
    (hW : FreeGroup.reduce W = W) :
    FreeGroup.norm (FreeGroup.mk W) = W.length ∧ FreeGroup.toWord (FreeGroup.mk W) = W ∧
      FreeGroup.norm (1 : FreeGroup α) = 0 ∧
      (FreeGroup.norm (FreeGroup.mk W) = 0 ↔ FreeGroup.mk W = 1) := by
  refine ⟨?_, ?_, FreeGroup.norm_one, FreeGroup.norm_eq_zero⟩
  · simp only [FreeGroup.norm, FreeGroup.toWord_mk, hW]
  · rw [FreeGroup.toWord_mk, hW]

/-- The word length at the band letters `{p : Fin n × Fin n // p.2 < p.1}` of `B_n`: for two
distinct band letters `a ≠ b` the commutator word `a b a⁻¹ b⁻¹` is freely reduced and
`|a b a⁻¹ b⁻¹| = 4`. A length read off the abelianisation (an exponent sum, its absolute value, or
the sum of the letters' absolute exponent sums) is `0` there.
Catalogue: qt-not-word-length-and-the-identity-word. -/
theorem freeGroup_norm_band_commutator (n : ℕ) (a b : {p : Fin n × Fin n // p.2 < p.1})
    (hab : a ≠ b) :
    FreeGroup.norm (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹) =
      4 := by
  have hL : FreeGroup.IsReduced [(a, true), (b, true), (a, false), (b, false)] :=
    FreeGroup.isReduced_cons_cons.2 ⟨fun _ => rfl, FreeGroup.isReduced_cons_cons.2
      ⟨fun h => absurd h.symm hab, FreeGroup.isReduced_cons_cons.2
        ⟨fun _ => rfl, FreeGroup.IsReduced.singleton⟩⟩⟩
  change FreeGroup.norm (FreeGroup.mk [(a, true), (b, true), (a, false), (b, false)]) = 4
  rw [FreeGroup.norm, FreeGroup.toWord_mk, hL.reduce_eq]
  rfl

/-- The word length is that of the freely reduced word: for a band letter `a` of `B_n`, the
spelling `a a a⁻¹` (three letters, not freely reduced) reduces to `a`, and `|a a a⁻¹| = 1`.
The number of letters of the spelling as written is `3`.
Catalogue: qt-not-word-length-and-the-identity-word. -/
theorem freeGroup_norm_band_unreduced (n : ℕ) (a : {p : Fin n × Fin n // p.2 < p.1}) :
    FreeGroup.toWord (FreeGroup.mk [(a, true), (a, true), (a, false)]) = [(a, true)] ∧
      FreeGroup.norm (FreeGroup.mk [(a, true), (a, true), (a, false)]) = 1 := by
  have h : FreeGroup.mk [(a, true), (a, true), (a, false)] = FreeGroup.of a :=
    mul_inv_cancel_right (FreeGroup.of a) (FreeGroup.of a)
  rw [h]
  exact ⟨FreeGroup.toWord_of a, FreeGroup.norm_of a⟩

end TemperleyLieb
