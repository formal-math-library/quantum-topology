import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Model
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The relations of a solid torus at a non-central point

Let operators `P v`, `v` a pair of integers, obey the product-to-sum formula at a parameter `q`
with `q ^ 2` of odd order `N`, and let `P (0, N)` be `-2`, the value at a meridian that dies, and
`P (N, 0)`, `P (N, N)` be `-χ` with `χ ^ 2 ≠ 4`. Then some non-zero vector has the eigenvalue
`-q ^ 2 - q ^ (-2)` of `P (0, 1)` and is taken to zero by `P (1, 1) + q ^ (-3) P (1, 0)`.

Two combinations of `P (1, 1)` and `P (1, 0)` move an eigenvalue of `P (0, 1)` to its two
neighbours, and back and forth is a scalar that vanishes only next to `-2`. At the eigenvalue `-2`
the vectors reached through `P (1, 0)` and `P (N - 1, 0)` give the vector, as they are dependent
only at the central points.

## Main results

* `Canon.ProductToSum.exists_ne_zero_fillingRelations`
* `Canon.Skein.Torus.exists_functional_fillingRelations`
-/

noncomputable section

open Polynomial

namespace Canon.ProductToSum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q : ℂˣ} {P : ℤ × ℤ → Module.End ℂ V}

/-- The product-to-sum formula applied to a vector. -/
lemma apply_apply {v w : ℤ × ℤ} (h : Holds q P v w) (x : V) :
    P v (P w x) = ((q : ℂ) ^ det v w) • P (v + w) x + ((q : ℂ) ^ (-det v w)) • P (v - w) x := by
  have := LinearMap.congr_fun h x
  simpa [Units.val_zpow_eq_zpow_val, Module.End.mul_apply] using this

variable (hT : IsThreaded ℂ P) (hP : ∀ v w, Holds q P v w)

include hP in
/-- The step of the eigenvalue `l + l⁻¹` of `P (0, 1)` to `l q ^ 2 + (l q ^ 2)⁻¹`. -/
lemma apply_raise (hT : IsThreaded ℂ P) {l : ℂ} (hl : l ≠ 0) {x : V}
    (hx : P (0, 1) x = (l + l⁻¹) • x) :
    P (0, 1) (P (1, 1) x - (l / q) • P (1, 0) x) =
      (l * (q : ℂ) ^ 2 + (l * (q : ℂ) ^ 2)⁻¹) • (P (1, 1) x - (l / q) • P (1, 0) x) := by
  have hq := q.ne_zero
  have hn : P (-1, 0) x = P (1, 0) x := by
    rw [← apply_neg hT (1, 0)]
    rfl
  have hm : P (1, -1) x = P (-1, 1) x := by
    rw [← apply_neg hT (1, -1)]
    rfl
  have e₀ := apply_apply (hP (1, 0) (0, 1)) x
  have e₁ := apply_apply (hP (1, 1) (0, 1)) x
  have f₀ := apply_apply (hP (0, 1) (1, 0)) x
  have f₁ := apply_apply (hP (0, 1) (1, 1)) x
  simp only [det, hx, map_smul, Prod.mk_add_mk, Prod.mk_sub_mk] at e₀ e₁ f₀ f₁
  norm_num at e₀ e₁ f₀ f₁
  rw [hn] at f₁
  rw [hm] at e₀
  rw [map_sub, map_smul, f₁, f₀]
  linear_combination (norm := skip) -((q : ℂ)⁻¹ ^ 2) • e₁ +
    (l / q * (q : ℂ) ^ 2) • e₀
  match_scalars <;> field_simp <;> ring

include hT hP in
/-- Back and forth is a scalar. -/
lemma lower_raise {l : ℂ} (hl : l ≠ 0) {x : V} (hx : P (0, 1) x = (l + l⁻¹) • x) :
    P (1, 1) (P (1, 1) x - (l / q) • P (1, 0) x) -
        ((l * (q : ℂ) ^ 2)⁻¹ / q) • P (1, 0) (P (1, 1) x - (l / q) • P (1, 0) x) =
      ((1 - l ^ 2) * (1 - ((l * (q : ℂ) ^ 2) ^ 2)⁻¹)) • x := by
  have hq := q.ne_zero
  have h0 : P (0, 0) x = (2 : ℂ) • x := by
    rw [Prod.mk_zero_zero, apply_zero hT, two_smul]
    simp [two_smul]
  have hn : P (0, -1) x = P (0, 1) x := by
    rw [← apply_neg hT (0, 1)]
    rfl
  have e₁₁ := apply_apply (hP (1, 1) (1, 1)) x
  have e₀₀ := apply_apply (hP (1, 0) (1, 0)) x
  have e₁₀ := apply_apply (hP (1, 1) (1, 0)) x
  have e₀₁ := apply_apply (hP (1, 0) (1, 1)) x
  have e₂ := apply_apply (hP (2, 1) (0, 1)) x
  simp only [det, hx, map_smul, Prod.mk_add_mk, Prod.mk_sub_mk] at e₁₁ e₀₀ e₁₀ e₀₁ e₂
  norm_num at e₁₁ e₀₀ e₁₀ e₀₁ e₂
  rw [h0] at e₁₁ e₀₀
  rw [hn, hx] at e₀₁
  rw [hx] at e₁₀
  simp only [map_sub, map_smul, e₁₁, e₀₀, e₁₀, e₀₁]
  linear_combination (norm := skip) -((q : ℂ)⁻¹ ^ 2) • e₂
  match_scalars <;> field_simp <;> ring

variable {N : ℕ} (hN : Odd N) (hq : IsPrimitiveRoot (q : ℂ) (2 * N)) {χ : ℂ}
  (hm : P (0, (N : ℤ)) = -(2 : ℂ) • 1) (hlon : P ((N : ℤ), 0) = -χ • 1)
  (hdiag : P ((N : ℤ), (N : ℤ)) = -χ • 1)

include hN hq in
/-- The `N`-th power of a primitive root of order `2 N`. -/
lemma pow_eq_neg_one : (q : ℂ) ^ N = -1 :=
  (IsPrimitiveRoot.pow (a := N) (b := 2) (by have := hN.pos; omega) hq
    (mul_comm 2 N)).eq_neg_one_of_two_right

include hP hN hq hlon hdiag in
/-- Where `P (0, 1)` is `-2`, all `P (N, k)` are `-χ`. -/
lemma apply_N_natCast {x : V} (hx : P (0, 1) x = -(2 : ℂ) • x) (k : ℕ) :
    P ((N : ℤ), (k : ℤ)) x = -χ • x := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.pos.ne'
  set b : ℤ → V := fun j => P ((N : ℤ), j) x with hb
  have hqN : (q : ℂ) ^ (N : ℤ) = -1 := by rw [zpow_natCast, pow_eq_neg_one hN hq]
  have hrec : ∀ j, b (j + 1) + b (j - 1) = (2 : ℂ) • b j := fun j => by
    have e := apply_apply (hP ((N : ℤ), j) (0, 1)) x
    simp only [det, hx, map_smul, Prod.mk_add_mk, Prod.mk_sub_mk, mul_one, mul_zero, sub_zero,
      add_zero, zpow_neg, hqN, inv_neg, inv_one] at e
    simp only [hb]
    linear_combination (norm := module) e
  have haff : ∀ k : ℕ, b k = b 0 + (k : ℂ) • (b 1 - b 0) ∧
      b (k + 1) = b 0 + ((k : ℂ) + 1) • (b 1 - b 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have h := hrec (k + 1)
      rw [show ((k : ℤ) + 1 - 1) = k by ring, ih.1, ih.2] at h
      push_cast
      linear_combination (norm := module) h
  have h0 : b 0 = -χ • x := by simp [hb, hlon]
  have hd : b 1 - b 0 = 0 := by
    have h := (haff N).1
    have hNN : b N = -χ • x := by simp [hb, hdiag]
    rw [hNN, h0] at h
    rw [h0]
    exact (smul_eq_zero.1 (by linear_combination (norm := module) -(h : -χ • x = _) :
      (N : ℂ) • (b 1 - -χ • x) = 0)).resolve_left hN0
  have h := (haff k).1
  rw [hd, smul_zero, add_zero, h0] at h
  exact h

include hT hP hN hq hlon hdiag in
/-- The vector at an eigenvalue `-2`. -/
lemma exists_of_neg_two (hχ : χ ^ 2 ≠ 4) {x : V} (hx0 : x ≠ 0)
    (hx : P (0, 1) x = -(2 : ℂ) • x) :
    ∃ y : V, y ≠ 0 ∧ P (0, 1) y = -((q : ℂ) ^ 2 + (q : ℂ)⁻¹ ^ 2) • y ∧
      P (1, 1) y + ((q : ℂ)⁻¹ ^ 3) • P (1, 0) y = 0 := by
  have hq0 := q.ne_zero
  have hx' : P (0, 1) x = ((-1 : ℂ) + (-1)⁻¹) • x := by rw [hx]; norm_num
  by_cases hu : P (1, 1) x - ((-1 : ℂ) / q) • P (1, 0) x = 0
  swap
  · refine ⟨_, hu, (apply_raise hP hT (by norm_num) hx').trans ?_, ?_⟩
    · congr 1; field_simp; ring
    · have h := lower_raise hT hP (by norm_num) hx'
      rw [show ((1 : ℂ) - (-1) ^ 2) = 0 by norm_num, zero_mul, zero_smul] at h
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) h
  -- the first vector
  have ha1 : P (1, 1) x = -((q : ℂ)⁻¹) • P (1, 0) x := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) hu
  have hqN : (q : ℂ) ^ (N : ℤ) = -1 := by rw [zpow_natCast, pow_eq_neg_one hN hq]
  have hN1 : P ((N : ℤ), 1) x = -χ • x := by
    exact_mod_cast apply_N_natCast hP hN hq hlon hdiag hx 1
  have hN0 : P ((N : ℤ), 0) x = -χ • x := by simp [hlon]
  have hNm : P ((N : ℤ), -1) x = -χ • x := by
    have e := apply_apply (hP ((N : ℤ), 0) (0, 1)) x
    simp only [det, hx, map_smul, Prod.mk_add_mk, Prod.mk_sub_mk, mul_one, mul_zero, sub_zero,
      add_zero, zero_add, zero_sub, zpow_neg, hqN, inv_neg, inv_one, hN0, hN1] at e
    linear_combination (norm := module) e
  set w₁ := P (1, 0) x with hw₁
  set w₂ := P ((N : ℤ) - 1, 0) x with hw₂
  have h0 : P (0, 0) x = (2 : ℂ) • x := by
    rw [Prod.mk_zero_zero, apply_zero hT, two_smul]
    simp [two_smul]
  have hqN1 : (q : ℂ) ^ ((N : ℤ) - 1) = -(q : ℂ)⁻¹ := by
    rw [zpow_sub_one₀ hq0, hqN, neg_one_mul]
  have hqNp : (q : ℂ) ^ (1 - (N : ℤ)) = -(q : ℂ) := by
    rw [zpow_sub₀ hq0, zpow_one, hqN, div_neg, div_one]
  -- the two neighbours of the second vector
  have hB : P ((N : ℤ) - 1, 1) x = (q : ℂ) • w₂ ∧
      P ((N : ℤ) - 1, -1) x = (q : ℂ)⁻¹ • w₂ := by
    have r1 := apply_apply (hP (1, 0) ((N : ℤ), 1)) x
    have r2 := apply_apply (hP (1, 1) ((N : ℤ), 0)) x
    have r3 := apply_apply (hP ((N : ℤ) - 1, 0) (0, 1)) x
    have s1 : P (1 - (N : ℤ), -1) x = P ((N : ℤ) - 1, 1) x := by
      rw [← apply_neg hT (1 - (N : ℤ), -1)]
      simp
    have s2 : P (1 - (N : ℤ), 1) x = P ((N : ℤ) - 1, -1) x := by
      rw [← apply_neg hT (1 - (N : ℤ), 1)]
      simp
    simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, hN1, hN0, hx, map_smul, one_mul, zero_mul,
      mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_neg, zpow_one, zpow_neg,
      hqN, hqN1, inv_neg, inv_inv, inv_one, s1, s2, ha1, ← hw₁, ← hw₂] at r1 r2 r3
    rw [show (1 : ℤ) + (N : ℤ) = (N : ℤ) + 1 by ring] at r1 r2
    have e1 : P ((N : ℤ) - 1, -1) x = ((q : ℂ)⁻¹ ^ 2) • P ((N : ℤ) - 1, 1) x := by
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) r2 + (q : ℂ)⁻¹ • r1
    refine ⟨?_, ?_⟩
    · rw [e1] at r3
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        ((q : ℂ) / 2) • r3
    · rw [e1] at r3
      rw [e1]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        ((q : ℂ)⁻¹ / 2) • r3
  have hV₁ : P (0, 1) w₁ = -((q : ℂ) ^ 2 + (q : ℂ)⁻¹ ^ 2) • w₁ ∧
      P (0, 1) w₂ = -((q : ℂ) ^ 2 + (q : ℂ)⁻¹ ^ 2) • w₂ := by
    refine ⟨?_, ?_⟩
    · have r := apply_apply (hP (0, 1) (1, 0)) x
      have r' := apply_apply (hP (1, 0) (0, 1)) x
      have s : P (-1, 1) x = P (1, -1) x := by
        rw [← apply_neg hT (1, -1)]
        rfl
      simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, hx, map_smul] at r r'
      norm_num at r r'
      rw [s, ha1] at r
      rw [ha1] at r'
      rw [← hw₁] at r r'
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        r - ((q : ℂ) ^ 2) • r'
    · have r := apply_apply (hP (0, 1) ((N : ℤ) - 1, 0)) x
      have s : P (1 - (N : ℤ), 1) x = P ((N : ℤ) - 1, -1) x := by
        rw [← apply_neg hT (1 - (N : ℤ), 1)]
        simp
      simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, zero_mul, one_mul, sub_zero, zero_sub,
        add_zero, zero_add, neg_sub, hqNp, hqN1, s, hB.1, hB.2] at r
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) r
  have hU : P (1, 1) w₁ + ((q : ℂ)⁻¹ ^ 3) • P (1, 0) w₁ =
        (2 * ((q : ℂ)⁻¹ ^ 3 - q)) • x ∧
      P (1, 1) w₂ + ((q : ℂ)⁻¹ ^ 3) • P (1, 0) w₂ =
        (χ * ((q : ℂ) - (q : ℂ)⁻¹ ^ 3)) • x := by
    refine ⟨?_, ?_⟩
    · have r₁ := apply_apply (hP (1, 1) (1, 0)) x
      have r₀ := apply_apply (hP (1, 0) (1, 0)) x
      have r := apply_apply (hP (1, 0) (1, 1)) x
      have s : P (0, -1) x = P (0, 1) x := by
        rw [← apply_neg hT (0, 1)]
        rfl
      simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, ha1, map_smul] at r₁ r₀ r
      norm_num at r₁ r₀ r
      rw [h0] at r₀
      rw [s, hx, r₀] at r
      rw [hx] at r₁
      rw [hw₁, r₁, r₀]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        -((q : ℂ)⁻¹ ^ 2) • r
    · have r₁ := apply_apply (hP (1, 1) ((N : ℤ) - 1, 0)) x
      have r₀ := apply_apply (hP (1, 0) ((N : ℤ) - 1, 0)) x
      have r := apply_apply (hP (1, 0) ((N : ℤ) - 1, -1)) x
      simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, hB.2, map_smul, one_mul, zero_mul, mul_zero,
        mul_neg, mul_one, sub_zero, zero_sub, add_zero, zero_add, neg_neg, neg_sub, zpow_zero,
        one_smul, neg_zero, zpow_neg, zpow_one, hqNp, hqN1, hN0, hN1, hNm,
        add_sub_cancel, ← hw₂] at r₁ r₀ r
      rw [r₀] at r
      rw [r₁, r₀]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        ((q : ℂ)⁻¹ ^ 2) • r
  refine ⟨(2 : ℂ) • w₂ + χ • w₁, fun hw => hχ ?_, ?_, ?_⟩
  · -- dependent vectors give `χ ^ 2 = 4`
    set p : ℤ → V := fun n => P (n, 0) x with hp
    have hstep : ∀ n, P (1, 0) (p n) = p (n + 1) + p (n - 1) := fun n => by
      have e := apply_apply (hP (1, 0) (n, 0)) x
      have s : P (1 - n, 0) x = P (n - 1, 0) x := by
        rw [← apply_neg hT (1 - n, 0)]
        simp
      simp only [det, Prod.mk_add_mk, Prod.mk_sub_mk, mul_zero, zero_mul, sub_zero, add_zero,
        zpow_neg, zpow_zero, inv_one, one_smul, s] at e
      simpa [hp, add_comm] using e
    have key : ∀ n : ℕ, (2 : ℂ) • p ((N : ℤ) - n) + χ • p n = 0 ∧
        (2 : ℂ) • p ((N : ℤ) - (n + 1)) + χ • p (n + 1) = 0 := by
      intro n
      induction n with
      | zero =>
        refine ⟨?_, by simpa [hp] using hw⟩
        simp only [Nat.cast_zero, sub_zero, hp, hN0, h0]
        module
      | succ n ih =>
        refine ⟨by push_cast; exact ih.2, ?_⟩
        have h := congrArg (P (1, 0)) ih.2
        simp only [map_add, map_smul, map_zero, hstep, add_sub_cancel_right] at h
        rw [show (N : ℤ) - (n + 1) + 1 = N - n by ring] at h
        push_cast
        rw [show (N : ℤ) - ((n : ℤ) + 1 + 1) = N - (n + 1) - 1 by ring]
        linear_combination (norm := module) h - ih.1
    have h := (key N).1
    rw [sub_self, show p 0 = (2 : ℂ) • x from h0, show p (N : ℤ) = -χ • x from hN0] at h
    have : (4 - χ ^ 2) • x = 0 := by linear_combination (norm := module) h
    linear_combination -((smul_eq_zero.1 this).resolve_right hx0)
  · rw [map_add, map_smul, map_smul, hV₁.1, hV₁.2]
    module
  · simp only [map_add, map_smul]
    linear_combination (norm := module) (2 : ℂ) • hU.2 + χ • hU.1

include hT hP hN hq hlon hdiag in
/-- An eigenvalue `-q ^ (2 j) - q ^ (-2 j)` of `P (0, 1)` leads to the vector. -/
lemma exists_of_eigenvector (hχ : χ ^ 2 ≠ 4) (j : ℕ) {x : V} (hx0 : x ≠ 0)
    (hx : P (0, 1) x = -(((q : ℂ) ^ 2) ^ j + (((q : ℂ) ^ 2) ^ j)⁻¹) • x) :
    ∃ y : V, y ≠ 0 ∧ P (0, 1) y = -((q : ℂ) ^ 2 + (q : ℂ)⁻¹ ^ 2) • y ∧
      P (1, 1) y + ((q : ℂ)⁻¹ ^ 3) • P (1, 0) y = 0 := by
  have hq0 := q.ne_zero
  have hord : IsPrimitiveRoot ((q : ℂ) ^ 2) N :=
    IsPrimitiveRoot.pow (by have := hN.pos; omega) hq rfl
  have hone : ∀ i : ℕ, ((((q : ℂ) ^ 2) ^ i)) ^ 2 = 1 → ((q : ℂ) ^ 2) ^ i = 1 := fun i hi =>
    hord.pow_eq_one_iff_dvd _ |>.2 <| (Nat.Coprime.dvd_mul_left
      (Nat.coprime_two_right.2 hN)).1 (hord.pow_eq_one_iff_dvd _ |>.1 (by
        rwa [mul_comm, pow_mul]))
  induction j generalizing x with
  | zero => exact exists_of_neg_two hT hP hN hq hlon hdiag hχ hx0 (by rw [hx]; norm_num)
  | succ j ih =>
    set r := ((q : ℂ) ^ 2) ^ j with hr
    have hr0 : r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
    have hjs : ((q : ℂ) ^ 2) ^ (j + 1) = r * (q : ℂ) ^ 2 := pow_succ _ _
    by_cases h1 : ((q : ℂ) ^ 2) ^ (j + 1) = 1
    · exact exists_of_neg_two hT hP hN hq hlon hdiag hχ hx0 (by rw [hx, h1]; norm_num)
    have hl : (-(r * (q : ℂ) ^ 2)⁻¹) ≠ 0 :=
      neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hr0 (pow_ne_zero _ hq0)))
    have hx' : P (0, 1) x =
        (-(r * (q : ℂ) ^ 2)⁻¹ + (-(r * (q : ℂ) ^ 2)⁻¹)⁻¹) • x := by
      rw [hx, hjs, inv_neg, inv_inv]
      congr 1
      ring
    have hlq : -(r * (q : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ 2 = -r⁻¹ := by field_simp
    by_cases hu : P (1, 1) x - (-(r * (q : ℂ) ^ 2)⁻¹ / q) • P (1, 0) x = 0
    swap
    · refine ih hu ((apply_raise hP hT hl hx').trans ?_)
      rw [hlq, inv_neg, inv_inv]
      congr 1
      ring
    have hr1 : r = 1 := by
      have h := lower_raise hT hP hl hx'
      rw [hu, map_zero, map_zero, smul_zero, sub_zero, eq_comm, hlq, smul_eq_zero,
        or_iff_left hx0, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
      rcases h with h | h
      · refine absurd (hone (j + 1) ?_) h1
        rw [hjs]
        rw [neg_sq, inv_pow, eq_comm, inv_eq_one] at h
        exact h
      · refine hone j ?_
        rw [neg_sq, inv_pow, inv_inv, eq_comm] at h
        exact h
    rw [hjs, hr1, one_mul] at hx
    rw [hr1, one_mul] at hu
    refine ⟨x, hx0, by rw [hx, inv_pow], ?_⟩
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) hu

include hT hP hN hq hm hlon hdiag in
/-- At a point that is not central some non-zero vector satisfies the two relations of a solid
torus whose meridian is `(0, 1)`. -/
theorem exists_ne_zero_fillingRelations [Nontrivial V] (hχ : χ ^ 2 ≠ 4) :
    ∃ y : V, y ≠ 0 ∧ P (0, 1) y = -((q : ℂ) ^ 2 + (q : ℂ)⁻¹ ^ 2) • y ∧
      P (1, 1) y + ((q : ℂ)⁻¹ ^ 3) • P (1, 0) y = 0 := by
  classical
  set f : ℂ[X] := Chebyshev.C ℂ (N : ℤ) + Polynomial.C 2 with hf
  have hann : aeval (P (0, 1)) f = 0 := by
    rw [hf, map_add, aeval_C, ← hT N (0, 1) (isCoprime_one_right),
      show (N : ℤ) • ((0, 1) : ℤ × ℤ) = (0, (N : ℤ)) by simp, hm, neg_smul,
      Algebra.algebraMap_eq_smul_one, neg_add_cancel]
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  -- a factor of the annihilating polynomial has a kernel
  obtain ⟨z, hz, x, hx0, hx⟩ : ∃ z ∈ f.roots, ∃ x : V, x ≠ 0 ∧ P (0, 1) x = z • x := by
    have hf0 : f ≠ 0 := fun h => by
      have h2 := congrArg (Polynomial.eval 2) h
      simp [hf, Chebyshev.C_eval_two] at h2
    by_contra hno
    push Not at hno
    have hinj : ∀ s : Multiset ℂ, (∀ z ∈ s, z ∈ f.roots) →
        ∀ x : V, aeval (P (0, 1)) (s.map fun z => X - Polynomial.C z).prod x = 0 → x = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _ x hx; simpa using hx
      | cons z s ihs =>
        intro hs x hx
        refine ihs (fun w hw => hs w (Multiset.mem_cons_of_mem hw)) x ?_
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at hx
        by_contra h
        refine hno z (hs z (Multiset.mem_cons_self _ _)) _ h ?_
        simpa [sub_eq_zero] using hx
    refine hy (hinj f.roots (fun _ h => h) y ?_)
    have h := LinearMap.congr_fun hann y
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f)
      (IsAlgClosed.splits f).natDegree_eq_card_roots.symm, map_mul, aeval_C] at h
    simpa [Algebra.algebraMap_eq_smul_one, Polynomial.leadingCoeff_ne_zero.2 hf0] using h
  obtain ⟨l, hl0, rfl⟩ : ∃ l : ℂ, l ≠ 0 ∧ z = l + l⁻¹ := by
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_eval₂_eq_zero (RingHom.id ℂ)
      (X ^ 2 - Polynomial.C z * X + 1) (by
        rw [show (X ^ 2 - Polynomial.C z * X + 1 : ℂ[X]).degree = 2 by compute_degree!]
        decide)
    simp only [eval₂_id, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hl
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl
    refine ⟨l, hl0, ?_⟩
    field_simp
    linear_combination -hl
  have hlN : l ^ N = -1 := by
    have h := (Polynomial.mem_roots'.1 hz).2
    rw [Polynomial.IsRoot, hf, eval_add, eval_C,
      SkewCommModel.eval_C_add_inv hl0 N] at h
    have hp : l ^ N ≠ 0 := pow_ne_zero _ hl0
    field_simp at h
    have : (l ^ N + 1) ^ 2 = 0 := by linear_combination h
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.1 this)
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨j, -, hj⟩ := (IsPrimitiveRoot.pow (by have := hN.pos; omega) hq rfl :
    IsPrimitiveRoot ((q : ℂ) ^ 2) N).eq_pow_of_pow_eq_one
      (show (-l) ^ N = 1 by rw [hN.neg_pow, hlN, neg_neg])
  refine exists_of_eigenvector hT hP hN hq hlon hdiag hχ j hx0 (hx.trans ?_)
  rw [hj, inv_neg]
  congr 1
  ring

end Canon.ProductToSum

namespace Canon.Skein.Torus

open MulOpposite

variable {A : ℂˣ} {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Let the skein algebra of the torus act on `W` and let a non-zero space `Φ` of functionals be
stable under the action, with `(0, N)`, `(N, 0)` and `(N, N)` acting on it by `-2`, `-χ` and
`-χ`. If `χ ^ 2 ≠ 4` some non-zero functional in `Φ` satisfies the two relations of the filling
with meridian `(0, 1)`. -/
theorem exists_functional_fillingRelations (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (act : SkeinAlgebra orientation ℂ A →ₐ[ℂ] Module.End ℂ W) (Φ : Submodule ℂ (W →ₗ[ℂ] ℂ))
    (hne : Φ ≠ ⊥) (hinv : ∀ φ ∈ Φ, ∀ y, φ ∘ₗ act y ∈ Φ) {χ : ℂ} (hχ : χ ^ 2 ≠ 4)
    (hm : ∀ φ ∈ Φ, φ ∘ₗ act (threaded A 0 N) = -(2 : ℂ) • φ)
    (hlon : ∀ φ ∈ Φ, φ ∘ₗ act (threaded A N 0) = -χ • φ)
    (hdiag : ∀ φ ∈ Φ, φ ∘ₗ act (threaded A N N) = -χ • φ) :
    ∃ ψ ∈ Φ, ψ ≠ 0 ∧
      (∀ w, ψ (act (threaded A 0 1) w) = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * ψ w) ∧
      ∀ w, ψ (act (threaded A 1 1) w) = -(A : ℂ) ^ 3 * ψ (act (threaded A 1 0) w) := by
  let R : (SkeinAlgebra orientation ℂ A)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ Φ :=
    AlgHom.ofLinearMap
      { toFun := fun y => LinearMap.restrict (LinearMap.lcomp ℂ ℂ (act y.unop))
          fun φ hφ => hinv φ hφ _
        map_add' := fun y z => LinearMap.ext fun φ => Subtype.ext <| LinearMap.ext fun w => by
          show (φ : W →ₗ[ℂ] ℂ) (act (y.unop + z.unop) w) =
            (φ : W →ₗ[ℂ] ℂ) (act y.unop w) + (φ : W →ₗ[ℂ] ℂ) (act z.unop w)
          simp
        map_smul' := fun c y => LinearMap.ext fun φ => Subtype.ext <| LinearMap.ext fun w => by
          show (φ : W →ₗ[ℂ] ℂ) (act (c • y.unop) w) = c * (φ : W →ₗ[ℂ] ℂ) (act y.unop w)
          simp }
      (LinearMap.ext fun φ => Subtype.ext <| LinearMap.ext fun w => by
        show (φ : W →ₗ[ℂ] ℂ) (act 1 w) = (φ : W →ₗ[ℂ] ℂ) w
        simp)
      (fun y z => LinearMap.ext fun φ => Subtype.ext <| LinearMap.ext fun w => by
        show (φ : W →ₗ[ℂ] ℂ) (act (z.unop * y.unop) w) =
          (φ : W →ₗ[ℂ] ℂ) (act z.unop (act y.unop w))
        simp)
  have hR : ∀ y (φ : Φ), ((R (op y) φ : Φ) : W →ₗ[ℂ] ℂ) = (φ : W →ₗ[ℂ] ℂ) ∘ₗ act y :=
    fun _ _ => rfl
  let P : ℤ × ℤ → Module.End ℂ Φ := fun v => R (op (threaded A v.1 v.2))
  have hT : ProductToSum.IsThreaded ℂ P := fun n x hx => by
    show R (op (threaded A (n • x).1 (n • x).2)) = aeval (R (op (threaded A x.1 x.2))) _
    rw [show threaded A (n • x).1 (n • x).2 = aeval (threaded A x.1 x.2) (Chebyshev.C ℂ n) from
      isThreaded_threaded A n x hx, aeval_algHom_apply]
    congr 1
    induction Chebyshev.C ℂ n using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, op_add, hf, hg]
    | monomial k c =>
      simp [aeval_monomial, Algebra.algebraMap_eq_smul_one]
  have hP : ∀ v w, ProductToSum.Holds A⁻¹ P v w := fun v w => by
    show R (op (threaded A v.1 v.2)) * R (op (threaded A w.1 w.2)) = _
    rw [← map_mul, ← op_mul, threaded_mul_threaded, op_add, op_smul, op_smul, map_add, map_smul,
      map_smul]
    have e : threaded A (w.1 - v.1) (w.2 - v.2) = threaded A (v.1 - w.1) (v.2 - w.2) := by
      rw [← threaded_neg, neg_sub, neg_sub]
    simp only [P, ProductToSum.det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, e,
      add_comm w.1 v.1, add_comm w.2 v.2, inv_zpow']
    congr 4 <;> ring
  have : Nontrivial Φ := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨⟨ψ, hψΦ⟩, hψ, h₁, h₂⟩ := ProductToSum.exists_ne_zero_fillingRelations (q := A⁻¹) hT hP
    hN (by simpa using hA.inv) (LinearMap.ext fun φ => Subtype.ext (hm φ φ.2))
    (LinearMap.ext fun φ => Subtype.ext (hlon φ φ.2))
    (LinearMap.ext fun φ => Subtype.ext (hdiag φ φ.2)) hχ
  refine ⟨ψ, hψΦ, fun h => hψ (Subtype.ext h), fun w => ?_, fun w => ?_⟩
  · have h : ψ (act (threaded A 0 1) w) = _ :=
      LinearMap.congr_fun (congrArg Subtype.val h₁) w
    rw [h]
    show -(((A⁻¹ : ℂˣ) : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ)⁻¹ ^ 2) * ψ w = _
    rw [Units.val_inv_eq_inv_val, inv_inv]
    ring
  · have h : ψ (act (threaded A 1 1) w) +
        ((A⁻¹ : ℂˣ) : ℂ)⁻¹ ^ 3 * ψ (act (threaded A 1 0) w) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val h₂) w
    simp only [Units.val_inv_eq_inv_val, inv_inv] at h
    linear_combination h

end Canon.Skein.Torus

end
