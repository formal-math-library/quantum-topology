/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesRep.Rep
import Canon.Published.JonesRep.Sectors
import Canon.Published3.JonesApproximation.PathModel

/-!
# Tests for the unitary path model representation and the state of a plat closure

* The matrix of a braid word is the product, along the word, of the braid matrices of its positive
  letters and of the conjugate transposes of those of its negative letters (`sector_word`).
* The product of the Temperley–Lieb generators `E_1 E_3 ⋯ E_{2n-1}` is `d^n` times the projection to
  the state of the plat closure (`prod_tl`).
* A braid generator that twists a cap of the plat closure multiplies the state by `-A³`, the factor
  of a curl in the Kauffman bracket (`sector_row`).
-/

namespace Published3

namespace PathModelSanity

open Braid JonesRep PathModel
open Published.JonesRep (sector)

variable {r n ℓ : ℕ}

/-- The matrix of a braid word is the product of the braid matrices of its positive letters and of
the conjugate transposes of those of its negative letters, in the order of the word. -/
theorem sector_word (w : List (Fin (n - 1) × Bool)) :
    (sector r n ℓ (BraidGroup.mk n (FreeGroup.mk w)) : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) =
      (w.map fun x => if x.2 then braidMatrix r n ℓ x.1
        else (braidMatrix r n ℓ x.1).conjTranspose).prod := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  | cons x w ih =>
    have e : (FreeGroup.mk (x :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [x] * FreeGroup.mk w := by simp
    rw [e, map_mul, map_mul, Matrix.UnitaryGroup.mul_val, ih, List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b with
    | true => exact sectorHom_σ i
    | false =>
      have e' : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
      rw [e', map_inv, map_inv]
      exact congrArg Matrix.conjTranspose (sectorHom_σ i)

/-- In the row of a walk that is at the vertex `1` after `i` steps, a Temperley–Lieb generator has
at most one entry different from zero: the loop value `d = 2 cos(π/r)` on the diagonal, when the
walk is back at `1` after `i + 2` steps. -/
theorem tl_row (i : Fin (n - 1)) {p : Path r n ℓ} (hp : p.vertex i = 1) (q : Path r n ℓ) :
    tl r n ℓ i p q = if p = q ∧ p.vertex (i + 2) = 1 then 2 * Real.cos (Real.pi / r) else 0 := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have next : ∀ s : Path r n ℓ, s.vertex i = 1 → s.vertex (i + 1) = 2 := fun s hs => by
    have h1 := s.step (k := i) (by omega)
    have h2 := s.val_ne_zero ⟨i + 1, by omega⟩
    rw [s.vertex_eq (by omega)] at hs ⊢
    omega
  have hd : weight r 2 / weight r 1 = 2 * Real.cos (Real.pi / r) := by
    have h1 : (1 : ℕ) < r := by
      have := p.val_lt ⟨i, by omega⟩
      rw [p.vertex_eq (by omega)] at hp
      omega
    have h : weight r 2 = 2 * Real.cos (Real.pi / r) * weight r 1 := by
      have h := weight_add r 0
      rwa [weight_zero, zero_add] at h
    rw [h, mul_div_cancel_right₀ _ (weight_pos one_ne_zero h1).ne']
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · have hqi : q.vertex i = 1 := by
      rw [p.vertex_eq (by omega), h _ (by simp)] at hp
      rwa [q.vertex_eq (by omega)]
    have hpq : p = q := Subtype.ext (funext fun j => by
      by_cases hj : (j : ℕ) = i + 1
      · have e := (next p hp).trans (next q hqi).symm
        rw [q.vertex_eq (by omega), p.vertex_eq (by omega)] at e
        rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
        exact Fin.ext e
      · exact h j hj)
    subst hpq
    by_cases h2 : p.vertex (i + 2) = 1
    · rw [if_pos ⟨rfl, h2⟩, tl_diag i p (hp.trans h2.symm), hp, next p hp, hd]
    · rw [if_neg fun hh => h2 hh.2, tl_eq_zero_of_vertex_ne]
      rw [hp]
      exact Ne.symm h2
  · rw [if_neg fun hh => h fun j _ => by rw [hh.1]]
    exact if_neg fun hh => h hh.1

/-- A walk of `2n` steps that is at the vertex `1` after every even number of steps is the walk of
the plat closure. -/
theorem eq_platWalk (h : 3 ≤ r) {p : Path r (2 * n) 1} (hp : ∀ j ≤ n, p.vertex (2 * j) = 1) :
    p = platWalk h n := by
  refine Subtype.ext (funext fun j => Fin.ext ?_)
  show (p.1 j : ℕ) = ((if (j : ℕ) % 2 = 0 then ⟨1, _⟩ else ⟨2, _⟩ : Fin r) : ℕ)
  rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with e | e
  · rw [if_pos e]
    have h1 := hp (j / 2) (by omega)
    rw [show 2 * ((j : ℕ) / 2) = j by omega, p.vertex_eq j.isLt] at h1
    exact h1
  · rw [if_neg (by omega)]
    have h1 := hp (j / 2) (by omega)
    rw [show 2 * ((j : ℕ) / 2) = j - 1 by omega, p.vertex_eq (by omega)] at h1
    have h2 := p.step (k := j - 1) (by omega)
    have h3 := p.val_ne_zero j
    have h4 : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (2 * n + 1)) = j := Fin.ext (by simp; omega)
    rw [h4] at h2
    show (p.1 j : ℕ) = 2
    omega

/-- The vertices of the walk of the plat closure. -/
theorem vertex_platWalk (h : 3 ≤ r) {j : ℕ} (hj : j ≤ n) : (platWalk h n).vertex (2 * j) = 1 := by
  rw [Path.vertex_eq _ (by omega)]
  simp [platWalk]

/-- The product `E_1 E_3 ⋯ E_{2k-1}` of the first `k` Temperley–Lieb generators with an odd number,
for `k ≤ n` on `2n` strands. -/
noncomputable def capProduct (r n : ℕ) : ∀ k : ℕ, k ≤ n →
    Matrix (Path r (2 * n) 1) (Path r (2 * n) 1) ℝ
  | 0, _ => 1
  | k + 1, h => capProduct r n k (by omega) * tl r (2 * n) 1 ⟨2 * k, by omega⟩

/-- The entries of the product of the first `k` generators. -/
theorem capProduct_apply (k : ℕ) (hk : k ≤ n) (p q : Path r (2 * n) 1) :
    capProduct r n k hk p q = if p = q ∧ ∀ j ≤ k, p.vertex (2 * j) = 1 then
      (2 * Real.cos (Real.pi / r)) ^ k else 0 := by
  induction k generalizing q with
  | zero =>
    have h0 : ∀ j ≤ 0, p.vertex (2 * j) = 1 := fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Path.vertex_eq _ (by omega)]
      exact p.2.1
    rw [capProduct, Matrix.one_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos ⟨h, h0⟩, pow_zero]
    · rw [if_neg h, if_neg fun hh => h hh.1]
  | succ k ih =>
    rw [capProduct, Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [ih (by omega)]
      by_cases h : ∀ j ≤ k, p.vertex (2 * j) = 1
      · rw [if_pos ⟨rfl, h⟩, tl_row _ (h k le_rfl)]
        have e : (∀ j ≤ k + 1, p.vertex (2 * j) = 1) ↔ p.vertex (2 * k + 2) = 1 :=
          ⟨fun hh => hh (k + 1) le_rfl, fun hh j hj => by
            rcases Nat.lt_or_ge k j with h' | h'
            · obtain rfl : j = k + 1 := by omega
              exact hh
            · exact h j h'⟩
        simp only [e]
        rw [mul_ite, mul_zero, pow_succ]
      · rw [if_neg fun hh => h hh.2, zero_mul, if_neg fun hh => h fun j hj => hh.2 j (by omega)]
    · intro x _ hx
      rw [ih (by omega), if_neg fun hh => hx hh.1.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **Claim 3.8 of Aharonov, Jones and Landau.**  The product `E_1 E_3 ⋯ E_{2n-1}`, the picture of
`n` caps above `n` cups, is `d^n` times the projection to the state of the plat closure. -/
theorem prod_tl (h : 3 ≤ r) (n : ℕ) :
    capProduct r n n le_rfl =
      (2 * Real.cos (Real.pi / r)) ^ n • Matrix.single (platWalk h n) (platWalk h n) 1 := by
  ext p q
  rw [capProduct_apply, Matrix.smul_apply, Matrix.single_apply]
  by_cases hp : ∀ j ≤ n, p.vertex (2 * j) = 1
  · obtain rfl := eq_platWalk h hp
    by_cases hq : platWalk h n = q
    · rw [if_pos ⟨hq, hp⟩, if_pos ⟨rfl, hq⟩, smul_eq_mul, mul_one]
    · rw [if_neg fun hh => hq hh.1, if_neg fun hh => hq hh.2, smul_zero]
  · rw [if_neg fun hh => hp hh.2, if_neg, smul_zero]
    rintro ⟨rfl, -⟩
    exact hp fun j hj => vertex_platWalk h hj

/-- **A curl.**  The Artin generator that exchanges the two strands of a cap of the plat closure
multiplies the state of the closure by `-A³`. -/
theorem sector_row (h : 3 ≤ r) {j : ℕ} (hj : j < n) :
    (sector r (2 * n) 1 (BraidGroup.σ ⟨2 * j, by omega⟩) : Matrix _ _ ℂ) (platWalk h n) =
      Pi.single (platWalk h n) (-kauffmanA r ^ 3) := by
  funext q
  have e : (sector r (2 * n) 1 (BraidGroup.σ ⟨2 * j, by omega⟩) :
      Matrix (Path r (2 * n) 1) (Path r (2 * n) 1) ℂ) = braidMatrix r (2 * n) 1 ⟨2 * j, by omega⟩ :=
    sectorHom_σ _
  have hA := kauffmanA_ne_zero r
  have hd := kauffmanA_sq_add_inv_sq r
  rw [e, braidMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    tl_row _ (vertex_platWalk h hj.le), Matrix.one_apply]
  have h2 : (platWalk h n).vertex (2 * j + 2) = 1 := vertex_platWalk h (j := j + 1) hj
  by_cases hq : platWalk h n = q
  · subst hq
    rw [if_pos ⟨rfl, h2⟩, if_pos rfl, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
      show ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) = -(kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) by
        rw [hd, neg_neg]]
    field_simp
    ring
  · rw [if_neg fun hh => hq hh.1, if_neg hq, Pi.single_eq_of_ne (Ne.symm hq)]
    simp

end PathModelSanity

end Published3
