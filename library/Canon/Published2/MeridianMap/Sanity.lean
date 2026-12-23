/-
Tests for the eigenvalues of the meridian map.
-/
import Canon.Published2.MeridianMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the eigenvalues of the meridian map

The value of a circle for the empty diagrams, the effect of one more cell, the two symmetries, the
value for `v = s^(-N)`, which is a character of `gl_N`, and the eigenvalues are different for
different diagrams.
-/

namespace Published2.MeridianMap.Sanity

variable {K : Type*} [Field K] (v s : Kˣ) (lam mu : YoungDiagram)

/-- At the empty link the meridian is a circle that bounds a disc. -/
theorem empty : eigenvalue v s ⊥ ⊥ = ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) := by
  simp [eigenvalue]

/-- One more cell of the first diagram adds `v⁻¹ (s - s⁻¹)` times a power of `s`. -/
theorem add_cell (lam' : YoungDiagram) (i j : ℕ) (h : (i, j) ∉ lam.cells)
    (h' : lam'.cells = insert (i, j) lam.cells) :
    eigenvalue v s lam' mu = eigenvalue v s lam mu +
      (v : K)⁻¹ * ((s : K) - (s : K)⁻¹) * (s : K) ^ (2 * ((j : ℤ) - i)) := by
  rw [eigenvalue, eigenvalue, h', Finset.sum_insert h]
  ring

/-- The mirror image exchanges the two diagrams. -/
theorem mirror : eigenvalue v⁻¹ s⁻¹ lam mu = eigenvalue v s mu lam := by
  have h : ((v : K) - (v : K)⁻¹) / ((s : K)⁻¹ - s) = ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) := by
    rw [← neg_sub, ← neg_sub (s : K), neg_div_neg_eq]
  simp only [eigenvalue, Units.val_inv_eq_inv_val, inv_inv, inv_zpow', h]
  simp only [neg_mul, neg_neg]
  ring

/-- Replacing `s` by `-s⁻¹` transposes both diagrams. -/
theorem transpose : eigenvalue v (-s⁻¹) lam mu = eigenvalue v s lam.transpose mu.transpose := by
  have h : ∀ (nu : YoungDiagram) (f : ℕ × ℕ → K),
      ∑ x ∈ nu.transpose.cells, f x = ∑ x ∈ nu.cells, f x.swap := fun nu f => by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp
  have hp : ∀ m : ℤ, (-(s : K)⁻¹) ^ (2 * m) = (s : K) ^ (2 * -m) := fun m => by
    rw [(even_two_mul m).neg_zpow, inv_zpow', mul_neg]
  have hp' : ∀ m : ℤ, (-(s : K)⁻¹) ^ (-2 * m) = (s : K) ^ (-2 * -m) := fun m => by
    rw [show -2 * m = 2 * -m by ring, hp]
    congr 1
    ring
  have hd : -(s : K)⁻¹ - (-(s : K)⁻¹)⁻¹ = (s : K) - (s : K)⁻¹ := by
    rw [inv_neg, inv_inv]
    ring
  simp only [eigenvalue, Units.val_neg, Units.val_inv_eq_inv_val, h, hp, hp', hd, Prod.fst_swap,
    Prod.snd_swap, neg_sub]

/-- A sum over the cells, row by row. -/
private theorem sum_cells {N : ℕ} (hN : lam.colLen 0 ≤ N) (f : ℕ × ℕ → K) :
    ∑ x ∈ lam.cells, f x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (lam.rowLen i), f (i, j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N) (g := Prod.fst)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ x ∈ lam.row i, f x = _
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  · rintro ⟨i, j⟩ h
    have h0 : (i, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le j) ((lam.mem_cells _).1 h)
    exact Finset.mem_range.2 ((YoungDiagram.mem_iff_lt_colLen.1 h0).trans_le hN)

/-- For `v = s^(-N)` and at most `N` rows the eigenvalue is the sum of the `N` powers
`s^(2 (λ_i - i) + N - 1)`, the character of the vector representation of `gl_N`. -/
theorem special (N : ℕ) (hs : (s : K) - (s : K)⁻¹ ≠ 0) (hN : lam.colLen 0 ≤ N) :
    eigenvalue (s ^ (-N : ℤ)) s lam ⊥ =
      ∑ i ∈ Finset.range N, (s : K) ^ (2 * ((lam.rowLen i : ℤ) - i) + N - 1) := by
  have h0 : (s : K) ≠ 0 := s.ne_zero
  have hrow : ∀ (i m : ℕ), ((s : K) - (s : K)⁻¹) * ∑ j ∈ Finset.range m,
      (s : K) ^ (2 * ((j : ℤ) - i)) =
      (s : K) ^ (2 * ((m : ℤ) - i) - 1) - (s : K) ^ (2 * (-(i : ℤ)) - 1) := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, ← zpow_one_add₀ h0, ← zpow_neg_one,
        ← zpow_add₀ h0]
      push_cast
      ring_nf
  have htel : ∀ m : ℕ, (∑ i ∈ Finset.range m, (s : K) ^ (-2 * (i : ℤ) + N - 1)) *
      ((s : K) - (s : K)⁻¹) = (s : K) ^ (N : ℤ) - (s : K) ^ (N - 2 * m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, ← zpow_add_one₀ h0, ← zpow_neg_one,
        ← zpow_add₀ h0]
      push_cast
      ring_nf
  have hlast : ((s : K) ^ (N : ℤ) - (s : K) ^ (-N : ℤ)) / ((s : K) - (s : K)⁻¹) =
      ∑ i ∈ Finset.range N, (s : K) ^ (-2 * (i : ℤ) + N - 1) := by
    rw [div_eq_iff hs, htel]
    ring_nf
  simp only [eigenvalue, Units.val_zpow_eq_zpow_val, ← zpow_neg, neg_neg, YoungDiagram.cells_bot,
    Finset.sum_empty, mul_zero, sub_zero]
  rw [hlast, sum_cells lam hN, mul_left_comm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow, mul_sub, ← zpow_add₀ h0, ← zpow_add₀ h0]
  ring_nf

/-- A cell of one diagram lies in another that has at least as many cells of each content. -/
private theorem mem_of_card_le {lam lam' : YoungDiagram}
    (h : ∀ c : ℤ, (lam.cells.filter fun x => (x.2 : ℤ) - x.1 = c).card ≤
      (lam'.cells.filter fun x => (x.2 : ℤ) - x.1 = c).card) {i j : ℕ} (hij : (i, j) ∈ lam) :
    (i, j) ∈ lam' := by
  by_contra hn
  have h₁ : Finset.range (min i j + 1) ⊆
      (lam.cells.filter fun x => (x.2 : ℤ) - x.1 = (j : ℤ) - i).image fun x => min x.1 x.2 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    refine Finset.mem_image.2 ⟨(i - (min i j - m), j - (min i j - m)),
      Finset.mem_filter.2 ⟨lam.up_left_mem (by omega) (by omega) hij, ?_⟩, ?_⟩ <;>
    · dsimp only
      omega
  have h₂ : (lam'.cells.filter fun x => (x.2 : ℤ) - x.1 = (j : ℤ) - i).card ≤ min i j := by
    rw [← Finset.card_range (min i j)]
    refine Finset.card_le_card_of_injOn (fun x => min x.1 x.2) ?_ ?_
    · rintro ⟨a, b⟩ hx
      obtain ⟨hx, hc⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      by_contra hlt
      dsimp only at hc hlt
      exact hn (lam'.up_left_mem (by omega) (by omega) hx)
    · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' hmin
      have hc := (Finset.mem_filter.1 hx).2
      have hc' := (Finset.mem_filter.1 hx').2
      dsimp only at hc hc' hmin
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have h₃ := (Finset.card_le_card h₁).trans Finset.card_image_le
  rw [Finset.card_range] at h₃
  have h₄ := h ((j : ℤ) - i)
  omega

/-- The exponents of `v` and `s` in the sum over the cells, with their coefficients. -/
private noncomputable def coefficients : ℤ × ℤ →₀ ℤ :=
  ∑ x ∈ lam.cells, Finsupp.single (-1, 2 * ((x.2 : ℤ) - x.1)) 1 -
    ∑ x ∈ mu.cells, Finsupp.single (1, -2 * ((x.2 : ℤ) - x.1)) 1

/-- The coefficients count the cells with a given content. -/
private theorem coefficients_apply (c : ℤ) :
    coefficients lam mu (-1, 2 * c) = (lam.cells.filter fun x => (x.2 : ℤ) - x.1 = c).card ∧
      coefficients lam mu (1, -2 * c) =
        -((mu.cells.filter fun x => (x.2 : ℤ) - x.1 = c).card : ℤ) := by
  simp [coefficients, Finsupp.single_apply, Finset.sum_boole]

/-- The eigenvalues of different pairs of diagrams are different, when `v` and `s` satisfy no
polynomial relation. -/
theorem injective (hvs : LinearIndependent ℤ fun p : ℤ × ℤ => (v : K) ^ p.1 * (s : K) ^ p.2)
    {lam mu lam' mu' : YoungDiagram} (h : eigenvalue v s lam mu = eigenvalue v s lam' mu') :
    lam = lam' ∧ mu = mu' := by
  have hs : (s : K) - (s : K)⁻¹ ≠ 0 := fun h0 =>
    hvs.injective.ne (show ((0, 1) : ℤ × ℤ) ≠ (0, -1) by decide) (by simpa using sub_eq_zero.1 h0)
  have hsum : ∀ lam mu : YoungDiagram, Finsupp.linearCombination ℤ
      (fun p : ℤ × ℤ => (v : K) ^ p.1 * (s : K) ^ p.2) (coefficients lam mu) =
      (v : K)⁻¹ * ∑ x ∈ lam.cells, (s : K) ^ (2 * ((x.2 : ℤ) - x.1)) -
        v * ∑ x ∈ mu.cells, (s : K) ^ (-2 * ((x.2 : ℤ) - x.1)) := fun lam mu => by
    simp [coefficients, Finset.mul_sum]
  have hc : coefficients lam mu = coefficients lam' mu' := by
    apply hvs
    rw [hsum, hsum]
    exact mul_left_cancel₀ hs (add_right_cancel h)
  have h₁ := fun c => (coefficients_apply lam mu c).1.symm.trans
    ((DFunLike.congr_fun hc _).trans (coefficients_apply lam' mu' c).1)
  have h₂ := fun c => (coefficients_apply lam mu c).2.symm.trans
    ((DFunLike.congr_fun hc _).trans (coefficients_apply lam' mu' c).2)
  constructor
  · ext ⟨i, j⟩
    exact ⟨mem_of_card_le fun c => (Nat.cast_inj.1 (h₁ c)).le,
      mem_of_card_le fun c => (Nat.cast_inj.1 (h₁ c)).ge⟩
  · ext ⟨i, j⟩
    exact ⟨mem_of_card_le fun c => (Nat.cast_inj.1 (neg_inj.1 (h₂ c))).le,
      mem_of_card_le fun c => (Nat.cast_inj.1 (neg_inj.1 (h₂ c))).ge⟩

end Published2.MeridianMap.Sanity
