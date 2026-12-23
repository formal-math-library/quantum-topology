/-
Tests for linear lattices and their embeddings.
-/
import Canon.Lemmas.Greene.StringLattice
import Canon.Published3.Lisca.ContinuedFraction.Sanity
import Canon.Published3.Lisca.LinearLattice

/-!
# Tests for linear lattices

The inner product of a linear lattice is positive definite when the weights are at least two, and
its determinant is the numerator of the continued fraction of the weights.  A lattice that embeds in
the standard lattice of the same rank has a square as its determinant.  The weights `2, 2, 2` and
the weight `4` give lattices that embed, in accordance with the lens spaces `L(4, 3)` and `L(4, 1)`,
which bound rational balls; the weight `2` gives one that does not.
-/

namespace Published3

namespace Lisca

namespace LinearLatticeSanity

open Matrix

/-- Value. The inner products of the generators. -/
theorem linearLattice_apply {n : ℕ} (a : Fin n → ℤ) (i j : Fin n) : linearLattice a i j =
    if i = j then a i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp only [linearLattice, Plumbing.Graph.linkingMatrix, neg_apply, of_apply,
    SimpleGraph.pathGraph_adj, Pi.neg_apply]
  split_ifs <;> simp

/-- Value. The linear lattice with the weights `2`, `3` and `5`. -/
theorem linearLattice_two_three_five :
    linearLattice ![2, 3, 5] = !![2, -1, 0; -1, 3, -1; 0, -1, 5] := by
  ext i j
  rw [linearLattice_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Property. The determinant is the numerator of the continued fraction of the weights. -/
theorem det_linearLattice {l : List ℤ} (hl : l ≠ []) (h : ∀ a ∈ l, 2 ≤ a) :
    (linearLattice l.get).det = (negContFrac l).num := by
  rw [(ContinuedFractionSanity.num_den_negContFrac hl h).1, ← Greene.det_chainMatrix]
  congr 1
  ext i j
  rw [linearLattice_apply, Greene.chainMatrix, of_apply]

/-- The norm of a vector, by its first coordinate. -/
theorem norm_succ {n : ℕ} (a x : Fin (n + 2) → ℤ) : x ⬝ᵥ linearLattice a *ᵥ x =
    a 0 * x 0 ^ 2 - 2 * (x 0 * x 1) +
      Fin.tail x ⬝ᵥ linearLattice (Fin.tail a) *ᵥ Fin.tail x := by
  have h0 : linearLattice a 0 0 = a 0 := by simp [linearLattice_apply]
  have h1 : ∀ j : Fin (n + 1), linearLattice a 0 j.succ = if j = 0 then -1 else 0 := by
    intro j
    rw [linearLattice_apply, if_neg (Fin.succ_ne_zero j).symm]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_zero]; omega) rfl rfl
  have h2 : ∀ j : Fin (n + 1), linearLattice a j.succ 0 = if j = 0 then -1 else 0 := by
    intro j
    rw [linearLattice_apply, if_neg (Fin.succ_ne_zero j)]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_zero]; omega) rfl rfl
  have h3 : ∀ i j : Fin (n + 1),
      linearLattice a i.succ j.succ = linearLattice (Fin.tail a) i j := by
    intro i j
    simp [linearLattice_apply, Fin.tail]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ (n := n + 1), h0, h1, h2, h3, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.tail]
  rw [Fin.succ_zero_eq_one]
  ring

/-- Property. For weights that are at least `2` the inner product is positive definite. -/
theorem linearLattice_pos {n : ℕ} {a x : Fin n → ℤ} (ha : ∀ i, 2 ≤ a i) (hx : x ≠ 0) :
    0 < x ⬝ᵥ linearLattice a *ᵥ x := by
  rcases n with _ | n
  · exact absurd (Subsingleton.elim x 0) hx
  suffices h : x 0 ^ 2 ≤ x ⬝ᵥ linearLattice a *ᵥ x ∧ 0 < x ⬝ᵥ linearLattice a *ᵥ x from h.2
  induction n with
  | zero =>
    have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    have h1 : x ⬝ᵥ linearLattice a *ᵥ x = a 0 * x 0 ^ 2 := by
      simp [dotProduct, mulVec, linearLattice_apply]
      ring
    have h2 := ha 0
    have h3 : 0 < x 0 ^ 2 := by positivity
    constructor <;> nlinarith
  | succ n ih =>
    have ha0 := mul_le_mul_of_nonneg_right (ha 0) (sq_nonneg (x 0))
    rw [norm_succ]
    by_cases ht : Fin.tail x = 0
    · have hx1 : x 1 = 0 := congrFun ht 0
      have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => Fin.cases h (fun j => congrFun ht j) i)
      have h3 : 0 < x 0 ^ 2 := by positivity
      rw [ht, hx1]
      simp only [mul_zero, sub_zero, zero_dotProduct, add_zero]
      constructor <;> linarith
    · obtain ⟨h2, h3⟩ := ih (a := Fin.tail a) (x := Fin.tail x) (fun i => ha _) ht
      have h1 : Fin.tail x 0 = x 1 := rfl
      rw [h1] at h2
      have h4 := sq_nonneg (x 0 - x 1)
      refine ⟨by nlinarith, ?_⟩
      rcases eq_or_ne (x 0) 0 with h | h
      · rw [h]
        simpa using h3
      · have : 0 < x 0 ^ 2 := by positivity
        nlinarith

/-- Property. A lattice with a positive definite inner product embeds in the standard lattice
exactly when there are vectors in that lattice with the same inner products as its generators. -/
theorem embedsInStandard_iff {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (m : ℕ)
    (hG : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ G *ᵥ x) :
    EmbedsInStandard G m ↔ ∃ v : Fin n → Fin m → ℤ, ∀ i j, v i ⬝ᵥ v j = G i j := by
  constructor
  · rintro ⟨f, -, hf⟩
    exact ⟨fun i => f (Pi.single i 1), fun i j => by rw [hf]; simp⟩
  · rintro ⟨v, hv⟩
    let f : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) := (Matrix.of v)ᵀ.mulVecLin
    have hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ G *ᵥ y := by
      intro x y
      have hG' : Matrix.of v * (Matrix.of v)ᵀ = G := by
        ext i j
        rw [← hv]
        rfl
      rw [← hG', ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rfl
    refine ⟨f.toAddMonoidHom, ?_, hf⟩
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra hne
    have h := hG x hne
    rw [← hf, show f x = 0 from hx, zero_dotProduct] at h
    exact lt_irrefl _ h

/-- Property. A lattice that embeds in the standard lattice of the same rank has a square as its
determinant. -/
theorem isSquare_det_of_embedsInStandard {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (h : EmbedsInStandard G n) : IsSquare G.det := by
  obtain ⟨f, -, hf⟩ := h
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => f (Pi.single i 1)
  have hM : M * Mᵀ = G := by
    ext i j
    have h := hf (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at h
    exact h
  exact ⟨M.det, by rw [← hM, det_mul, det_transpose]⟩

/-- Example. The linear lattice with the weights `2, 2, 2` embeds in `ℤ³`, and the one with the
weight `4` in `ℤ`. -/
theorem embedsInStandard_examples :
    EmbedsInStandard (linearLattice ![2, 2, 2]) 3 ∧ EmbedsInStandard (linearLattice ![4]) 1 := by
  constructor
  · refine (embedsInStandard_iff 3 fun x hx => linearLattice_pos (by decide) hx).2
      ⟨![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]], fun i j => ?_⟩
    rw [linearLattice_apply]
    fin_cases i <;> fin_cases j <;> rfl
  · refine (embedsInStandard_iff 1 fun x hx => linearLattice_pos (by decide) hx).2
      ⟨![![2]], fun i j => ?_⟩
    rw [linearLattice_apply]
    fin_cases i; fin_cases j; rfl

/-- Non-example. The linear lattice with the weight `2` does not embed in `ℤ`, but it embeds in
`ℤ²`. -/
theorem not_embedsInStandard_two :
    ¬ EmbedsInStandard (linearLattice ![2]) 1 ∧ EmbedsInStandard (linearLattice ![2]) 2 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := isSquare_det_of_embedsInStandard h
    rw [det_fin_one, linearLattice_apply] at hx
    have : (2 : ℤ) = x * x := hx
    have h1 : x < 2 := by nlinarith
    have h2 : -2 < x := by nlinarith
    interval_cases x <;> omega
  · refine (embedsInStandard_iff 2 fun x hx => linearLattice_pos (by decide) hx).2
      ⟨![![1, 1]], fun i j => ?_⟩
    rw [linearLattice_apply]
    fin_cases i; fin_cases j; rfl

/-- Non-example. The group `ℤ` with the zero product does not embed: the map to the standard lattice
that preserves the product is zero. -/
theorem not_embedsInStandard_zero (m : ℕ) :
    ¬ EmbedsInStandard (0 : Matrix (Fin 1) (Fin 1) ℤ) m := by
  rintro ⟨f, hf, h⟩
  have h1 := h 1 1
  rw [zero_mulVec, dotProduct_zero, dotProduct_self_eq_zero] at h1
  exact one_ne_zero (congrFun (hf (h1.trans (map_zero f).symm)) 0)

end LinearLatticeSanity

end Lisca

end Published3
