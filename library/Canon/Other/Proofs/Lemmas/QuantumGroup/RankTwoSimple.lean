import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRootsG2
import Mathlib.Tactic.Linarith

/-!
# Simple Cartan data of rank at most two

A connected datum of rank two whose form is positive definite is simple; types `A₁`, `B₂` and
`G₂` are.
-/

namespace Canon.CartanDatum

open Finsupp

/-- A datum on one index is simple. -/
lemma isSimple_fin_one (D : CartanDatum (Fin 1)) : D.IsSimple := by
  refine ⟨⟨inferInstance, fun x hx => ?_⟩, inferInstance, fun s hs hne => ?_⟩
  · have h : x = single 0 (x 0) := Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; simp
    have hx0 : x 0 ≠ 0 := fun e => hx (h.trans (by rw [e, single_zero]))
    have := D.d_pos 0
    rw [h, form_single, dot_self]
    nlinarith [mul_self_pos.2 hx0]
  · obtain ⟨i, hi⟩ := hs
    exact absurd (Set.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi) hne

/-- A rank two datum with a bond and a positive definite form is simple. -/
lemma isSimple_fin_two (D : CartanDatum (Fin 2)) (hbond : D.a 0 1 ≠ 0)
    (hpos : ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 →
      0 < m * m * D.dot 0 0 + n * n * D.dot 1 1 + 2 * (m * n * D.dot 0 1)) : D.IsSimple := by
  refine ⟨⟨inferInstance, fun x hx => ?_⟩, inferInstance, fun s hs hne => ?_⟩
  · have hx' : x = single 0 (x 0) + single 1 (x 1) := by ext i; fin_cases i <;> simp
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by rw [hx', h.1, h.2]; simp)
    rw [hx']
    simp only [map_add, LinearMap.add_apply, form_single, D.dot_comm 1 0]
    linarith [hpos _ _ h]
  · have h10 : D.a 1 0 ≠ 0 := fun e => hbond (D.a_eq_zero_symm e)
    by_cases h0 : (0 : Fin 2) ∈ s
    · exact ⟨0, h0, 1, fun h1 => hne (Set.eq_univ_of_forall fun i => by fin_cases i <;> assumption),
        hbond⟩
    · obtain ⟨i, hi⟩ := hs
      fin_cases i
      · exact absurd hi h0
      · exact ⟨1, hi, 0, h0, h10⟩

/-- Type `B₂` is simple. -/
lemma isSimple_typeB2 : typeB2.IsSimple := by
  refine isSimple_fin_two _ (by simp [typeB2]) fun m n h => ?_
  simp [dot, typeB2]
  rcases h with h | h <;>
    nlinarith [sq_nonneg (m - n), sq_nonneg (2 * m - n), sq_nonneg m, sq_nonneg n, mul_self_pos.2 h]

/-- Type `G₂` is simple. -/
lemma isSimple_typeG2 : typeG2.IsSimple := by
  refine isSimple_fin_two _ (by simp [typeG2]) fun m n h => ?_
  simp [dot, typeG2]
  rcases h with h | h <;>
    nlinarith [sq_nonneg (2 * m - 3 * n), sq_nonneg (m - 2 * n), sq_nonneg m, sq_nonneg n,
      mul_self_pos.2 h]

end Canon.CartanDatum
