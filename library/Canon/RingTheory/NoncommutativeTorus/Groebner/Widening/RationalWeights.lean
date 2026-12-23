import Canon.RingTheory.NoncommutativeTorus.Groebner
import Mathlib.Algebra.Order.Ring.Rat

namespace IndexedLexRationalWeights

/-- The order `≺_I` at rational weights, for the indexing `e₁ = 1`, `e₂ = 0` of two edges:
`(1/2, 3) ≺_I (2/3, 3)`: the weights agree on `e₁` and `1/2 < 2/3` on `e₂`.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered,
pdf p. 16.
Catalogue: qt-not-lexicographic-order. -/
theorem indexedLexOrder_rat_lt :
    (Pi.indexedLexOrder (α := ℚ) (Equiv.swap (0 : Fin 2) 1)).lt ![1 / 2, 3] ![2 / 3, 3] := by
  refine Exists.intro 1 ⟨fun j hj => ?_, ?_⟩
  · fin_cases j
    · simp [Pi.indexedLex]
    · exact absurd hj (lt_irrefl _)
  · simp [Pi.indexedLex]
    norm_num

/-- The weight `(1/2, 3)` of the example above takes a value outside `ℤ`: it is no integer weight, so
it lies outside `ℤ^{E(Δ)}` and a fortiori outside Korinman's lattice `K_Δ`.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered,
pdf p. 16.
Catalogue: qt-not-lexicographic-order. -/
theorem not_int_weight : ¬ ∃ z : Fin 2 → ℤ, (fun e => (z e : ℚ)) = ![1 / 2, 3] := by
  rintro ⟨z, hz⟩
  have h0 : ((z 0 : ℤ) : ℚ) = 1 / 2 := by simpa using congrFun hz 0
  have h2 : ((2 * z 0 : ℤ) : ℚ) = 1 := by
    push_cast
    rw [h0]
    norm_num
  have h3 : 2 * z 0 = 1 := by exact_mod_cast h2
  omega

/-- The printed case back: for integer weights, `k ≺_I k'` iff there is `i` with
`k(eⱼ) = k'(eⱼ)` for all `j < i` and `k(eᵢ) < k'(eᵢ)`, where `eᵢ = I⁻¹(i)`.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered,
pdf p. 16.
Catalogue: qt-not-lexicographic-order. -/
theorem indexedLexOrder_int_lt_iff {ι : Type*} {n : ℕ} (I : ι ≃ Fin n) (k k' : ι → ℤ) :
    (Pi.indexedLexOrder (α := ℤ) I).lt k k' ↔
      ∃ i : Fin n, (∀ j < i, k (I.symm j) = k' (I.symm j)) ∧ k (I.symm i) < k' (I.symm i) :=
  Iff.rfl

end IndexedLexRationalWeights
