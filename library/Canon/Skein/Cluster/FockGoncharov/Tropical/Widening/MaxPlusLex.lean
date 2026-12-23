import Canon.Skein.Cluster.FockGoncharov.Tropical
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace TropicalWideningMaxPlus

/-- In `(ℤ ×ₗ ℤ)^t`: `(0, 5) ⊕ (1, 0) = (1, 0)` (the lexicographic maximum, not the
coordinatewise one `(1, 5)`) and `(0, 5) ⊗ (1, 0) = (1, 5)`.
See more: fock-goncharov-moduli-local-systems, §4.1, example d) and eq. (4.1).
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem lex_maxPlus_values :
    MaxPlusTropical.untrop (MaxPlusTropical.trop (toLex ((0 : ℤ), (5 : ℤ))) +
        MaxPlusTropical.trop (toLex ((1 : ℤ), (0 : ℤ)))) = toLex (1, 0) ∧
      MaxPlusTropical.untrop (MaxPlusTropical.trop (toLex ((0 : ℤ), (5 : ℤ))) *
        MaxPlusTropical.trop (toLex ((1 : ℤ), (0 : ℤ)))) = toLex (1, 5) := by
  refine ⟨?_, rfl⟩
  change max (toLex ((0 : ℤ), (5 : ℤ))) (toLex (1, 0)) = toLex (1, 0)
  exact max_eq_right (Prod.Lex.toLex_le_toLex.2 (Or.inl (by decide)))

/-- In `(ℤ ×ₗ ℤ)^t` multiplication makes a group, as the source's semifield axiom ii) asks:
every `x` has `x ⊗ x⁻¹ = 1`, the group law of the instance (what `x⁻¹` is, is not stated here).
See more: fock-goncharov-moduli-local-systems, §4.1, example d) and eq. (4.1).
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem lex_maxPlus_mul_inv (x : MaxPlusTropical (ℤ ×ₗ ℤ)) : x * x⁻¹ = 1 :=
  mul_inv_cancel x

/-- `ℤ ×ₗ ℤ` is not archimedean: every multiple `n • (0, 1) = (0, n)` stays below `(1, 0)`.
See more: fock-goncharov-moduli-local-systems, §4.1, example d) and eq. (4.1).
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem lex_not_archimedean : ¬ Archimedean (ℤ ×ₗ ℤ) := by
  intro h
  obtain ⟨n, hn⟩ := h.arch (toLex ((1 : ℤ), (0 : ℤ)))
    (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, zero_lt_one⟩) : (0 : ℤ ×ₗ ℤ) < toLex (0, 1))
  have hsmul : n • toLex ((0 : ℤ), (1 : ℤ)) = toLex (0, (n : ℤ)) := by
    change toLex (n • ((0 : ℤ), (1 : ℤ))) = _
    simp
  rw [hsmul, Prod.Lex.toLex_le_toLex] at hn
  rcases hn with hn | ⟨hn, -⟩
  · simp at hn
  · simp at hn

/-- The instance is excluded by the source: no strictly monotone additive map sends `ℤ ×ₗ ℤ`
into `ℤ`, `ℚ` or `ℝ`, so `ℤ ×ₗ ℤ` is, as an
ordered group, none of the source's `A = ℤ, ℚ, ℝ`.
See more: fock-goncharov-moduli-local-systems, §4.1, example d) and eq. (4.1).
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem lex_not_embeds_int_rat_real :
    (¬ ∃ f : ℤ ×ₗ ℤ →+ ℤ, StrictMono f) ∧ (¬ ∃ f : ℤ ×ₗ ℤ →+ ℚ, StrictMono f) ∧
      ¬ ∃ f : ℤ ×ₗ ℤ →+ ℝ, StrictMono f :=
  ⟨fun ⟨f, hf⟩ => lex_not_archimedean (Archimedean.comap f hf),
    fun ⟨f, hf⟩ => lex_not_archimedean (Archimedean.comap f hf),
    fun ⟨f, hf⟩ => lex_not_archimedean (Archimedean.comap f hf)⟩

/-- The three groups the source names, `ℤ`, `ℚ`, `ℝ`, are each archimedean (Mathlib's instances),
the property that
`ℤ ×ₗ ℤ` lacks.
See more: fock-goncharov-moduli-local-systems, §4.1, example d) and eq. (4.1).
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem int_rat_real_archimedean : Archimedean ℤ ∧ Archimedean ℚ ∧ Archimedean ℝ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end TropicalWideningMaxPlus
