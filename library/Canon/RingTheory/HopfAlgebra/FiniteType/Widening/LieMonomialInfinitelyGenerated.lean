import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.Rat.Defs

namespace HopfAlgebraFiniteTypeWidening.LieMonomial

/-- The Lie monomial `[x₇, [x₀, x₇]]` in the symbols `ℕ` has degree `3`, and its value in the
free Lie algebra over `ℤ` is `⁅x₇, ⁅x₀, x₇⁆⁆`. The type of symbols `ℕ` is not finite and the ring
`ℤ` is not a field (`not_finite_nat_and_not_isField_int`), so the source does not speak of this
instance.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.3.2, prose
(pdf p. 486).
Catalogue: qt-con-lie-monomial. -/
theorem lieMonomial_nat_int :
    (FreeMagma.mul (.of 7) (.mul (.of 0) (.of 7)) : FreeMagma ℕ).length = 3 ∧
      FreeLieAlgebra.lieMonomial ℤ (FreeMagma.mul (.of 7) (.mul (.of 0) (.of 7)) : FreeMagma ℕ) =
        ⁅FreeLieAlgebra.of ℤ (7 : ℕ), ⁅FreeLieAlgebra.of ℤ (0 : ℕ), FreeLieAlgebra.of ℤ (7 : ℕ)⁆⁆ :=
  ⟨rfl, by simp [FreeLieAlgebra.lieMonomial]⟩

/-- The source's standing assumptions fail at that instance: the type of symbols `ℕ` is not
finite, and the ground ring `ℤ` is not a field.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.3.2, prose
(pdf p. 486).
Catalogue: qt-con-lie-monomial. -/
theorem not_finite_nat_and_not_isField_int : ¬ Finite ℕ ∧ ¬ IsField ℤ :=
  ⟨not_finite_iff_infinite.mpr inferInstance, Int.not_isField⟩

/-- The printed case given back: over `ℚ`, in the two symbols `Fin 2`, the Lie monomial
`[x₀, x₁]` has degree `2` and value `⁅x₀, x₁⁆`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.3.2, prose
(pdf p. 486).
Catalogue: qt-con-lie-monomial. -/
theorem lieMonomial_fin_two_rat :
    Finite (Fin 2) ∧ (FreeMagma.mul (.of 0) (.of 1) : FreeMagma (Fin 2)).length = 2 ∧
      FreeLieAlgebra.lieMonomial ℚ (FreeMagma.mul (.of 0) (.of 1) : FreeMagma (Fin 2)) =
        ⁅FreeLieAlgebra.of ℚ (0 : Fin 2), FreeLieAlgebra.of ℚ (1 : Fin 2)⁆ :=
  ⟨inferInstance, rfl, by simp [FreeLieAlgebra.lieMonomial]⟩

end HopfAlgebraFiniteTypeWidening.LieMonomial
