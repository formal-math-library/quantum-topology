import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Complex.Basic

noncomputable section

namespace GroupAlgebraWidening

/-- The declaration at an instance that the print excludes: in the group algebra
`MonoidAlgebra ℤ (Multiplicative ℤ)` of the infinite cyclic group over `ℤ`, the basis elements
multiply as the group does, `e_t e_{t⁻¹} = 1` and `(3 e_{t²}) (5 e_{t³}) = 15 e_{t⁵}`.
See more: Teleman, Five lectures on Topological Field Theory, §3.5, unnumbered, pdf p. 15.
Catalogue: qt-def-group-algebra-5. -/
theorem single_mul_single_multiplicativeInt :
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) *
        MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1 = 1 ∧
      MonoidAlgebra.single (Multiplicative.ofAdd (2 : ℤ)) (3 : ℤ) *
          MonoidAlgebra.single (Multiplicative.ofAdd (3 : ℤ)) 5 =
        MonoidAlgebra.single (Multiplicative.ofAdd (5 : ℤ)) 15 := by
  constructor
  · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, ← ofAdd_add]
    norm_num
  · rw [MonoidAlgebra.single_mul_single, ← ofAdd_add]
    norm_num

/-- The instance is not a finite one in disguise: the group algebra
`MonoidAlgebra ℤ (Multiplicative ℤ)` is not a finitely generated `ℤ`-module, as its basis is the
infinite group.
See more: Teleman, Five lectures on Topological Field Theory, §3.5, unnumbered, pdf p. 15.
Catalogue: qt-def-group-algebra-5. -/
theorem not_finite_monoidAlgebra_multiplicativeInt :
    ¬ Module.Finite ℤ (MonoidAlgebra ℤ (Multiplicative ℤ)) := by
  intro h
  have h' : Module.Finite ℤ (Multiplicative ℤ →₀ ℤ) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℤ (S := ℤ) (M := Multiplicative ℤ))
  rcases Module.finite_finsupp_iff.1 h' with h1 | h1 | ⟨-, h1⟩
  · exact isEmptyElim (1 : Multiplicative ℤ)
  · exact absurd h1 (not_subsingleton ℤ)
  · exact (not_finite_iff_infinite.2 inferInstance) h1

/-- The assumptions that the declaration drops fail at this instance: the group
`Multiplicative ℤ` is not finite (the print asks a finite group `F`), and the coefficient ring `ℤ`
is not a field (the print takes `ℂ`).
See more: Teleman, Five lectures on Topological Field Theory, §3.5, unnumbered, pdf p. 15.
Catalogue: qt-def-group-algebra-5. -/
theorem not_finite_multiplicativeInt_and_not_isField_int :
    ¬ Finite (Multiplicative ℤ) ∧ ¬ IsField ℤ :=
  ⟨not_finite_iff_infinite.2 inferInstance, Int.not_isField⟩

/-- The printed case given back: for the finite group `ℤˣ`, of order `2`, over `ℂ` the group algebra
`MonoidAlgebra ℂ ℤˣ` has dimension the order of the group, `2`.
See more: Teleman, Five lectures on Topological Field Theory, §3.5, unnumbered, pdf p. 15.
Catalogue: qt-def-group-algebra-5. -/
theorem finrank_monoidAlgebra_complex_unitsInt :
    Module.finrank ℂ (MonoidAlgebra ℂ ℤˣ) = 2 := by
  rw [(MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := ℤˣ)).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_units_int]

end GroupAlgebraWidening
