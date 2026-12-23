/-
The category of a quantum group at the root of unity `exp(πi/(dκ))` is a modular category for
the ribbon structure of the R-matrix.
-/
import Canon.Lemmas.Tilting.LowRank.Modular
import Canon.Tilting.Modular.Proofs

/-!
# Modularity of the category of a quantum group

`Tilting.isModular_quotient_negligible_proved` is the modularity of the tilting modules modulo
negligible morphisms at `q = exp(πi/(dκ))`.  By
`Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_of` it gives the modularity of
`Tilting.quantumGroupCategory C q` for a braiding, duals and a twist that are those of the
R-matrix, which is what the classification of the prime modular categories of low rank asserts
of each category `SU(N)_k` and `SO(8)_1` of its list, apart from primality and the rank.

* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular`: the statement for a simple
  Cartan datum and `s = exp(πi/(dκD))`.
* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_of_lacingNumber_eq_one`: the
  simply laced case, with `s = exp(πi/(ℓD))` given as a unit of `ℂ`.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The category of a quantum group at `q = exp(πi/(dκ))` is modular.**  Let `C` be the
Cartan datum of a simple Lie algebra with lacing number `d` and index `D`, let `κ` be at least
the dual Coxeter number and `s = exp(πi/(dκD))`.  Then `Tilting.quantumGroupCategory C (s ^ D)`
has a braiding, right duals and an automorphism `θ` of its identity functor that are the ribbon
structure of the R-matrix, and with them it is a modular category. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isModular (hC : C.IsSimple) (κ : ℕ)
    (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsModular ℂ θ := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hd, hm, hb, θ, hθ, -, -, hmod, -⟩ := isModular_quotient_negligible_proved C hC κ hκ s hs
  exact quantumGroupCategory.exists_isRMatrixRibbon_isModular_of C s θ hθ hmod

/-- The simply laced case of `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular`,
in the form of the classification of low rank: for the Cartan datum `C` of a simple Lie algebra
with lacing number `1` and index `D`, and `ℓ` at least the dual Coxeter number, the category of
the quantum group at `q = s ^ D`, with `s` the unit `exp(πi/(ℓD))` of `ℂ`, is modular for a
braiding, right duals and a twist that are those of the R-matrix. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isModular_of_lacingNumber_eq_one
    (hC : C.IsSimple) (hl : C.lacingNumber = 1) (ℓ : ℕ) (hℓ : C.dualCoxeterNumber ≤ ℓ)
    (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (ℓ * C.index))) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsModular ℂ θ :=
  quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC ℓ hℓ s
    (by rw [hs, hl, Nat.cast_one, one_mul])

end Tilting
