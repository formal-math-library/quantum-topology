import Canon.NumberTheory.LocalField.HenselianTrait
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed

namespace RT.Witnesses.NumberTheory.LocalField.HenselianTrait

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-- The residue field of `ℤ_[p]` is finite (it is `ℤ/p`). -/
instance finite_residueField_padicInt : Finite (ResidueField ℤ_[p]) :=
  Finite.of_equiv _ (PadicInt.residueField (p := p)).toEquiv.symm

/-- `|𝔽_p| = p`: the `q` of the Frobenius normalisation is `p`. -/
theorem card_residueField_padicInt : Nat.card (ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]

/-- The tower `ℤ_[p] → ℚ_[p] → \bar ℚ_p` is found by Mathlib's instances on
`AlgebraicClosure`. -/
example : IsScalarTower ℤ_[p] ℚ_[p] (AlgebraicClosure ℚ_[p]) := inferInstance

/-- `\bar ℚ_p` is a separable closure of `ℚ_p` (`ℚ_p` has characteristic zero, hence perfect). -/
example : IsSepClosure ℚ_[p] (AlgebraicClosure ℚ_[p]) := inferInstance

/-- `ℤ_[p]` is complete for its maximal ideal. -/
example : IsAdicComplete (maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance

/-- The full binder block of `LocalReciprocityMap` is inhabited by the `ℚ_p` data, so the type
`LocalReciprocityMap ℤ_[p] ℚ_[p] (AlgebraicClosure ℚ_[p])` is well formed; only its term is
missing. -/
example : Type := IsDiscreteValuationRing.LocalReciprocityMap ℤ_[p] ℚ_[p]
  (AlgebraicClosure ℚ_[p])

end RT.Witnesses.NumberTheory.LocalField.HenselianTrait
