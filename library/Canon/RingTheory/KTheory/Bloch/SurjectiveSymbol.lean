/-
Homomorphisms from the second `K`-group of a field onto its roots of unity.
-/
import Canon.RingTheory.KTheory.Bloch

/-!
# Surjective symbols

The norm residue symbol of a local field maps its second `K`-group to its roots of unity. Over
every local field but `ℂ` it is surjective and its kernel is divisible.

## Main definitions

* `MilnorK2.SurjectiveSymbol`: a homomorphism with these two properties.
-/

/-- A homomorphism from `K₂` of a field onto its roots of unity whose kernel is a divisible group.
Over a local field other than `ℂ` these are the composites of the norm residue symbol with the
automorphisms of the group of roots of unity. -/
structure MilnorK2.SurjectiveSymbol (F : Type*) [Field F] where
  /-- The homomorphism to the roots of unity. -/
  toHom : MilnorK2 F →+ Additive (CommGroup.torsion Fˣ)
  /-- Every root of unity is a value. -/
  surjective : Function.Surjective toHom
  /-- The kernel is divisible. -/
  ker_divisible : ∀ w ∈ toHom.ker, ∀ n : ℕ, 0 < n → ∃ w' ∈ toHom.ker, n • w' = w
