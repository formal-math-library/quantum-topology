import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Grouplike elements of a coalgebra over a field

`Coalgebra.IsGrouplike F w` says that `w` is a nonzero element of a coalgebra over the field `F`
whose comultiplication is `w ⊗ w`.  Over a field this is Mathlib's `IsGroupLikeElem`, which asks
for `ε(w) = 1` in place of `w ≠ 0`; the tests prove that the two agree.
-/

open scoped TensorProduct

/-- An element `w` of a coalgebra `A` over a field `F` is grouplike when it is nonzero and its
comultiplication is its tensor square: `Δ w = w ⊗ w`.  Only the comultiplication enters, so `A`
may be any coalgebra over `F`; a Hopf algebra over `F` is a special case.

See more: barrett-westbury-pl-invariants p.24
See more: egno-tensor-categories p.30 -/
def Coalgebra.IsGrouplike (F : Type*) {A : Type*} [Field F] [AddCommGroup A] [Module F A]
    [Coalgebra F A] (w : A) : Prop :=
  w ≠ 0 ∧ Coalgebra.comul (R := F) w = w ⊗ₜ[F] w
