/-
The groups of the modular surfaces.
-/
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.GroupTheory.Index

/-!
# Torsion-free subgroups of finite index of the modular group

A subgroup of finite index of the modular group `PSL(2, ℤ)` that has no torsion acts freely on the
upper half-plane, and the quotient is a surface with finitely many punctures.  Here such a subgroup
is given by its preimage in `SL(2, ℤ)`.

## Main definition

* `Published2.ModularSurface.IsSurfaceGroup Γ`: the subgroup `Γ` of `SL(2, ℤ)` is the preimage of a
  torsion-free subgroup of finite index of `PSL(2, ℤ)`.
-/

open Matrix
open scoped MatrixGroups

namespace Published2.ModularSurface

/-- The subgroup `Γ` of `SL(2, ℤ)` is the *group of a modular surface*: it has finite index,
contains `-1`, and has no elliptic element, that is, no element with a trace of absolute value less
than `2`.

Such a `Γ` is the preimage of a torsion-free subgroup of finite index of `PSL(2, ℤ)`.

See more: standard textbooks
Convention: a subgroup of `PSL(2, ℤ)` is represented by its preimage in `SL(2, ℤ)`, whence the condition that `-1` is in `Γ`; the torsion of `PSL(2, ℤ)` consists of the classes of the elliptic elements. -/
structure IsSurfaceGroup (Γ : Subgroup SL(2, ℤ)) : Prop where
  /-- The index is finite. -/
  finiteIndex : Γ.FiniteIndex
  /-- The subgroup is a preimage of a subgroup of `PSL(2, ℤ)`. -/
  neg_one_mem : -1 ∈ Γ
  /-- No element is elliptic. -/
  not_isElliptic : ∀ g ∈ Γ, ¬ (g : Matrix (Fin 2) (Fin 2) ℤ).IsElliptic

end Published2.ModularSurface
