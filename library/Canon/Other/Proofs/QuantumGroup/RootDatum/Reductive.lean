import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Root data of connected reductive groups

Over an algebraically closed field connected reductive groups correspond to reduced root data on
free lattices of finite rank. With the simple roots and coroots chosen, such a datum is a root
datum of a Cartan datum of finite type.
-/

namespace Canon.RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]

/-- `R` is the root datum of a connected reductive algebraic group on its character lattice: the
lattice is free of finite rank and the Cartan datum is of finite type.


-/
structure IsReductive (R : RootDatum D X) : Prop where
  /-- The Cartan datum is of finite type. -/
  finiteType : D.IsFiniteType
  /-- The character lattice is free. -/
  free : Module.Free ℤ X
  /-- The character lattice has finite rank. -/
  finite : Module.Finite ℤ X

end Canon.RootDatum
