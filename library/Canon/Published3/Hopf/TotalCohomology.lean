/-
The cohomology of a bialgebra with coefficients in a module, in all degrees.
-/
import Canon.RingTheory.Bialgebra.TrivialModule
import Mathlib.Algebra.DirectSum.Module

/-!
# The cohomology of a bialgebra with coefficients in a module

## Main definitions

* `Published3.TotalCohomology k V`: the sum of the groups `Ext^n(k, V)` over a bialgebra.
-/

noncomputable section

namespace Published3

open CategoryTheory Abelian DirectSum
open scoped ModuleCat

universe u

/-- The **cohomology of a bialgebra** `H` over a field `k` **with coefficients in an `H`-module**
`V`, in all degrees together: the direct sum `H^•(H, V)` of the vector spaces `Ext^n_H(k, V)`, where
`H` acts on `k` through the counit.

See more: mpsw-cohomology-finite-dimensional p.30; mpsw-cohomology-finite-dimensional p.10; etingof-ostrik-finite-tensor-categories p.10
Convention: `H` is any bialgebra and `V` any left `H`-module, where the source has a finite-dimensional Hopf algebra and a finitely generated module; `Ext` is taken among all left `H`-modules. -/
abbrev TotalCohomology (k : Type u) [Field k] {H : Type u} [Ring H] [Bialgebra k H]
    (V : ModuleCat.{u} H) : Type u :=
  ⨁ n : ℕ, Ext.{u} (Bialgebra.trivialModule k H) V n

end Published3
