/-
The singular knot filtration of the algebra of knots.
-/
import Canon.Vassiliev.Tautological

/-!
# The singular knot filtration

The tautological knot invariant, extended to singular knots by the Vassiliev skein relation,
sends a singular knot with `n` double points in `ℝ³` to an alternating sum of `2 ^ n` knots in the
algebra of knots `ℤ𝒦`. These values span a submodule `𝒦_n` of `ℤ𝒦`, and the submodules form the
singular knot filtration `ℤ𝒦 = 𝒦_0 ⊇ 𝒦_1 ⊇ 𝒦_2 ⊇ …`.

## Main definitions

* `Vassiliev.singularKnotFiltration n`: the submodule `𝒦_n` of the algebra of knots.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- The term `𝒦_n` of the singular knot filtration of the algebra of knots `ℤ𝒦`: the
`ℤ`-submodule of `KnotAlgebra` spanned by the values `Vassiliev.tautological K` at all singular
knots `K` in `ℝ³` with exactly `n` double points. Here the tautological invariant sends a knot to
its own class in `ℤ𝒦` and is extended to singular knots by the Vassiliev skein relation, so that
the value at `K` is the alternating sum of the `2 ^ n` knots that resolve the double points of
`K`. The singular knot filtration is the sequence `n ↦ 𝒦_n`.

See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.74 -/
noncomputable def singularKnotFiltration (n : ℕ) : Submodule ℤ KnotAlgebra :=
  Submodule.span ℤ (Set.range fun K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 n => tautological K)

end Vassiliev
