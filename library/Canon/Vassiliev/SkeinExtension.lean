/-
The extension of a knot invariant to singular knots by the Vassiliev skein relation.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Vassiliev.SymbolUnique

/-!
# The Vassiliev skein relation

An invariant `v` of knots in `ℝ³` with values in an abelian group is extended to singular knots
by resolving the double points one at a time: the value at a singular knot is the value at the
singular knot in which a chosen double point has become a positive crossing, minus the value at
the one in which it has become a negative crossing. Once all `k` double points are resolved the
value is an alternating sum of `v` over `2 ^ k` knots, and this closed form is the definition
given here.

## Main definitions

* `Vassiliev.skeinExtension v K`: the value at the singular knot `K` of the extension of the
  knot invariant `v` by the Vassiliev skein relation.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- The extension of a knot invariant to singular knots by the Vassiliev skein relation,
evaluated at a singular knot `K` with `k` double points in `ℝ³`. The invariant `v` is a function
on the isotopy classes of knots in `ℝ³` with values in an abelian group. The value is the
alternating sum of `v` over the `2 ^ k` knots `T ε` of a positive complete resolution `T` of `K`
(`Knot.MarkedSingularLink.IsPositiveResolution`), in which `T ε` has a positive crossing in place of
the `j`-th double point if `ε j` is true and a negative crossing if it is false; the sign of
`T ε` is `(-1) ^ m` for `m` negative crossings. A singular knot has positive complete
resolutions, and one of them is taken. The marking of `K`, which numbers the double points and
their branches, serves only to index the sum: markings of one singular knot give one value.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.73
See more: bar-natan-vassiliev-invariants p.3
See more: cdm-vassiliev-book p.73
See more: bar-natan-vassiliev-invariants p.3
Convention: the marking of `K` only indexes the sum, the value depends on the singular knot alone; the definition is the closed form of the rule `v(K) = v(K₊) - v(K₋)` applied to all double points, on one positive complete resolution. -/
noncomputable def skeinExtension {A : Type*} [AddCommGroup A]
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) : A :=
  ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
    v (Quot.mk _ ((exists_isPositiveResolution K).choose ε))

end Vassiliev
