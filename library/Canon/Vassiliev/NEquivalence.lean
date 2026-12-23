/-
The `n`-equivalence of knots.
-/
import Canon.Vassiliev.SingularFiltration

/-!
# `n`-equivalence of knots

In the algebra of knots `ℤ𝒦` a Vassiliev invariant of order at most `n` with values in an abelian
group is an additive function on `ℤ𝒦` that vanishes on the term `𝒦_{n+1}` of the singular knot
filtration. Two knots are `n`-equivalent when all these invariants, for all abelian groups, take
the same value on both; a knot is `n`-trivial when it is `n`-equivalent to the trivial knot.

## Main definitions

* `Vassiliev.NEquivalent n K₁ K₂`: the knot types `K₁` and `K₂` are `n`-equivalent.
* `Vassiliev.IsNTrivial n K`: the knot type `K` is `n`-trivial.
-/

namespace Vassiliev

/-- The knot types `K₁` and `K₂` are `n`-equivalent: every Vassiliev invariant of order at most
`n` with values in an abelian group takes the same value on `K₁` and on `K₂`. Here a Vassiliev
invariant of order at most `n` with values in the abelian group `A` is a `ℤ`-linear map `v` from
the algebra of knots `ℤ𝒦` to `A` that vanishes on the term `𝒦_{n+1}` of the singular knot
filtration, and its value on a knot type is its value on the corresponding basis element of
`ℤ𝒦`.

See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.75
See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.75
Convention: the groups of values `A` range over the types of the lowest universe; this is no restriction, the relation being that `K₁ - K₂` lies in `𝒦_{n+1}`. -/
def NEquivalent (n : ℕ) (K₁ K₂ : KnotType) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (v : KnotAlgebra →ₗ[ℤ] A),
    singularKnotFiltration (n + 1) ≤ LinearMap.ker v →
      v (KnotAlgebra.of K₁) = v (KnotAlgebra.of K₂)

/-- The knot type `K` is `n`-trivial: it is `n`-equivalent to the trivial knot, that is, no
Vassiliev invariant of order at most `n` with values in an abelian group tells it from the
trivial knot.

See more: cdm-vassiliev-book p.75 -/
def IsNTrivial (n : ℕ) (K : KnotType) : Prop :=
  NEquivalent n K KnotType.unknot

end Vassiliev
