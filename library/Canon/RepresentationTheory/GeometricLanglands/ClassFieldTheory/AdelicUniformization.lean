import Canon.Lemmas.ComplementaryLemmas.AdelicUniformization.LocalOrder
import Canon.Published3.FunctionField.ClassGroup

/-!
# The adelic uniformization of the Picard group of a curve

Let `F` be the function field of a smooth complete curve over a finite field `k`. An idèle of `F`
has an order at every closed point of the curve; there is no affine part left out. These orders form
a divisor, and the idèle goes to the line bundle of this divisor.

## Main definitions

* `ComplementaryLemmas.FunctionField.ideleDivisor a`: the divisor of an idèle.
* `ComplementaryLemmas.FunctionField.adelicUniformization a`: its class in the Picard group.
-/

noncomputable section

universe u

namespace ComplementaryLemmas.FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The divisor of an idèle `a`: its coefficient at a closed point `x` is the order of the component
of `a` at `x`. -/
def ideleDivisor (a : FunctionField.IdeleGroup k F) : AlgebraicSet.Place k F →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_support_localOrder a)

/-- The **adelic uniformization** of the Picard group of a smooth complete curve: an idèle `a` of
the function field `F` goes to the line bundle `𝒪(D)`, where `D` is the divisor of `a`. So an idèle
that is a uniformizer at one closed point `x` and a unit elsewhere goes to `𝒪(x)`. Isomorphism
classes of line bundles are written as divisor classes; over the finite field `k` of the source they
are the rational points of the Picard scheme.

See more: ben-zvi-sakellaridis-venkatesh-relative, §11.1.7.
Catalogue: rt-not-class-field-theory. -/
def adelicUniformization (a : FunctionField.IdeleGroup k F) :
    Published3.FunctionField.DivisorClass k F :=
  QuotientAddGroup.mk (ideleDivisor a)

end ComplementaryLemmas.FunctionField
