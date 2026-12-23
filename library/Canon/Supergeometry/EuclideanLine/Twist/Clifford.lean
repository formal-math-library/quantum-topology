/-
The Clifford twist of dimension 1|1 and its powers.
-/
import Canon.Lemmas.Supergeometry.Line.FermionExists

/-!
# The Clifford twist in dimension `1|1`

## Main definitions

* `Supermanifold.cliffordTwist n`: the twist of degree `n`, the `n`-th power of the Clifford twist.
-/

open scoped Manifold

noncomputable section

namespace Supermanifold

/-- The twist `Tⁿ` of degree `n`, the `n`-th power of the **Clifford twist**: the twist of `|n|`
free fermions.  In degree `-1` it takes an object to the Clifford algebra of the spinors on its core
and a bordism to its Fock module, the twist of degree `1` is dual to this one, and the others are
tensor powers of these two.  So these are the twists that the source constructs, which is the test
`CliffordTwistSanity.exists_fermionicPowers`.

See more: stolz-teichner-supersymmetric-field-theories p.56
See more: stolz-teichner-supersymmetric-field-theories p.57
Convention: a twist with free fermions of degree `n` is chosen, for all `n` together as powers of one fermionic twist. Two such twists are isomorphic, by exactly one isomorphism that preserves the insertions. Supermanifolds and algebras are real, as p.48 allows in dimension `1|1`. -/
def cliffordTwist (n : ℤ) : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1} :=
  (Classical.choose (p := fun P : FermionicPowers.{0} => ∀ k, Nonempty (FreeFermions k (P.twist k)))
    exists_fermionicPowers).twist n

end Supermanifold

end
