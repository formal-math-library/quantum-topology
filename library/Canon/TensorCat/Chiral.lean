import Canon.TensorCat.GaussSum
import Canon.TensorCat.Unitary

/-!
# Chiral modular categories

A unitary modular category over the complex numbers has a central charge `c`, a class modulo
`8` with `exp(2πi c/8) = (∑ d_i² θ_i) / √(∑ d_i²)`, where `d_i` and `θ_i` are the dimension
and the twist of the simple objects, one for each isomorphism class.  The category is chiral
when `c` is not `0` modulo `8`, and non-chiral otherwise.

## Main definition

* `TensorCat.IsChiral B θ`: the unitary modular category `B` with its ribbon structure `θ`, of
  positive dimensions, is chiral.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A unitary modular category `B` over `ℂ` with its ribbon structure `θ`, the one for which
every simple object has a positive dimension, is chiral when its central charge is not
congruent to `0` modulo `8`: the additive central charge `c` of `B` with `θ`, a class in
`ℚ/8ℤ`, is not the class of `0`.  Here `exp(2πi c/8)` is the quotient of the Gauss sum
`∑ d_i² θ_i` by the positive square root of the dimension `∑ d_i²` of `B`, the sums being over
the isomorphism classes of simple objects with their dimensions `d_i` and twists `θ_i`; so `B`
is chiral when the Gauss sum is not that square root.  A unitary modular category with its
ribbon structure of positive dimensions is called non-chiral when it is not chiral.

See more: rowell-wang-math-tqc p.30
Convention: as for `TensorCat.IsSuperModular`, the twist of `B` is the ribbon structure `θ`, an argument, asked to give every simple object a positive dimension: there is at most one such ribbon structure, that of the unitary structure. The central charge is the class `TensorCat.additiveCentralCharge θ` in `ℚ/8ℤ`, written `AddCircle (8 : ℚ)`, inside the classes of complex numbers modulo `8` of the source; its default value is not reached here. -/
def IsChiral (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B]
    [DaggerCategory B] [IsUnitaryModular B] (θ : 𝟭 B ≅ 𝟭 B) : Prop :=
  IsPremodular ℂ θ ∧
    (∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) ∧
    additiveCentralCharge θ ≠ 0

end TensorCat
