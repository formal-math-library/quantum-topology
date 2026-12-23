import Canon.TensorCat.GaussSum
import Canon.TensorCat.SemisimpleSpherical

/-!
# Conformed semisimple tortile categories

Crane, Kauffman and Yetter label the components of a framed link by the formal combination
`ω_C = ∑_s dim(s) s` of the simple objects of a semisimple tortile category `C`, one from each
isomorphism class.  Three values of such links enter their surgery invariants: the values `a₊`
and `a₋` of the unknots with framings `+1` and `-1`, the value `b` of the Hopf link, and the
value `N = ∑_s dim(s)^2` of the unknot with framing `0`.  The category is 3-conformed when `a₊`
and `a₋` are not zero, and 4-conformed when `b` and `N` are not zero.

In the source an object is simple when its endomorphisms are the scalars, and a semisimple category
has finitely many classes of simple objects, of which every object is a finite direct sum.  So a
semisimple tortile category is a pre-modular category, `TensorCat.IsPremodular k θ`, with `θ` the
twist, whose simple objects have only scalar endomorphisms; over an algebraically closed field every
pre-modular category is one.  The values `a₊` and `a₋` are the Gauss sums `TensorCat.gaussSum k θ 1`
and `TensorCat.gaussSum k θ (-1)`, and `N` is `TensorCat.premodularDim k θ`.

## Main definitions

* `TensorCat.hopfValue k θ`: the value `b = ∑_{s,t} dim(s) dim(t) S_{s,t}` of the Hopf link
  labelled by `ω_C`.
* `TensorCat.IsThreeConformed k θ`: semisimple tortile with `a₊ ≠ 0` and `a₋ ≠ 0`, the Gauss sums
  of the two signs.
* `TensorCat.IsFourConformed k θ`: semisimple tortile with `b ≠ 0` and `N ≠ 0`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The sum `∑ d(s) d(t) S_{s,t}` over the pairs of isomorphism classes of simple objects, for
an automorphism `θ` of the identity functor: the dimensions are `TensorCat.ribbonScalarDim`,
read on the chosen representatives, `S` is `TensorCat.sMatrix`, and the sum is that of the
non-zero terms when these are finitely many (`0` otherwise). -/
noncomputable def hopfValueAux (θ : 𝟭 C ≅ 𝟭 C) : k :=
  ∑ᶠ p : SimpleClass C × SimpleClass C,
    ribbonScalarDim k θ p.1.out * ribbonScalarDim k θ p.2.out * sMatrix k θ p.1 p.2

open Classical in
/-- The value `b` of the Hopf link whose two components are labelled by `ω_C = ∑_s dim(s) s`, for
a pre-modular category `C` with ribbon structure `θ`: the sum
`b = ∑_{s,t} dim(s) dim(t) S_{s,t}` over the pairs of isomorphism classes of simple objects,
where `S_{s,t}`, the entry of the S-matrix, is the value of the Hopf link with components
labelled `s` and `t`, the trace of the double braiding.

See more: crane-kauffman-yetter-state-sum p.32
Convention: both components have framing `0`; the clasp is the double braiding `c_{t,s} ∘ c_{s,t}`. The value is `0` when `C` with `θ` is not pre-modular; in a pre-modular category the sum is finite. -/
noncomputable def hopfValue (θ : 𝟭 C ≅ 𝟭 C) : k :=
  if IsPremodular k θ then hopfValueAux k θ else 0

/-- A braided `k`-linear category `C` with duals and an automorphism `θ` of the identity
functor is 3-conformed when it is a pre-modular category with ribbon structure `θ` whose simple
objects have only scalar endomorphisms, a semisimple tortile category with finitely many classes of
simple objects, and the values `a₊` and `a₋` of the unknots with framings `+1` and `-1` labelled by
`ω_C = ∑_s dim(s) s` are both non-zero.  These values are the two Gauss sums
`a_± = ∑_s θ_s^{±1} dim(s)^2`, the sums over the isomorphism classes of simple objects of `C`: the
condition is that the Gauss sum of each sign `ε = ±1` is non-zero.

See more: crane-kauffman-yetter-state-sum p.32
Convention: a kink of framing `+1` is removed at the cost of the twist `θ`, so `a₊ = gaussSum k θ 1` and `a₋ = gaussSum k θ (-1)`. -/
structure IsThreeConformed (θ : 𝟭 C ≅ 𝟭 C) : Prop where
  isPremodular : IsPremodular k θ
  gaussSum_ne_zero (ε : ℤˣ) : gaussSum k θ ε ≠ 0
  [isSimpleObject : Fact (∀ X : C, Simple X → IsSimpleObject k X)]

/-- A braided `k`-linear category `C` with duals and an automorphism `θ` of the identity
functor is 4-conformed when it is a pre-modular category with ribbon structure `θ` whose simple
objects have only scalar endomorphisms, a semisimple tortile category with finitely many classes of
simple objects, and both the value `b` of the Hopf link labelled by `ω_C = ∑_s dim(s) s` and the
sum `N = ∑_s dim(s)^2` of the squares of the dimensions of the simple objects, one from each
isomorphism class, are non-zero.

See more: crane-kauffman-yetter-state-sum p.33 -/
structure IsFourConformed (θ : 𝟭 C ≅ 𝟭 C) : Prop where
  isPremodular : IsPremodular k θ
  ne_zero : hopfValue k θ ≠ 0 ∧ premodularDim k θ ≠ 0
  [isSimpleObject : Fact (∀ X : C, Simple X → IsSimpleObject k X)]

end TensorCat
