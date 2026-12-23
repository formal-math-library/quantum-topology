/-
The pointed pre-modular category of a pre-metric group.
-/
import Canon.TensorCat.Invertible
import Canon.TensorCat.Modular

/-!
# The category `C(G, q)` of a pre-metric group

A pre-metric group is a finite abelian group `G` with a quadratic form `q` with values in the
units of the ground field `k`.  It corresponds to a pointed braided fusion category, written
`C(G, q)`, which is determined up to braided equivalence: its classes of simple objects form
the group `G`, and the braiding of the simple object of class `g` with itself is the scalar
`q g`.  With its standard spherical structure it is a pre-modular category whose twist on the
simple object of class `g` is again `q g`.

## Main definitions

* `TensorCat.IsPreMetricGroupCategory k θ q`: the braided category `C` with the twist `θ` is
  a pre-modular category `C(G, q)`.
-/

universe w v u x

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided monoidal `k`-linear category `C` with duals and an automorphism `θ` of its
identity functor is a category `C(G, q)`, for an abelian group `G` and a function `q` from `G`
to the units of `k`, when it is pre-modular with twist `θ`, it is pointed, and there are
simple objects `X g`, one for each element `g` of `G`, such that every simple object is
isomorphic to `X g` for exactly one `g`, the tensor product `X g ⊗ X h` is isomorphic to
`X (g * h)`, the braiding of `X g` with itself is the scalar `q g`, and the twist of `X g` is
the scalar `q g`.

Convention: the category is given with its twist `θ`, the one of the spherical structure in which every `X g` has dimension `1`; the group is then finite, and `q` is not asked to be a quadratic form: the conditions give `q (g * h) / (q g * q h)` as the scalar of the double braiding of `X g` and `X h`.

See more: dgno-braided-fusion-i p.18
See more: dgno-braided-fusion-i p.17
See more: dgno-braided-fusion-i p.18 -/
def IsPreMetricGroupCategory (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {G : Type x} [CommGroup G] (q : G → kˣ) : Prop :=
  IsPremodular k θ ∧ IsPointed C ∧ ∃ X : G → C,
    (∀ g, Simple (X g)) ∧ (∀ S : C, Simple S → ∃! g, Nonempty (S ≅ X g)) ∧
    (∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h))) ∧
    (∀ g, (β_ (X g) (X g)).hom = (q g : k) • 𝟙 (X g ⊗ X g)) ∧
    ∀ g, θ.hom.app (X g) = (q g : k) • 𝟙 (X g)

end TensorCat
