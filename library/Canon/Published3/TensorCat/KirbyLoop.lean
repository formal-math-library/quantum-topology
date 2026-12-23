/-
The circle in the Kirby colour around a strand.
-/
import Canon.Published3.TensorCat.OpenHopfLink
import Canon.TensorCat.Modular

/-!
# The Kirby loop

The Kirby colour of a ribbon fusion category is the formal sum of the simple objects, each with its
dimension as coefficient.  A circle in this colour around a strand coloured `X` is an endomorphism
of `X`, natural in `X`.  In a modular category it is `0` on every simple object but the unit, so
that the circle cuts the strands it surrounds.

## Main definitions

* `Published3.kirbyLoop k θ X`: the endomorphism of `X`.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The endomorphism of `X` drawn as a strand coloured `X` with a circle in the Kirby colour around
it.  It is the sum, over the isomorphism classes of simple objects `S`, of the dimension of `S`
times the endomorphism of `X` given by a circle coloured `S`.

See more: standard textbooks
Convention: the setting is a fusion category with ribbon structure `θ`, where the sum is finite; if infinitely many terms are not zero, the value is `0`. A class enters through a chosen simple object, and every choice gives the same endomorphism. -/
noncomputable def kirbyLoop (θ : 𝟭 C ≅ 𝟭 C) (X : C) : X ⟶ X :=
  ∑ᶠ a : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ a.out • openHopfLink θ a.out X

end Published3
