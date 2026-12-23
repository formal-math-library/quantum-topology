/-
Pre-modular categories over a field.
-/
import Canon.TensorCat.Modular

/-!
# Pre-modular categories over a field

Over a field `k`, a pre-modular category is a ribbon category, linear over `k`, that has
duals, is semisimple with a finite number of classes of simple objects, and whose unit object
has only scalar endomorphisms.

## Main definitions

* `TensorCat.IsPremodularCategory k θ`: the braided `k`-linear monoidal category with duals
  and the automorphism `θ` of the identity functor is a pre-modular category over `k`.  It is
  `TensorCat.IsPremodular k θ`: a fusion category over `k` with a ribbon structure.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided `k`-linear monoidal category with duals and an automorphism `θ` of the identity
functor is a *pre-modular category over the field `k`* when `θ` is a ribbon structure, so that
the category is a ribbon category, and the category has a bilinear tensor product and duals
on both sides, is semisimple with a finite number of classes of simple objects up to
isomorphism, and `k → End 𝟙`, `a ↦ a • 𝟙`, is a bijection: it is a fusion category over `k`.

Convention: a semisimple linear category is abelian with morphism spaces of finite dimension, as the dimensions `dim Hom(Z, X ⊗ Y)` of the source presuppose, so that the four conditions on the category make it a fusion category over `k`; the field `k` is arbitrary.

See more: muger-structure-modular-categories p.4 -/
def IsPremodularCategory (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsPremodular k θ

end TensorCat
