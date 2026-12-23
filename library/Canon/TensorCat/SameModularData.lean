import Canon.TensorCat.Modular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Categories with the same modular data

Mignard and Schauenburg compare modular categories by their modular data, the S-matrix of the
traces of the double braidings and the diagonal T-matrix of the twists. Both matrices are
indexed by the isomorphism classes of simple objects, and the two index sets have nothing to do
with each other, so two categories share their modular data when one bijection of the index
sets carries both matrices of the one to those of the other.

They work over the complex numbers (`Complex.isAlgClosed`); the definition takes any algebraically
closed field.

## Main definition

* `TensorCat.HaveSameModularData k θ θ'`: the categories with twists `θ` and `θ'` share their
  modular data.
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Two pre-modular categories `C` and `D` over an algebraically closed field `k`, fusion categories
with ribbon twists `θ` and `θ'`, have the same modular data when some bijection `f` from the
isomorphism classes of simple objects of `C` to those of `D` preserves both matrices:
`S'_{f a, f b} = S_{a, b}` for all classes `a`, `b`, where `S_{a, b}` is the trace of the double
braiding of `a` and `b` (`TensorCat.sMatrix`), and `θ'_{f a} = θ_a` for every class `a`, where `θ_a`
is the scalar of the twist on a simple object of the class (`TensorCat.twistScalar`).  The source's
field is that of the complex numbers.  Over an algebraically closed field, as there, a simple object
has only scalar endomorphisms, so the twist acts on it by a scalar.

Convention: any pre-modular categories are compared (the source's are modular: `S` non-degenerate); `S` is unnormalised; of the source's two descriptions of `T`, the kink (p. 1, its trace is dimension times scalar) and the twist's scalar on a simple (p. 6), the second is taken; one bijection carries both.

See more: mignard-schauenburg-modular-categories-are p.6, mignard-schauenburg-modular-categories-are p.1 -/
def HaveSameModularData (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  IsPremodular k θ ∧ IsPremodular k θ' ∧ ∃ f : SimpleClass C ≃ SimpleClass D,
    (∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) ∧
      ∀ a, twistScalar k θ' (f a).out = twistScalar k θ a.out

end TensorCat
