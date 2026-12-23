import Canon.TensorCat.QuotientMonoidal
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# The quotient monoidal category by a tensor ideal, with its quotient functor

For a tensor ideal `I` of a linear monoidal category `C` over a field, the quotient `C/I` and
the canonical monoidal functor `C ⥤ C/I` are given together, as one piece of data.
-/

namespace CategoryTheory

namespace TensorIdeal

universe w v u

/-- The quotient monoidal category `C/I` of a linear monoidal category `C` over a field `k` by
a tensor ideal `I`, together with the canonical quotient functor: the linear monoidal category
whose objects are those of `C` and whose morphisms from `X` to `Y` are the morphisms of `C`
modulo the subspace `I.hom X Y`, with composition and tensor product computed on
representatives, and the monoidal functor `C ⥤ C/I` that leaves every object unchanged and
sends a morphism to its class.

See more: etingof-ostrik-semisimplification p.3
See more: etingof-ostrik-semisimplification p.4
See more: etingof-ostrik-semisimplification p.3 -/
def quotientCategory {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (I : TensorIdeal k C) : (D : LinearMonoidalCat.{w, v, u} k) × (F : C ⥤ D) × F.Monoidal :=
  ⟨I.Quotient, I.quotientMonoidalFunctor⟩

end TensorIdeal

end CategoryTheory
