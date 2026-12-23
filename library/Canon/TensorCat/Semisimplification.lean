/-
The semisimplification of a spherical tensor category.
-/
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientMonoidal

/-!
# The semisimplification of a spherical tensor category

A morphism `f : X ⟶ Y` of a spherical tensor category `C` over a field `k` is negligible when
the trace of `f ≫ g` is zero for every `g : Y ⟶ X`.  The negligible morphisms form a tensor
ideal, and the semisimplification of `C` is the quotient of `C` by this ideal: the objects are
those of `C`, the morphisms from `X` to `Y` are the morphisms of `C` modulo the negligible ones,
and composition and the tensor product are induced by those of `C`.

## Main definition

* `TensorCat.Semisimplification k C`: the semisimplification of `C`, a linear monoidal category
  over `k`.  It is the quotient `CategoryTheory.TensorIdeal.Quotient` of `C` by the tensor ideal
  `CategoryTheory.TensorIdeal.negligible k C`; the semisimplification functor from `C` to it is
  the quotient functor `CategoryTheory.TensorIdeal.quotientFunctor` of that ideal, a monoidal
  functor that is the identity on objects.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The *semisimplification* of a spherical tensor category `C` over a field `k`: the quotient
of `C` by the tensor ideal of its negligible morphisms, a linear monoidal category over `k`.
Its objects are the objects of `C`; its morphisms from `X` to `Y` are the morphisms of `C` from
`X` to `Y` modulo the negligible ones; composites and tensor products of morphisms are computed
on representatives, and the tensor product of objects, the unit object, the associator and the
unitors are those of `C`.

See more: etingof-ostrik-semisimplification p.5
See more: etingof-ostrik-semisimplification p.4
See more: egno-tensor-categories p.253
See more: etingof-ostrik-semisimplification p.5
Convention: wider than the source, `C` is any pivotal rigid linear monoidal category over any field, not assumed abelian or spherical; the negligible ideal is `CategoryTheory.TensorIdeal.negligible`, so that where the negligible morphisms do not form a tensor ideal (they do in every spherical category) the zero ideal is taken and the result is `C` itself. -/
noncomputable abbrev Semisimplification (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] :
    LinearMonoidalCat.{w, v, u} k :=
  (TensorIdeal.negligible k C).Quotient

end TensorCat
