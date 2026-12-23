/-
Splitting families of simple objects.
-/
import Canon.TensorCat.SemisimpleSpherical

/-!
# Splitting families of simple objects

A family of simple objects splits a linear category when its members are pairwise non-isomorphic
and every space of morphisms is decomposed by composition through them.  Colouring sums, such as
the Kirby colour and the state sums, run over such a family.

## Main definition

* `CategoryTheory.IsSimpleSplittingFamily k J`: `J` is a splitting family of simple objects.
-/

universe w v u

namespace CategoryTheory

/-- A family `J` of objects of a `k`-linear category is a splitting family of simple objects when
the endomorphisms of each member are the scalars, no two members are isomorphic, and for all
objects `X` and `Y` composition maps the direct sum over `a` of the spaces
`(X ⟶ J a) ⊗ (J a ⟶ Y)` bijectively onto `X ⟶ Y`.

See more: barrett-westbury-pl-invariants p.8
Convention: simple means that the endomorphisms are the scalars, as in the source, where Lemma 2.11 derives it for every member; the category is any linear category, without spherical structure or direct sums. -/
def IsSimpleSplittingFamily (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type*} (J : ι → C) : Prop :=
  (∀ a, IsSimpleObject k (J a)) ∧ IsSplittingFamily k J

end CategoryTheory
