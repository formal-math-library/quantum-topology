/-
Semisimple classes of objects of a monoidal linear category.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Semisimple classes of objects

The ground ring of a monoidal category with additive tensor product is the ring of the endomorphisms
of its unit object, which acts on all morphisms by the tensor product. An object is simple when its
endomorphisms are the multiples of its identity by elements of the ground ring. A full subcategory
is semisimple when its objects are direct sums of finitely many of its simple objects and two simple
objects that are not isomorphic have no non-zero morphism between them. The homogeneous objects of a
generic degree of a graded category form such a class in the construction of the modified
6j-symbols, while the whole category need not be semisimple.

## Main definitions

* `FurtherTheory.IsSemisimpleClass k D`: the full subcategory with the objects `D` of a monoidal
  category with the ground ring `k` is semisimple.
-/

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- The full subcategory of a monoidal category with the ground ring `k` whose objects are those of
the class `D` is *semisimple* when every object of `D` is a direct sum of finitely many simple
objects of `D` and every morphism between simple objects of `D` that are not isomorphic is zero. An
object is simple when every endomorphism is a multiple of its identity by an element of `k`.

See more: costantino-geer-patureau-surgery-non-semisimple p.22
Convention: the scalars are any commutative ring `k` over which the category is linear; the source has the case where `k` is the ring `End(I)` of the endomorphisms of the unit object, acting by the tensor product, and the first condition demands this case. The category need not be ribbon. -/
structure IsSemisimpleClass (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (D : ObjectProperty C) : Prop where
  /-- The ring `k` is the ground ring: it is the ring of the endomorphisms of the unit object, and
  acts on the morphisms by the tensor product. -/
  exists_ringEquiv_end : ∃ e : k ≃+* End (𝟙_ C), ∀ (a : k) {V W : C} (f : V ⟶ W),
    a • f = (λ_ V).inv ≫ (e a ⊗ₘ f) ≫ (λ_ W).hom
  /-- Every object of the class is a direct sum of finitely many simple objects of the class. -/
  exists_directSum : ∀ V : C, D V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
    b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, D (W i) ∧ Submodule.span k {𝟙 (W i)} = ⊤
  /-- Simple objects of the class that are not isomorphic have no non-zero morphism. -/
  hom_eq_zero : ∀ V W : C, D V → D W → Submodule.span k {𝟙 V} = ⊤ →
    Submodule.span k {𝟙 W} = ⊤ → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0

end FurtherTheory
