/-
The distinguished basis of the Grothendieck group of an abelian category.
-/
import Canon.Lemmas.Links3.Category.SimpleClassBasis

/-!
# The distinguished basis of the Grothendieck group

The Grothendieck group of an abelian category in which every object has finite length is free
abelian on the isomorphism classes of simple objects.

## Main definition

* `Published3.GrothendieckGroup.basis`: the basis of the classes of simple objects.
-/

open CategoryTheory CategoryTheory.Abelian TensorCat

namespace Published3.GrothendieckGroup

universe v u

/-- The **distinguished basis** of the Grothendieck group of an abelian category `C` in which every
object has finite length: a basis over the integers, indexed by the isomorphism classes of simple
objects, whose member at a class is the element `[S]` of the Grothendieck group for the simple
objects `S` of that class.

See more: egno-tensor-categories p.22
Convention: the source defines the group as the free abelian group on these classes; here the group has the classes of all objects as generators and the short exact sequences as relations, and the basis shows that the two agree. -/
noncomputable def basis {C : Type u} [Category.{v} C] [Abelian C]
    (hC : ∀ X : C, HasFiniteLength X) :
    Module.Basis (SimpleClass C) ℤ (Export.GrothendieckGroup C) :=
  .mk (v := fun a : SimpleClass C => grothendieckClass a.out)
    (linearIndependent_out hC) (span_range_out hC)

end Published3.GrothendieckGroup
