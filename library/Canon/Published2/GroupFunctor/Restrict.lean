/-
Restriction of representations along a morphism of group functors, and external tensor products.
-/
import Canon.Published2.GroupFunctor.Monoidal

/-!
# Restriction and external tensor products

A morphism `α : H ⟶ G` of group functors over a commutative ring turns every representation of `G`
into one of `H`, in which a point acts through its image under `α`.  If a group functor `G` comes
with morphisms to `G₁` and `G₂`, for instance as their product, then the tensor product of a
representation of `G₁` and one of `G₂` is a representation of `G`.

## Main definitions

* `Published2.GroupFunctor.Rep.restrict α`: the restriction functor.
* `Published2.GroupFunctor.Rep.externalProduct α β`: the external tensor product.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G G₁ G₂ H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The **restriction functor** along a morphism `α : H ⟶ G` of group functors: the representation
`V` of `G` becomes the representation of `H` on the same module in which `h` acts as `α h`.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Guillou, Equivariant homotopy and cohomology -/
def restrict (α : H ⟶ G) : Rep G ⥤ Rep H where
  obj V := ⟨V, α ≫ V.ρ⟩
  map f := ⟨f.1, fun R h => f.2 R ((α.app R).hom h)⟩

theorem restrict_act (α : H ⟶ G) (V : Rep G) (R : CommAlgCat.{u} k) (h : H.obj R) :
    ((restrict α).obj V).act R h = V.act R ((α.app R).hom h) := rfl

/-- The **external tensor product** of a representation `V` of `G₁` and a representation `W` of
`G₂`, as a functor of `V` and `W`: the representation of `G` on `V ⊗ W` in which a point acts on `V`
through `α : G ⟶ G₁` and on `W` through `β : G ⟶ G₂`.  The usual case is that of the product of
`G₁` and `G₂` with its projections.

See more: standard textbooks -/
def externalProduct (α : G ⟶ G₁) (β : G ⟶ G₂) : Rep G₁ ⥤ Rep G₂ ⥤ Rep G :=
  restrict α ⋙ curriedTensor (Rep G) ⋙ (Functor.whiskeringLeft _ _ _).obj (restrict β)

end Published2.GroupFunctor.Rep
