/-
The internal hom from a representation of one factor of a product of group functors.
-/
import Canon.Lemmas.Links2.GroupFunctor.HomSnd

/-!
# The internal hom from a representation of a factor

Let `G₁` and `G₂` be group functors over a field `k`, for instance affine group schemes.  The
representations of `G₁` act on those of the product `G₁ × G₂` by external tensor products.  For a
representation `X` of `G₁ × G₂` and a finite-dimensional representation `b` of `G₂` the linear maps
from `b` to `X` that commute with `G₂` form a representation of `G₁`, the internal hom.

## Main definitions

* `Published2.GroupFunctor.Rep.internalHom b`: the functor from the representations of `G₁ × G₂` to
  those of `G₁` that sends `X` to the morphisms from `b` to `X`.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (b : Rep G₂)
  [Module.Finite k b]

/-- The **internal hom** from a finite-dimensional representation `b` of `G₂`: the functor that
sends a representation `X` of `G₁ × G₂` to the space of the morphisms from `b` to `X` as
representations of `G₂`, on which a point `g` of `G₁` acts by composition, `f ↦ g ∘ f`.

See more: egno-tensor-categories p.164
Convention: the module category is that of the representations of `G₁ × G₂`, on which the representations of `G₁` act by tensor products, and the first object is `b` with the trivial action of `G₁`. -/
def internalHom : Rep (G₁ ⊗ G₂) ⥤ Rep G₁ where
  obj X :=
    { carrier := b ⟶ (restrict (inr G₁ G₂)).obj X
      ρ := representationOfEnd (fun R => homEnd (N := homSnd b X)
        ((X.act R).comp ((inl G₁ G₂).app R).hom) (act_comp_homSnd_mem b X R)) fun φ g f =>
          homEnd_map φ.hom (((restrict (inl G₁ G₂)).obj X).act_map φ g) f }
  map f := ⟨Linear.rightComp k b ((restrict (inr G₁ G₂)).map f), fun R g =>
    homEnd_comp_baseChange (f := f.1) (fun _ => rfl) (f.2 R (((inl G₁ G₂).app R).hom g))⟩

end Published2.GroupFunctor.Rep
