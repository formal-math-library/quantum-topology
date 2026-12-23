import Canon.Lemmas.Links2.GroupFunctor.Translate
import Canon.Published2.GroupFunctor.Rep

/-!
# The regular representations of an affine group scheme

An affine group scheme acts on its coordinate ring by translation of functions, from the left, from
the right, from both sides or by conjugation.

## Main definitions

* `Published2.GroupFunctor.Rep.regular α β`: the functions on `G`, moved by a group functor through
  two homomorphisms to `G`.
-/

universe u

noncomputable section

namespace Published2.GroupFunctor.Rep

open CategoryTheory TensorProduct

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O] {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The **regular representation** on the coordinate ring `O` of an affine group scheme
`G = Spec O`, for two homomorphisms `α` and `β` from a group functor `H` to `G`: an element `h` of
`H` sends the function `f` to the function `x ↦ f (α(h)⁻¹ x β(h))`. For `H = G` it is the left
regular representation if `α` is the identity and `β` is trivial, the right regular one if `α` is
trivial and `β` is the identity, and the representation by conjugation if both are the identity.

See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Examples 2.9
Convention: a standard treatment has the left and the right regular representation and the one by conjugation, which are those of the three pairs above. -/
def regular (α β : H ⟶ AffineGroup.points k O) : Rep H where
  carrier := O
  ρ := representationOfEnd
    (fun R =>
      { toFun h := (translate (α.app R h) (β.app R h)).toLinearMap
        map_one' := by
          rw [map_one, map_one]
          exact congrArg AlgHom.toLinearMap translate_one
        map_mul' h h' := by
          rw [map_mul, map_mul]
          exact congrArg AlgHom.toLinearMap (translate_mul _ _ _ _) })
    fun φ h f =>
      (congrArg₂ (fun a b => translate a b (1 ⊗ₜ f)) (ConcreteCategory.congr_hom (α.naturality φ) h)
        (ConcreteCategory.congr_hom (β.naturality φ) h)).trans (translate_map φ.hom _ _ f)

end Published2.GroupFunctor.Rep
