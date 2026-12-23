/-
The internal Hom out of an object acted on by an object with a dual.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Internal Homs and duals

Let a monoidal category `C` act on the left on a category `M` with internal Homs. An object of `C`
that acts on the first argument of the internal Hom can be taken out of it as its dual.

## Main definition

* `Published2.InternalHom.actDualIso x y`: the isomorphisms `Hom(x ⊙ m, n) ≅ Hom(m, n) ⊗ y`, natural
  in `m` and `n`, for an object `y` dual to `x`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The associativity isomorphisms `(z ⊗ x) ⊙ₗ m ≅ z ⊙ₗ (x ⊙ₗ m)`, natural in `z`. -/
private def assocIso (x : C) (m : M) : tensorRight x ⋙ actionRight C m ≅ actionRight C (x ⊙ₗ m) :=
  NatIso.ofComponents (fun z => αₗ z x m) fun {z z'} f => by
    show (f ▷ x) ⊵ₗ m ≫ (αₗ z' x m).hom = (αₗ z x m).hom ≫ f ⊵ₗ (x ⊙ₗ m)
    rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

variable [HasInternalHom C M]

variable (M) in
/-- The canonical isomorphisms `Hom(x ⊙ₗ m, n) ≅ Hom(m, n) ⊗ y`, natural in `m` and `n`, for an
object `y` dual to `x`. Both sides represent the functor that sends `z` to the set of morphisms
`z ⊙ₗ (x ⊙ₗ m) ⟶ n`: the right hand side by the duality of `x` and `y` and by the associativity
isomorphisms `(z ⊗ x) ⊙ₗ m ≅ z ⊙ₗ (x ⊙ₗ m)`.

See more: egno-tensor-categories p.164
Convention: `y` is a dual of `x` with coevaluation `𝟙_ C ⟶ x ⊗ y` and evaluation `y ⊗ x ⟶ 𝟙_ C`; in Mathlib it is called a right dual. -/
noncomputable def actDualIso (x y : C) [ExactPairing x y] :
    (actionLeft M x).op ⋙ internalHomBifunctor C M ≅
      internalHomBifunctor C M ⋙ (Functor.whiskeringRight M C C).obj (tensorRight y) :=
  NatIso.ofComponents
    (fun m => conjugateIsoEquiv (internalHomAdjunction C (x ⊙ₗ m.unop))
      ((tensorRightAdjunction x y).comp (internalHomAdjunction C m.unop)) (assocIso x m.unop))
    fun {m m'} f => by
      have h : (assocIso x m'.unop).hom ≫ (curriedAction C M).flip.map (x ⊴ₗ f.unop) =
          (tensorRight x).whiskerLeft ((curriedAction C M).flip.map f.unop) ≫
            (assocIso x m.unop).hom := by
        ext z
        show (αₗ z x m'.unop).hom ≫ z ⊴ₗ (x ⊴ₗ f.unop) =
          (z ⊗ x) ⊴ₗ f.unop ≫ (αₗ z x m.unop).hom
        rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      refine (conjugateEquiv_comp _ _ _ _ _).trans ?_
      refine (congrArg _ h).trans ?_
      refine (conjugateEquiv_comp _ ((tensorRightAdjunction x y).comp
        (internalHomAdjunction C m.unop)) _ _ _).symm.trans ?_
      exact congrArg _ (conjugateEquiv_whiskerLeft (internalHomAdjunction C m.unop)
        (internalHomAdjunction C m'.unop) (tensorRightAdjunction x y)
        ((curriedAction C M).flip.map f.unop))

end Published2.InternalHom
