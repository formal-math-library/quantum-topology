/-
The balancing of the internal Hom of a bimodule category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.Lemmas.Links2.ModuleCategory.MiddleAssociator
import Canon.Lemmas.TensorCat.ActionAdjunctionRight

/-!
# The balancing of the internal Hom of a bimodule category

Let `M` be a `(C, D)`-bimodule category with internal Homs over `C`. An object of `D` that acts on
the second argument of the internal Hom can be moved to the first argument as its dual.

## Main definition

* `Published2.InternalHom.balancing x y`: the isomorphisms `Hom(m, n ⊙ y) ≅ Hom(m ⊙ x, n)`, natural
  in `m` and `n`, for an object `x` with dual `y`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction TensorCat BimoduleCategory

open scoped MonoidalRightAction

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] (M : Type u) [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]

variable {M} in
/-- The isomorphisms `z ⊙ₗ (m ⊙ᵣ x) ≅ (z ⊙ₗ m) ⊙ᵣ x`, natural in `z`. -/
private def middleIso (m : M) (x : D) :
    actionRight C (m ⊙ᵣ x) ≅ actionRight C m ⋙ MonoidalRightAction.actionRight M x :=
  (NatIso.ofComponents (fun z => middleAssocIso z m x) fun f =>
    MiddleAssociator.naturality_left f m x).symm

variable [HasInternalHom C M]

/-- The canonical isomorphisms `Hom(m, n ⊙ᵣ y) ≅ Hom(m ⊙ᵣ x, n)` of internal Homs over `C`, natural
in `m` and `n`, for objects `x` and `y` of `D` with `y` dual to `x`. Both sides represent the
functor that sends `z` to the set of morphisms `(z ⊙ₗ m) ⊙ᵣ x ⟶ n`: the left hand side by the
duality of `x` and `y`, the right hand side by the isomorphisms `(z ⊙ₗ m) ⊙ᵣ x ≅ z ⊙ₗ (m ⊙ᵣ x)`.

See more: standard textbooks
Convention: `y` is a dual of `x` with coevaluation `𝟙_ D ⟶ x ⊗ y` and evaluation `y ⊗ x ⟶ 𝟙_ D`. -/
noncomputable def balancing (x y : D) [ExactPairing x y] :
    internalHomBifunctor C M ⋙
        (Functor.whiskeringLeft M M C).obj (MonoidalRightAction.actionRight M y) ≅
      (MonoidalRightAction.actionRight M x).op ⋙ internalHomBifunctor C M :=
  NatIso.ofComponents
    (fun m => conjugateIsoEquiv
      ((internalHomAdjunction C m.unop).comp (actionRightAdjunction M x y))
      (internalHomAdjunction C (m.unop ⊙ᵣ x)) (middleIso C m.unop x))
    fun {m m'} f => by
      have h : (middleIso C m'.unop x).hom ≫
          Functor.whiskerRight ((curriedAction C M).flip.map f.unop)
            (MonoidalRightAction.actionRight M x) =
          (curriedAction C M).flip.map (f.unop ⊵ᵣ x) ≫ (middleIso C m.unop x).hom := by
        ext z
        show (middleAssocIso z m'.unop x).inv ≫ (z ⊴ₗ f.unop) ⊵ᵣ x =
          z ⊴ₗ (f.unop ⊵ᵣ x) ≫ (middleAssocIso z m.unop x).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, ← MiddleAssociator.naturality_middle, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      refine (congrArg (· ≫ _) (conjugateEquiv_whiskerRight (internalHomAdjunction C m.unop)
        (internalHomAdjunction C m'.unop) (actionRightAdjunction M x y)
        ((curriedAction C M).flip.map f.unop))).symm.trans ?_
      refine (conjugateEquiv_comp _ ((internalHomAdjunction C m'.unop).comp
        (actionRightAdjunction M x y)) _ _ _).trans ?_
      exact (congrArg _ h).trans (conjugateEquiv_comp _ (internalHomAdjunction C (m.unop ⊙ᵣ x))
        _ _ _).symm

end Published2.InternalHom
