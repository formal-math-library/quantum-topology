/-
The internal Hom of a bimodule category as a balanced functor.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Links2.InternalHom.Pairing
import Canon.TensorCat.Balanced

/-!
# The internal Hom pairing

Let `M` be a `(C, D)`-bimodule category with internal Homs over `C`. The internal Hom pairs `M` with
its dual, the opposite category of `M` with the left action `d ⊙ₗ op m = op (m ⊙ᵣ ᘁd)` of `D`.

## Main definition

* `Published2.InternalHom.pairing`: the `D`-balanced functor `(m, op p) ↦ Hom(p, m)`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction TensorCat

open scoped MonoidalRightAction

universe w v u

attribute [local instance] Linear.opLinear DualBimodule.leftAction in
/-- The internal Hom of a `(C, D)`-bimodule category `M` over `C`, as a `D`-balanced functor
`(m, op p) ↦ Hom(p, m)` from the product of `M` and its dual to `C`. Its balancing is the canonical
isomorphism `Hom(p, m ⊙ᵣ d) ≅ Hom(p ⊙ᵣ ᘁd, m)`.

See more: standard textbooks
Convention: that the internal Hom is linear and right exact in each variable is an assumption. -/
noncomputable def pairing (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [LeftRigidCategory D] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [HasInternalHom C M] (h : IsRightExactBilinear k (internalHomBifunctor C M).flip) :
    TensorCat.BalancedFunctor k D M Mᵒᵖ C where
  functor := (internalHomBifunctor C M).flip
  isRightExactBilinear := h
  balancing m d p := ((balancing C M (ᘁd) d).app p).app m
  balancing_naturality {m m' d d' p p'} f g h := by
    have h1 : (internalHomFunctor C p.unop).map (f ⊵ᵣ d) ≫ balancingMap C (ᘁd : D) d p.unop m' =
        balancingMap C (ᘁd : D) d p.unop m ≫ (internalHomFunctor C (p.unop ⊙ᵣ (ᘁd : D))).map f :=
      ((balancing C M (ᘁd) d).hom.app p).naturality f
    have h2 : pre C h.unop (m' ⊙ᵣ d') ≫ balancingMap C (ᘁd' : D) d' p'.unop m' =
        balancingMap C (ᘁd' : D) d' p.unop m' ≫ pre C (h.unop ⊵ᵣ (ᘁd' : D)) m' :=
      congrArg (fun t => t.app m') ((balancing C M (ᘁd') d').hom.naturality h)
    have h3 := balancingMap_mate C g (ᘁg) (leftAdjointMate_comp_evaluation g).symm p.unop m'
    show (internalHomFunctor C p.unop).map (f ⊙ᵣₘ g) ≫ pre C h.unop (m' ⊙ᵣ d') ≫
        balancingMap C (ᘁd' : D) d' p'.unop m' =
      balancingMap C (ᘁd : D) d p.unop m ≫ (internalHomFunctor C (p.unop ⊙ᵣ (ᘁd : D))).map f ≫
        pre C (h.unop ⊵ᵣ (ᘁd' : D) ≫ p.unop ⊴ᵣ (ᘁg)) m'
    rw [h2, MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc, reassoc_of% h3,
      reassoc_of% h1, pre_comp]
  pentagon m d d' p :=
    balancingMap_tensor C (leftDualTensorIso d d').inv
      ((areMates_leftDualTensorIso_inv d d').trans (by
        rw [id_whiskerRight, Category.id_comp, ExactPairing.tensor_evaluation]; monoidal)) p.unop m
  triangle m p :=
    balancingMap_unit C (leftDualUnitIso D).inv
      (areMates_leftDualUnitIso_inv.trans (by
        rw [id_whiskerRight, Category.id_comp, unitors_equal]; rfl)) p.unop m

end Published2.InternalHom
