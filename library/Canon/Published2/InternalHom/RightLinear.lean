/-
The internal Hom as a module functor in its first argument.
-/
import Canon.Lemmas.Links2.InternalHom.DualLinear
import Canon.Published2.ModuleCategory.DualBimodule
import Canon.TensorCat.BimoduleBalanced

/-!
# The internal Hom is a module functor in its first argument

Let a monoidal category `C` with left duals act on the left on a category `M` with internal Homs.
The opposite category of `M` is a right module category with the action
`op m ⊙ᵣ c = op (ᘁc ⊙ₗ m)`.

## Main definition

* `Published2.InternalHom.rightLinear`: the functor `op m ↦ Hom(m, n)` as a functor of right module
  categories over `C`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped MonoidalRightAction

universe v₁ u₁ v₂ u₂

attribute [local instance] DualBimodule.rightAction in
/-- For an object `n` of `M`, the functor `op m ↦ Hom(m, n)` from the opposite category of `M`, with
the right action `op m ⊙ᵣ c = op (ᘁc ⊙ₗ m)`, to `C` is a functor of right module categories: its
structure isomorphisms are the canonical isomorphisms `Hom(ᘁc ⊙ₗ m, n) ≅ Hom(m, n) ⊗ c`.

See more: egno-tensor-categories p.164
Convention: the left dual `ᘁc` of `c` has the evaluation `c ⊗ ᘁc ⟶ 𝟙_ C`. -/
@[reducible]
noncomputable def rightLinear (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    [HasInternalHom C M] (n : M) :
    Functor.RightLinear ((internalHomBifunctor C M).flip.obj n) C :=
  have e {X Y X' Y' : C} (i : X ≅ Y) (i' : X' ≅ Y') {f : X ⟶ X'} {g : Y ⟶ Y'}
      (h : g ≫ i'.inv = i.inv ≫ f) : f ≫ i'.hom = i.hom ≫ g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  TensorCat.rightLinearOfLineator _ (fun p c => ((actDualIso M (ᘁc : C) c).app p).app n)
    (fun p {c c'} f => e _ _
      (dualMap_mate f (ᘁf) (leftAdjointMate_comp_evaluation f).symm p.unop n))
    (fun f c => congrArg (fun t => t.app n) ((actDualIso M (ᘁc : C) c).hom.naturality f))
    (fun p c c' => (e (((actDualIso M (ᘁ(c ⊗ c') : C) (c ⊗ c')).app p).app n)
      (((actDualIso M (ᘁc' : C) c').app (p ⊙ᵣ c)).app n ≪≫
        whiskerRightIso (((actDualIso M (ᘁc : C) c).app p).app n) c')
      (dualMap_tensor (leftDualTensorIso c c').inv
        ((areMates_leftDualTensorIso_inv c c').trans (by
          rw [id_whiskerRight, Category.id_comp, ExactPairing.tensor_evaluation]; monoidal))
        p.unop n).symm).symm)
    (fun p => ((Iso.inv_comp_eq _).1 (dualMap_unit (leftDualUnitIso C).inv
      (areMates_leftDualUnitIso_inv.trans (by
        rw [id_whiskerRight, Category.id_comp, unitors_equal]; rfl)) p.unop n)).symm)

end Published2.InternalHom
