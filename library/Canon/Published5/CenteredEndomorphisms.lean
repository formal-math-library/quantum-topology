/-
The morphism of centered bimodule categories that sends an object to its right action, after
Brochier, Jordan and Snyder, On dualizability of braided tensor categories.
-/
import Canon.Published5.CenteredModuleFunctors
import Canon.Published5.CocontinuousModuleFunctor.Unit

/-!
# The right action as a morphism to the module endofunctors

Let `M` be a centered `C`–`D`-bimodule category.  The objects of `D`, acting on `M` from the right,
are cocontinuous `C`-module functors from `M` to `M`, and this gives a morphism of centered bimodule
categories from `D` to the module endofunctors of `M`.

## Main definitions

* `Published5.CenteredBimodule.toEndomorphisms hC M hM`: the morphism `d ↦ (m ↦ m ⊙ᵣ d)` of centered
  bimodule categories.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor CocontinuousModuleFunctor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredBimodule

/-- The morphism of centered bimodule categories from the identity bimodule category of `D` to the
category of module endofunctors of a centered `C`–`D`-bimodule category `M` that sends an object `d`
of `D` to its right action `m ↦ m ⊙ᵣ d` on `M`.  The middle associators of `M` make `m ↦ m ⊙ᵣ d` a
`C`-module functor, and the associators of the right action make `d ↦ (m ↦ m ⊙ᵣ d)` a functor of
`D`–`D`-bimodule categories.  This is the first of the two maps that make up the coevaluation of `M`
and its dual.

See more: brochier-jordan-snyder-dualizability p.60
See more: brochier-jordan-snyder-dualizability p.53 -/
noncomputable def toEndomorphisms (hC : IsCpRigid k C.carrier) (M : CenteredBimod C D)
    (hM : HasEnoughCompactProjectives k M.carrier) :
    CenteredBimod.regular D ⟶ moduleFunctors hC M hM M where
  toHom := ⟨unitBimoduleFunctor M.toBimodCatB, (isCocontinuousLinear_unitFunctor _).2.2⟩
  centering_comm p d := by
    change actionRightMap M.toBimodCatB ((D.functor.obj p).2.β d).hom ≫
        (actionRightTensor M.toBimodCatB d (D.functor.obj p).1).hom =
      (actionRightTensor M.toBimodCatB (D.functor.obj p).1 d).hom ≫
        (centering M M p (actionRight M.toBimodCatB d)).hom
    ext m
    rw [natTrans_comp, natTrans_comp, NatTrans.comp_app, NatTrans.comp_app]
    refine ((congrArg₂ (· ≫ ·) (natTrans_actionRightMap_app _ m)
      (natTrans_actionRightTensor_hom_app _ _ m)).trans ?_).trans
        (congrArg₂ (· ≫ ·) (natTrans_actionRightTensor_hom_app _ _ m)
          (natTrans_centering_hom_app M M p _ m)).symm
    exact exchange_actionRight (M.centering_right p m d)

end CenteredBimodule

end Published5
