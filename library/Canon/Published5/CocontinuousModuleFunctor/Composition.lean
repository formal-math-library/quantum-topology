/-
Composition of cocontinuous module functors as a balanced functor that commutes with the outer
actions, after Douglas, Schommer-Pries and Snyder, Dualizable tensor categories.
-/
import Canon.Published5.CocontinuousModuleFunctor.CompositionFunctor

/-!
# Composition of module functors as a balanced functor

Let `M`, `N` and `P` be bimodule categories in the presentable setting on which the same tensor
category `C` acts from the left, while `D`, `E` and `E'` act from the right. Composition of
`C`-module functors `M → N → P` is a functor of two variables. It is balanced over `E` and commutes
with the outer actions of `D` and `E'`.

## Main definitions

* `Published5.CocontinuousModuleFunctor.compBalanced M N P`: composition as an `E`-balanced functor
  of `D`–`E'`-bimodule categories.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C D E E' : TensCat k}

namespace CocontinuousModuleFunctor

/-- Composition of module functors `M → N → P` as a functor of two variables
`Fun_C(M, N) × Fun_C(N, P) → Fun_C(M, P)` that is right exact in each variable, balanced over the
tensor category `E` that acts on `N` from the right, and compatible with the two outer actions: of
the tensor category `D` that acts on `M` from the right, and of the tensor category `E'` that acts
on `P` from the right. The balancing is that of `compBalancedFunctor`, and the outer actions are
carried over as by `postcompose` and `precompose`. For `N = C`, where `Fun_C(C, P)` is equivalent to
`P`, this is the balanced functor that sends `F` and an object `p` of `P` to `m ↦ F m ⊙ₗ p`.

See more: dsps-dualizable-tensor-categories p.51
See more: dsps-dualizable-tensor-categories p.44
See more: dsps-dualizable-tensor-categories p.41 -/
noncomputable def compBalanced (M : BimodCatB C D) (N : BimodCatB C E) (P : BimodCatB C E') :
    (F : TensorCat.BalancedFunctor k E.carrier (CocontinuousModuleFunctor M N)
      (CocontinuousModuleFunctor N P) (CocontinuousModuleFunctor M P)) ×
        F.BimoduleStructure D.carrier E'.carrier :=
  ⟨compBalancedFunctor M N P,
    (fun G => (postcompose M G).leftLinear, fun F => (precompose P F).rightLinear), by
    refine ⟨fun d F {G G'} η => ?_, fun {F F'} η G e => ?_, fun d F G e => ?_, fun d F e G => ?_,
      fun F e G e' => ?_⟩
    · change (d ⊙ₗ F).whiskerLeft η ≫ (leftActionCompIso d F G').hom =
        (leftActionCompIso d F G).hom ≫ d ⊴ₗ F.whiskerLeft η
      ext
      simp
    · change whiskerRight η (G ⊙ᵣ e) ≫ (compRightActionIso F' G e).hom =
        (compRightActionIso F G e).hom ≫ whiskerRight η G ⊵ᵣ e
      ext
      simp
    · change (leftActionCompIso d F (G ⊙ᵣ e)).hom ≫ d ⊴ₗ (compRightActionIso F G e).hom =
        (compRightActionIso (d ⊙ₗ F) G e).hom ≫ (leftActionCompIso d F G).hom ⊵ᵣ e ≫
          (TensorCat.BimoduleCategory.middleAssocIso d (F.comp G) e).hom
      ext
      simp
    · change (rightActionCompIso (d ⊙ₗ F) e G).hom ≫ (leftActionCompIso d F (e ⊙ₗ G)).hom =
        whiskerRight (TensorCat.BimoduleCategory.middleAssocIso d F e).hom G ≫
          (leftActionCompIso d (F ⊙ᵣ e) G).hom ≫ d ⊴ₗ (rightActionCompIso F e G).hom
      ext
      simp
    · change (rightActionCompIso F e (G ⊙ᵣ e')).hom ≫
          F.whiskerLeft (TensorCat.BimoduleCategory.middleAssocIso e G e').inv ≫
            (compRightActionIso F (e ⊙ₗ G) e').hom =
        (compRightActionIso (F ⊙ᵣ e) G e').hom ≫ (rightActionCompIso F e G).hom ⊵ᵣ e'
      ext
      simp⟩

end CocontinuousModuleFunctor

end Published5
