/-
Evaluation of cocontinuous module functors as a balanced functor that commutes with the outer
actions, after Douglas, Schommer-Pries and Snyder, Dualizable tensor categories.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# Evaluation of module functors as a balanced functor

Let `M` be a `C`–`D`-bimodule category and `L` a `C`–`E`-bimodule category in the presentable
setting. Evaluation sends an object `m` of `M` and a `C`-module functor `F : M → L` to `F m`. Since
`F (m ⊙ᵣ d)` is the value of `d ⊙ₗ F` at `m`, evaluation is balanced over `D`, and it commutes with
the outer actions of `C` and `E`. For `L = C` it is the functor that underlies the counit of the
adjunction between `M` and its functor dual.

## Main definitions

* `Published5.CocontinuousModuleFunctor.evaluation M L`: evaluation as a functor of two variables.
* `Published5.CocontinuousModuleFunctor.evalBimoduleBalanced M L`: evaluation as a `D`-balanced
  functor of `C`–`E`-bimodule categories.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

namespace CocontinuousModuleFunctor

/-- Evaluation `(m, F) ↦ F m` of module functors, as a functor of two variables. -/
@[simps]
noncomputable def evaluation (M : BimodCatB C D) (L : BimodCatB C E) :
    M.carrier ⥤ CocontinuousModuleFunctor M L ⥤ L.carrier where
  obj m :=
    { obj F := F.functor.obj m
      map η := (natTrans η).app m }
  map f := { app F := F.functor.map f }

/-- Evaluation of module functors is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_evaluation (M : BimodCatB C D) (L : BimodCatB C E) :
    IsCocontinuousBilinear k (evaluation M L) :=
  ⟨fun m => isCocontinuousLinear_evaluation M L m, fun F => F.isCocontinuousLinear⟩

/-- Evaluation `(m, F) ↦ F m` as a balanced functor. The balancing is the identity, since
`F (m ⊙ᵣ d)` is the value of `d ⊙ₗ F` at `m`. -/
noncomputable def evalBalancedFunctor (M : BimodCatB C D) (L : BimodCatB C E) :
    TensorCat.BalancedFunctor k D.carrier M.carrier (CocontinuousModuleFunctor M L) L.carrier where
  functor := evaluation M L
  isRightExactBilinear := (isCocontinuousBilinear_evaluation M L).isRightExactBilinear
  balancing m d F := Iso.refl (F.functor.obj (m ⊙ᵣ d))
  balancing_naturality {m m' d d' F F'} f g h := by
    change F.functor.map (f ⊙ᵣₘ g) ≫ (natTrans h).app (m' ⊙ᵣ d') ≫ 𝟙 _ =
      𝟙 _ ≫ F.functor.map (f ⊵ᵣ d) ≫ (natTrans (g ⊙ₗₘ h)).app m'
    simp [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
  pentagon m d d' F := by
    change F.functor.map (αᵣ m d d').hom ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (natTrans (αₗ d d' F).hom).app m
    simp
  triangle m F := by
    change 𝟙 _ ≫ (natTrans (λₗ[D.carrier] F).hom).app m = F.functor.map (ρᵣ m).hom
    simp

/-- Evaluation at a fixed object `m` commutes with the outer right action, since the value of
`F ⊙ᵣ e` at `m` is `F m ⊙ᵣ e`. -/
@[reducible]
noncomputable def evalRightLinear {M : BimodCatB C D} (L : BimodCatB C E) (m : M.carrier) :
    ((evaluation M L).obj m).RightLinear E.carrier :=
  TensorCat.rightLinearOfLineator _ (fun F e => Iso.refl (F.functor.obj m ⊙ᵣ e))
    (fun F {e e'} f => by
      change (natTrans (F ⊴ᵣ f)).app m ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.obj m ⊴ᵣ f
      simp)
    (fun {F F'} η e => by
      change (natTrans (η ⊵ᵣ e)).app m ≫ 𝟙 _ = 𝟙 _ ≫ (natTrans η).app m ⊵ᵣ e
      simp)
    (fun F e e' => by
      change 𝟙 _ ≫ (αᵣ (F.functor.obj m) e e').hom =
        (natTrans (αᵣ F e e').hom).app m ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ e'
      simp)
    (fun F => by
      change 𝟙 _ ≫ (ρᵣ (F.functor.obj m)).hom = (natTrans (ρᵣ[E.carrier] F).hom).app m
      simp)

/-- Evaluation `(m, F) ↦ F m` as a functor `M × Fun_C(M, L) → L` of two variables that is right
exact in each variable, balanced over the tensor category `D` that acts on `M` from the right, and
compatible with the two outer actions: of `C`, through the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` of
the module functors, and of the tensor category `E` that acts on `L` from the right, through the
identities `(F ⊙ᵣ e) m = F m ⊙ᵣ e`.

See more: dsps-dualizable-tensor-categories p.70
See more: dsps-dualizable-tensor-categories p.71
See more: brochier-jordan-snyder-dualizability p.52 -/
noncomputable def evalBimoduleBalanced (M : BimodCatB C D) (L : BimodCatB C E) :
    (F : TensorCat.BalancedFunctor k D.carrier M.carrier (CocontinuousModuleFunctor M L)
      L.carrier) × F.BimoduleStructure C.carrier E.carrier :=
  ⟨evalBalancedFunctor M L, (fun F => F.leftLinear, fun m => evalRightLinear L m), by
    refine ⟨fun c m {F F'} η => ?_, fun {m m'} f F e => ?_, fun c m F e => ?_,
      fun c m d F => ?_, fun m d F e => ?_⟩
    · change (natTrans η).app (c ⊙ₗ m) ≫ δₗ F'.functor c m =
        δₗ F.functor c m ≫ c ⊴ₗ (natTrans η).app m
      exact (isLeftModuleTransformation η c m).symm
    · change F.functor.map f ⊵ᵣ e ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map f ⊵ᵣ e
      simp
    · change δₗ (F ⊙ᵣ e).functor c m ≫ c ⊴ₗ 𝟙 _ =
        𝟙 _ ≫ δₗ F.functor c m ⊵ᵣ e ≫
          (TensorCat.BimoduleCategory.middleAssocIso c (F.functor.obj m) e).hom
      simp
    · change 𝟙 _ ≫ δₗ (d ⊙ₗ F).functor c m =
        F.functor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫
          δₗ F.functor c (m ⊙ᵣ d) ≫ c ⊴ₗ 𝟙 _
      simp
    · change 𝟙 _ ≫ (natTrans (TensorCat.BimoduleCategory.middleAssocIso d F e).inv).app m ≫ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ⊵ᵣ e
      simp⟩

end CocontinuousModuleFunctor

end Published5
