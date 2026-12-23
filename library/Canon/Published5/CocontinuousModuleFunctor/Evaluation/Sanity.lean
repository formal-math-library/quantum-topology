/-
Tests for evaluation of module functors as a balanced functor.
-/
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Published5.CocontinuousModuleFunctor.Category.Sanity
import Canon.Published5.CocontinuousModuleFunctor.Evaluation

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.Evaluation`

* Evaluation is linear and preserves small colimits in each variable. It is the functor
  `LeftModuleFunctor.evaluation` of right exact module functors, restricted to those that preserve
  small colimits.
* The value of the identity functor at `m` is `m`, and the value of `m' ↦ m' ⊙ᵣ d` at `m` is
  `m ⊙ᵣ d`.
* On a tensor category `C` the value of `F` at `c` is `c ⊙ₗ F 𝟙`.
* For `L = C` evaluation is the balanced functor from `M × Fun_C(M, C)` to `C`.
* The left action is carried over by the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` of the module
  functors, the right action and the balancing by identities.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- Evaluation is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_evalBimoduleBalanced (M : BimodCatB C D) (L : BimodCatB C E) :
    IsCocontinuousBilinear k (evalBimoduleBalanced M L).1.functor :=
  isCocontinuousBilinear_evaluation M L

/-- Evaluation is the restriction of the evaluation of right exact module functors. -/
theorem evalBimoduleBalanced_functor_obj (M : BimodCatB C D) (L : BimodCatB C E) (m : M.carrier) :
    (evalBimoduleBalanced M L).1.functor.obj m =
      toLeftModuleFunctor M L ⋙ LeftModuleFunctor.evaluation.obj m :=
  rfl

/-- The value of the identity functor at `m` is `m`. -/
theorem nonempty_evalBimoduleBalanced_id_iso (M : BimodCatB C D) (m : M.carrier) :
    Nonempty (((evalBimoduleBalanced M M).1.functor.obj m).obj (id M) ≅ m) :=
  ⟨Iso.refl m⟩

/-- The value of the module functor `m' ↦ m' ⊙ᵣ d` at `m` is `m ⊙ᵣ d`. So the unit of the duality
between `M` and its functor dual, followed by evaluation, is the right action on `M`, as the zigzag
identity asks. -/
theorem nonempty_evalBimoduleBalanced_actionRight_iso (M : BimodCatB C D) (m : M.carrier)
    (d : D.carrier) :
    Nonempty (((evalBimoduleBalanced M M).1.functor.obj m).obj (actionRight M d) ≅ m ⊙ᵣ d) :=
  ⟨Iso.refl (m ⊙ᵣ d)⟩

/-- On a tensor category `C` the value of a module functor `F` at `c` is `c ⊙ₗ F 𝟙`. -/
theorem nonempty_evalBimoduleBalanced_regular_iso (L : BimodCatB C E) (c : C.carrier)
    (F : CocontinuousModuleFunctor (BimodCatB.regular C) L) :
    Nonempty (((evalBimoduleBalanced (BimodCatB.regular C) L).1.functor.obj c).obj F ≅
      c ⊙ₗ F.functor.obj (𝟙_ C.carrier)) :=
  ⟨((forget (BimodCatB.regular C) L).mapIso (isoFree F)).app c⟩

/-- For `L = C` evaluation is a balanced functor from `M × Fun_C(M, C)` to `C` of `C`–`C`-bimodule
categories. -/
theorem exists_bimoduleStructure_regular (M : BimodCatB C D) :
    ∃ F : TensorCat.BalancedFunctor k D.carrier M.carrier
        (CocontinuousModuleFunctor M (BimodCatB.regular C)) C.carrier,
      Nonempty (F.BimoduleStructure C.carrier C.carrier) ∧
        ∀ m f, (F.functor.obj m).obj f = f.functor.obj m :=
  ⟨(evalBimoduleBalanced M (BimodCatB.regular C)).1,
    ⟨(evalBimoduleBalanced M (BimodCatB.regular C)).2⟩, fun _ _ => rfl⟩

/-- The left action is carried over by the isomorphisms of the module functor, the right action by
identities. -/
theorem evalBimoduleBalanced_δₗ_δᵣ (M : BimodCatB C D) (L : BimodCatB C E) (c : C.carrier)
    (m : M.carrier) (F : CocontinuousModuleFunctor M L) (e : E.carrier) :
    ((evalBimoduleBalanced M L).2.1.1 F).δₗ c m = δₗ F.functor c m ∧
      ((evalBimoduleBalanced M L).2.1.2 m).δᵣ F e = 𝟙 (F.functor.obj m ⊙ᵣ e) :=
  ⟨rfl, rfl⟩

/-- The balancing of evaluation is the identity of `F (m ⊙ᵣ d)`. -/
theorem evalBimoduleBalanced_balancing (M : BimodCatB C D) (L : BimodCatB C E) (m : M.carrier)
    (d : D.carrier) (F : CocontinuousModuleFunctor M L) :
    (evalBimoduleBalanced M L).1.balancing m d F = Iso.refl (F.functor.obj (m ⊙ᵣ d)) :=
  rfl

end Published5.CocontinuousModuleFunctor
