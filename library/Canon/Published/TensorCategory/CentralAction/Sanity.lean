/-
Tests for the action of the Drinfeld centre on a module category.
-/
import Canon.Lemmas.Checks.TensorCat.ForgetRightAction
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Published.TensorCategory.CentralAction
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib

/-!
# Tests for the action of the Drinfeld centre on a module category

* A central object `Z` acts by `Z ⊙ₗ -`, and its half-braidings are the module structures of the
  module functors. The two structures commute. A vector space `V` acts on vector spaces by `V ⊗ -`
  with the exchange of factors as module structure.
* For a braided category the action extends alpha-induction, and for a bimodule category it agrees
  with the left factor `TensorCat.FinBimodCat.leftCentreFunctor` of the centre functor.
-/

namespace Published.TensorCategory

namespace CentralActionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section General

variable (k : Type w) [Ring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- Value. A central object `Z` acts by the functor `Z ⊙ₗ -`. -/
theorem centralAction_toFunctor (Z : DrinfeldCenter C) :
    ((DrinfeldCenter.forget _).obj (centralAction k M Z)).toFunctor =
      actionLeft M ((DrinfeldCenter.forget C).obj Z) :=
  rfl

/-- Value. The action of `Z` commutes with a module functor `U` by the module structure of `U`. -/
theorem centralAction_halfBraiding (Z : DrinfeldCenter C) (U : ModuleEnd k C M) (m : M) :
    (ModuleEnd.natTrans (DrinfeldCenter.halfBraiding (centralAction k M Z) U).hom).app m =
      μₗ U.toFunctor ((DrinfeldCenter.forget C).obj Z) m :=
  rfl

/-- Property. **The two structures commute**, as those of a module functor over `C ⊠ C*_M` do: the
two ways to move `Z` past an object `c` of `C` and a module functor `U` agree, from `c ⊙ₗ Z ⊙ₗ U m`
to `U (Z ⊙ₗ c ⊙ₗ m)`. -/
theorem centralAction_exchange (Z : DrinfeldCenter C) (U : ModuleEnd k C M) (c : C) (m : M) :
    let T := (DrinfeldCenter.forget _).obj (centralAction k M Z)
    let t (n : M) : T.toFunctor.obj (U.toFunctor.obj n) ⟶ U.toFunctor.obj (T.toFunctor.obj n) :=
      (ModuleEnd.natTrans (DrinfeldCenter.halfBraiding (centralAction k M Z) U).hom).app n
    c ⊴ₗ t m ≫ μₗ U.toFunctor c (T.toFunctor.obj m) ≫ U.toFunctor.map (μₗ T.toFunctor c m) =
      μₗ T.toFunctor c (U.toFunctor.obj m) ≫ T.toFunctor.map (μₗ U.toFunctor c m) ≫ t (c ⊙ₗ m) := by
  intro T t
  have h := ModuleEnd.natTrans_μₗ (DrinfeldCenter.halfBraiding (centralAction k M Z) U).hom c m
  rw [ModuleEnd.μₗ_tensorObj, ModuleEnd.μₗ_tensorObj] at h
  exact h.trans (Category.assoc _ _ _)

/-- Property. For a braided category `C`, embedded into its centre by the inverse of the braiding,
the action is alpha-induction. -/
theorem centralAction_braided [BraidedCategory C] (X : C) :
    centralAction k M ((DrinfeldCenter.ofReverseBraided C).obj X) = (alphaInduction k C M).obj X :=
  rfl

end General

section VectorSpaces

universe u

variable (K : Type u) [Field K]

/-- The tensor product of vector spaces is right exact. -/
theorem preservesFiniteColimits_vectorSpace (V : FGModuleCat.{u} K) :
    PreservesFiniteColimits (actionLeft (FGModuleCat.{u} K) V) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft V))

attribute [local instance] preservesFiniteColimits_vectorSpace

/-- Example. A vector space `V` acts on vector spaces by `V ⊗ -`, and the module structure of this
functor exchanges factors. -/
theorem centralAction_vectorSpace (V W X : FGModuleCat.{u} K) (v : V) (w : W) (x : X) :
    (μₗ ((DrinfeldCenter.forget _).obj (centralAction K (FGModuleCat.{u} K)
        ((DrinfeldCenter.ofBraided (FGModuleCat.{u} K)).obj V))).toFunctor W X).hom.hom
      (w ⊗ₜ[K] (v ⊗ₜ[K] x)) = v ⊗ₜ[K] (w ⊗ₜ[K] x) :=
  rfl

end VectorSpaces

section Bimodule

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v₁, u₁} k} (M : FinBimodCat k C D)

/-- The left action of a finite bimodule category is right exact. -/
theorem preservesFiniteColimits_bimodule (c : C.carrier) :
    PreservesFiniteColimits (actionLeft M.carrier c) :=
  (M.leftAction_bilinear.1 c).2.2

attribute [local instance] Checks.ForgetRightAction.actionLinear preservesFiniteColimits_bimodule

/-- Property. For a bimodule category the left factor of the centre functor has the same
half-braidings, inverted as the tensor product of functors is reversed. -/
theorem centralAction_leftCentreFunctor (z : DrinfeldCenter C.carrier)
    (G : M.oppositeEndCat) (m : M.carrier) :
    ((FinBimodCat.oppositeEndCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.leftCentreFunctor.obj z) G).hom).1.app m =
      (ModuleEnd.natTrans (DrinfeldCenter.halfBraiding (centralAction k M.carrier z)
        (Checks.ForgetRightAction.moduleEnd
          ((FinBimodCat.oppositeEndCat.toHom M).obj G))).inv).app m :=
  rfl

end Bimodule

end CentralActionSanity

end Published.TensorCategory
