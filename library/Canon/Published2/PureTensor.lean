/-
Pure tensors in relative tensor products of module categories.
-/
import Canon.Lemmas.PrTensor.InheritedLeftAction
import Canon.Lemmas.PrTensor.InheritedRightAction
import Canon.Lemmas.PrTensor.UniversalTargetFinite
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Pure tensors

Let `C` be a monoidal category, `M` a right and `N` a left module category over `C`. The relative
tensor product `M ⊠_C N` comes with a canonical functor from `M × N`, a universal balanced functor
(`TensorCat.IsRelativeDeligneProduct`, `PrTensor.IsRelativeDeligneKellyProduct`). Its values
are the pure tensors `m ⊠ n`.

* `Published2.PureTensor.IsRelativeProduct F`: the balanced functor `F` is universal in one of these
  two settings.
* `Published2.PureTensor.canonicalFunctor hF`: the functor `M × N ⥤ M ⊠_C N`.
* `Published2.PureTensor.pureTensor hF m n`: the object `m ⊠ n`.

Let the categories be finite or locally presentable. A right action of `D` on `N` induces one on
`M ⊠_C N`: an object `d` acts by the functor that corresponds to the balanced functor
`(m, n) ↦ m ⊠ (n ⊙ᵣ d)` by the universal property. In the same way a left action of `A` on `M`
induces one on `M ⊠_C N`. These actions are `PrTensor.IsUniversalFor.rightAction` and
`PrTensor.IsUniversalFor.leftAction`.

* `Published2.PureTensor.IsModuleProduct F`: the balanced functor `F` is universal, and
  the categories are finite or locally presentable.
* `Published2.PureTensor.actRightIso`, `Published2.PureTensor.actLeftIso`: the isomorphisms
  `(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)` and `a ⊙ₗ (m ⊠ n) ≅ (a ⊙ₗ m) ⊠ n`.
-/

namespace Published2.PureTensor

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] {F : BalancedFunctor k C M N P}

/-- The balanced functor `F : M × N → P` exhibits `P` as the relative tensor product of `M` and `N`
over `C`: it is universal for right exact functors to abelian categories or for cocontinuous
functors to locally presentable categories. -/
def IsRelativeProduct (F : BalancedFunctor k C M N P) : Prop :=
  IsRelativeDeligneProduct k F ∨ PrTensor.IsRelativeDeligneKellyProduct k F

/-- The *canonical functor* from `M × N` to the relative tensor product `M ⊠_C N` of a right module
category `M` and a left module category `N` over `C`, where the balanced functor `F` exhibits the
category `P` as this product.

Convention: the product is given by its universal balanced functor `F` in curried form, and the canonical functor is `F` as a functor on pairs.

See more: dsps-dualizable-tensor-categories p.41
See more: brochier-jordan-snyder-dualizability p.26 -/
def canonicalFunctor (_ : IsRelativeProduct F) : M × N ⥤ P :=
  Functor.uncurry.obj F.functor

/-- The *pure tensor* `m ⊠ n` of an object `m` of `M` and an object `n` of `N`: the image of
`(m, n)` under the canonical functor to the relative tensor product `M ⊠_C N`.

Convention: as for `canonicalFunctor`, the product is given by its universal balanced functor `F`.

See more: dsps-dualizable-tensor-categories p.42
See more: dsps-dualizable-tensor-categories p.41 -/
abbrev pureTensor (hF : IsRelativeProduct F) (m : M) (n : N) : P :=
  (canonicalFunctor hF).obj (m, n)

section Actions

/-- The balanced functor `F : M × N → P` exhibits `P` as the relative tensor product of `M` and `N`
over `C`, where the categories are finite or locally presentable. -/
def IsModuleProduct (F : BalancedFunctor k C M N P) : Prop :=
  (IsFiniteAbelian k M ∧ IsFiniteAbelian k N ∧ IsFiniteAbelian k P ∧ IsRelativeDeligneProduct k F) ∨
    PrTensor.IsRelativeDeligneKellyProduct k F

/-- Relative tensor products of finite or locally presentable categories are relative tensor
products. -/
theorem IsModuleProduct.isRelativeProduct (hF : IsModuleProduct F) :
    IsRelativeProduct F :=
  hF.imp_left fun h => h.2.2.2

/-- A relative tensor product `P` of finite or locally presentable categories is universal for
cocontinuous functors to `P`. -/
theorem IsModuleProduct.isUniversalFor (hF : IsModuleProduct F) :
    IsUniversalFor F P := by
  obtain ⟨_, _, _, h⟩ | h := hF
  · exact h.isUniversalFor
  · have := h.isLocallyPresentable
    exact h.isUniversalFor

variable (hF : IsModuleProduct F)

/-- The canonical isomorphism `(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)` for the right action of `D` on the
relative tensor product `M ⊠_C N` that is induced by the one on `N`.

Convention: the induced action comes from the universal property of `F` for cocontinuous functors to `P`, which holds for locally presentable and for finite categories.

See more: brochier-jordan-snyder-dualizability p.41
See more: brochier-jordan-snyder-dualizability p.42 -/
noncomputable def actRightIso {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D]
    [MonoidalRightAction D N] [BimoduleCategory C D N]
    (hN : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight N d)) (m : M) (n : N)
    (d : D) :
    letI := hF.isUniversalFor.rightAction hN
    pureTensor hF.isRelativeProduct m n ⊙ᵣ d ≅ pureTensor hF.isRelativeProduct m (n ⊙ᵣ d) :=
  hF.isUniversalFor.rightIso hN d m n

/-- The canonical isomorphism `a ⊙ₗ (m ⊠ n) ≅ (a ⊙ₗ m) ⊠ n` for the left action of `A` on the
relative tensor product `M ⊠_C N` that is induced by the one on `M`.

Convention: the induced action comes from the universal property of `F` for cocontinuous functors to `P`, which holds for locally presentable and for finite categories.

See more: brochier-jordan-snyder-dualizability p.41
See more: brochier-jordan-snyder-dualizability p.42 -/
noncomputable def actLeftIso {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
    [MonoidalLeftAction A M] [BimoduleCategory A C M]
    (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a)) (a : A) (m : M)
    (n : N) :
    letI := hF.isUniversalFor.leftAction hM
    a ⊙ₗ pureTensor hF.isRelativeProduct m n ≅ pureTensor hF.isRelativeProduct (a ⊙ₗ m) n :=
  hF.isUniversalFor.leftIso hM a m n

end Actions

end Published2.PureTensor
