/-
The modules over a commutative algebra as an algebra in the bicategory of finitely cocomplete linear
categories.
-/
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.TensorCat.TC.Presentation.TensorAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The modules over a commutative algebra

Let `A` be a commutative Noetherian algebra over the field `k`.  The finitely generated modules over
`A`, with the tensor product over `A`, are an algebra in the 2-category of finitely cocomplete
`k`-linear categories.  If `A` is a field of infinite degree over `k`, then this category is not
equivalent to a finite linear category over `k`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.CommutativeAlgebra.modules k A`: the algebra.
* `ComparisonTheorems.TCPresentation.CommutativeAlgebra.finite_of_isEquivalence`: the degree of a field.
-/

universe w

open CategoryTheory Limits MonoidalCategory Simplicial

namespace ComparisonTheorems.TCPresentation.CommutativeAlgebra

open TensorCat

variable (k A : Type w) [Field k] [CommRing A] [Algebra k A]

/-- The tensor product over `A` is right exact and `k`-linear in each variable. -/
theorem rexBifunctors_curriedTensor [IsNoetherianRing A] : rexBifunctors k (FGModuleCat.{w} A)
    (FGModuleCat.{w} A) (FGModuleCat.{w} A) (curriedTensor _) :=
  have h (V : FGModuleCat.{w} A) := preservesFiniteColimits_tensorRight_fgModuleCat V
  ⟨fun V => ⟨inferInstanceAs (tensorLeft V).Additive,
      ⟨fun f r => (tensorLeft V).map_smul (algebraMap k A r) f⟩,
        preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V).symm⟩,
    fun V => ⟨inferInstanceAs (tensorRight V).Additive,
      ⟨fun f r => (tensorRight V).map_smul (algebraMap k A r) f⟩, h V⟩⟩

/-- The modules over `A` are a preadditive category. -/
abbrev preadditiveHom (x y : MonoidalSingleObj (FGModuleCat.{w} A)) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (FGModuleCat.{w} A))

attribute [local instance] preadditiveHom

/-- The modules over `A` are a `k`-linear category. -/
abbrev linearHom (x y : MonoidalSingleObj (FGModuleCat.{w} A)) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (FGModuleCat.{w} A))

attribute [local instance] linearHom

/-- The monoidal category of modules over `A`, as a bicategory with one object, has right exact
composition. -/
theorem hasRightExactComposition_star [IsNoetherianRing A] :
    HasRightExactComposition k fun _ : Fin 1 => MonoidalSingleObj.star (FGModuleCat.{w} A) :=
  ⟨fun _ _ _ => ⟨inferInstanceAs (HasFiniteColimits (FGModuleCat.{w} A)),
    inferInstanceAs (EssentiallySmall.{w} (FGModuleCat.{w} A))⟩,
      fun _ _ _ _ _ => rexBifunctors_curriedTensor k A⟩

/-- The finitely generated modules over `A` as an algebra in the 2-category of finitely cocomplete
`k`-linear categories. -/
noncomputable def modules [IsNoetherianRing A] : RexAlgebra.{w} k fun _ => ⦋0⦌ :=
  HasRightExactComposition.algebra (x := fun _ => MonoidalSingleObj.star (FGModuleCat.{w} A))
    (hasRightExactComposition_star k A)

variable {k} {K : Type w} [Field K] [Algebra k K]

/-- If the vector spaces over `K` are equivalent to a finite linear category over `k`, then `K` has
finite degree over `k`. -/
theorem finite_of_isEquivalence {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
    [IsFiniteAbelian k C] (F : C ⥤ FGModuleCat.{w} K) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    Module.Finite k K := by
  let X := F.objPreimage (𝟙_ _)
  have : Module.Finite k (X ⟶ X) := IsLocallyFinite.finite_hom X X
  have h₁ : Module.Finite k (F.obj X ⟶ F.obj X) :=
    Module.Finite.of_surjective (F.mapLinearMap k) (F.map_surjective (X := X) (Y := X))
  have : IsScalarTower k K (F.obj X ⟶ F.obj X) := ⟨fun r c f => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have h₂ : 𝟙 (F.obj X) ≠ 0 := fun h₀ => by
    have e := F.objObjPreimageIso (𝟙_ (FGModuleCat.{w} K))
    have h : 𝟙 (𝟙_ (FGModuleCat.{w} K)) = 0 := by
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, h₀, zero_comp, comp_zero]
    exact one_ne_zero (α := K) (congrArg (fun f => f.hom.hom (1 : K)) h)
  exact Module.Finite.of_injective ((LinearMap.toSpanSingleton K (F.obj X ⟶ F.obj X)
    (𝟙 _)).restrictScalars k) (smul_left_injective K h₂)

/-- The field of rational functions has infinite degree. -/
theorem not_finite_ratFunc (k : Type w) [Field k] : ¬ Module.Finite k (RatFunc k) := fun _ =>
  Polynomial.not_finite (Module.Finite.of_injective
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap
      (RatFunc.algebraMap_injective k))

end ComparisonTheorems.TCPresentation.CommutativeAlgebra
