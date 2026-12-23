/-
Tests for the full monoidal subcategory of local modules.
-/
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published.LocalModule.MonoidalInclusion
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tests for the full monoidal subcategory of local modules

* The bijection on morphisms does not change the underlying morphism.
* The comparison isomorphisms are identities of the underlying objects, and they carry the projection
  `M ⊗ N ⟶ M ⊗_A N` of right modules to that of local modules. No other family of comparison
  morphisms does so.
* The unit module is local, and the tensor product over `A` of two local right modules is local.
* In the toric code the algebra `𝟙 ⊕ e` satisfies the assumptions, and not every right module over it
  is local.
-/

namespace Published.LocalModule

namespace MonoidalInclusionSanity

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Value. A morphism of right modules between local modules is sent to the morphism of local modules
with the same underlying morphism. -/
theorem preimage_val (A : C) [MonObj A] {M N : LocalMod A}
    (f : (inclusion A).obj M ⟶ (inclusion A).obj N) :
    ((inclusionFullyFaithful A).preimage f).1 = f.1 :=
  rfl

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- Value. The comparison of the unit objects is the identity of `A`. -/
theorem εIso_hom_val : (inclusionMonoidal A).εIso.hom.1 = 𝟙 A :=
  rfl

/-- Property. The comparison of the tensor products carries the projection from the tensor product of
the ambient category in right modules to the projection in local modules. -/
theorem tensorπ_μIso_hom (M N : LocalMod A) :
    RightMod.tensorπ ((inclusion A).obj M) ((inclusion A).obj N) ≫
      ((inclusionMonoidal A).μIso M N).hom.1 = LocalMod.tensorπ M N :=
  Category.comp_id _

/-- Property. A morphism that carries the projection in right modules to the projection in local
modules is the comparison. -/
theorem eq_μIso_hom (M N : LocalMod A)
    (f : (inclusion A).obj M ⊗ (inclusion A).obj N ⟶ (inclusion A).obj (M ⊗ N))
    (h : RightMod.tensorπ ((inclusion A).obj M) ((inclusion A).obj N) ≫ f.1 =
      LocalMod.tensorπ M N) :
    f = ((inclusionMonoidal A).μIso M N).hom := by
  apply RightMod.hom_ext
  rw [← cancel_epi (RightMod.tensorπ ((inclusion A).obj M) ((inclusion A).obj N)), h]
  exact (tensorπ_μIso_hom M N).symm

/-- Property. The unit module is local, and the tensor product over `A` of two local right modules is
local. -/
theorem isLocal_isMonoidal : (RightMod.isLocal A).IsMonoidal where
  prop_unit := (𝟙_ (LocalMod A)).act_local
  prop_tensor M N hM hN :=
    (⟨M.X, M.act, M.act_one, M.act_mul, hM⟩ ⊗ ⟨N.X, N.act, N.act_one, N.act_mul, hN⟩ :
      LocalMod A).act_local

/-- Example. In the toric code the local modules over the algebra `𝟙 ⊕ e` are closed under tensor
products, and they are not all right modules: `m ⊗ (𝟙 ⊕ e)` is not local. -/
theorem toric_isLocal :
    (RightMod.isLocal ToricRep.chargeAlg).IsMonoidal ∧ RightMod.isLocal ToricRep.chargeAlg ≠ ⊤ :=
  ⟨isLocal_isMonoidal, fun h => ToricRep.fluxAct_not_local
    (h.ge ⟨_, ToricRep.fluxAct, ToricRep.fluxAct_one, ToricRep.fluxAct_mul⟩ trivial)⟩

end MonoidalInclusionSanity

end Published.LocalModule
