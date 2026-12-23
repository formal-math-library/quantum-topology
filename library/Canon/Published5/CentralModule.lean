/-
The monoidal category of modules over a commutative algebra of the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.CentralMod.Monoidal
import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Modules over a commutative algebra of the Drinfeld centre

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`, and `F(A)` the
underlying algebra of `D`.  The half-braiding `F(A) ⊗ M ≅ M ⊗ F(A)` turns a right `F(A)`-module
`M` into a bimodule, and the bimodules that arise in this way are closed under the tensor product
over `F(A)`.  So the right `F(A)`-modules form a monoidal category.  The category `D` need not be
braided.

## Main definitions

* `Published5.CentralMod A`: the right modules over `F(A)`, as bimodules.
* `Published5.CentralMod.monoidal`: their tensor product over `F(A)`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The algebra of `D` underlying an algebra of the Drinfeld centre of `D`. -/
noncomputable abbrev underlyingMon (A : DrinfeldCenter D) [MonObj A] : Mon D :=
  Mon.mk ((forget D).obj A)

/-- The bimodules over the underlying algebra of `A` whose left action is the half-braiding of `A`
followed by the right action. -/
def leftThroughRight (A : DrinfeldCenter D) [MonObj A] :
    ObjectProperty (Bimod (underlyingMon A) (underlyingMon A)) :=
  fun M => M.actLeft = (halfBraiding A M.X).hom ≫ M.actRight

/-- The right modules over the algebra `F(A)` of `D` underlying an algebra `A` of the Drinfeld
centre of `D`.  A right module `M` is taken with the left action `F(A) ⊗ M ≅ M ⊗ F(A) ⟶ M`, the
half-braiding of `A` followed by the right action, with which it is a bimodule. -/
def CentralMod (A : DrinfeldCenter D) [MonObj A] : Type max u v :=
  (leftThroughRight A).FullSubcategory

namespace CentralMod

noncomputable instance category (A : DrinfeldCenter D) [MonObj A] : Category (CentralMod A) :=
  inferInstanceAs (Category (leftThroughRight A).FullSubcategory)

variable {A : DrinfeldCenter D} [MonObj A]

/-- The bimodule of a module. -/
def toBimod (M : CentralMod A) : Bimod (underlyingMon A) (underlyingMon A) :=
  M.obj

/-- The underlying object of a module. -/
abbrev X (M : CentralMod A) : D :=
  M.toBimod.X

/-- The right action on a module. -/
abbrev act (M : CentralMod A) : M.X ⊗ (forget D).obj A ⟶ M.X :=
  M.toBimod.actRight

/-- The morphism of `D` underlying a morphism of modules. -/
def val {M N : CentralMod A} (f : M ⟶ N) : M.X ⟶ N.X :=
  f.hom.hom

/-- The underlying algebra of a commutative algebra of the centre is commutative for the
half-braiding. -/
theorem halfBraiding_mul [IsCommMonObj A] :
    (halfBraiding A ((forget D).obj A)).hom ≫ μ[(forget D).obj A] = μ[(forget D).obj A] := by
  have h : μ[(forget D).obj A] = (forget D).map μ[A] := Category.id_comp _
  rw [h]
  exact congrArg (forget D).map (IsCommMonObj.mul_comm A)

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- On the tensor product over `F(A)` of two right modules the left action is again the
half-braiding followed by the right action. -/
theorem leftThroughRight_tensor {M N : Bimod (underlyingMon A) (underlyingMon A)}
    (hM : leftThroughRight A M) (hN : leftThroughRight A N) :
    leftThroughRight A (M.tensorBimod N) := by
  let π : M.X ⊗ N.X ⟶ (M.tensorBimod N).X :=
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X _ N.X).hom ≫ M.X ◁ N.actLeft)
  have : Epi ((forget D).obj A ◁ π) :=
    inferInstanceAs (Epi ((tensorLeft ((forget D).obj A)).map (coequalizer.π _ _)))
  have hl : (forget D).obj A ◁ π ≫ (M.tensorBimod N).actLeft =
      (α_ _ M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ π :=
    Bimod.TensorBimod.whiskerLeft_π_actLeft M N
  have hr : π ▷ (forget D).obj A ≫ (M.tensorBimod N).actRight =
      (α_ M.X N.X _).hom ≫ M.X ◁ N.actRight ≫ π :=
    Bimod.TensorBimod.π_tensor_id_actRight M N
  have hc : M.actRight ▷ N.X ≫ π = ((α_ M.X _ N.X).hom ≫ M.X ◁ N.actLeft) ≫ π :=
    coequalizer.condition _ _
  have hM' : M.actLeft = (halfBraiding A M.X).hom ≫ M.actRight := hM
  have hN' : N.actLeft = (halfBraiding A N.X).hom ≫ N.actRight := hN
  refine (cancel_epi ((forget D).obj A ◁ π)).1 (hl.trans ?_)
  rw [reassoc_of% halfBraiding_naturality A π, hr, halfBraiding_tensor, hM']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [hc, hN']
  simp

section Monoidal

attribute [local instance] LocalMod.bimodMonoidal

variable [IsCommMonObj A]

/-- The right modules contain `F(A)` and are closed under the tensor product over `F(A)`. -/
theorem leftThroughRight_isMonoidal : (leftThroughRight A).IsMonoidal where
  prop_unit := halfBraiding_mul.symm
  prop_tensor _ _ := leftThroughRight_tensor

/-- The monoidal category `Rep_D(A)` of right modules over the algebra `F(A)` of `D` underlying a
commutative algebra `A` of the Drinfeld centre of `D`: the tensor product is that of bimodules over
`F(A)`, where a right module is a left module through the half-braiding of `A`, and the unit object
is `F(A)`.

Convention: the half-braiding of `A` goes from `F(A) ⊗ M` to `M ⊗ F(A)`, as in Mathlib. Setting: any monoidal category with coequalizers preserved by tensoring and any commutative algebra of its centre; the source takes a connected étale algebra and a fusion category.

See more: dmno-witt-group-non p.15 -/
noncomputable instance monoidal : MonoidalCategory (CentralMod A) :=
  have := leftThroughRight_isMonoidal (A := A)
  inferInstanceAs (MonoidalCategory (leftThroughRight A).FullSubcategory)

end Monoidal

end CentralMod

end Published5
