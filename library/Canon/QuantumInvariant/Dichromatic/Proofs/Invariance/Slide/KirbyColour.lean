/-
The image of the colour of a fusion category absorbs its constituents.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Canon.QuantumInvariant.Dichromatic
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Setting
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Constituent

/-!
# The colour `FΩ_C` absorbs its simple objects

The coefficients of `FΩ_C` are the weight of the image of the dimensions of `C`, so they absorb
every simple object of `D` that occurs among them.

## Main results

* `HandleCalculus.absorbs_imageKirbyColour`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open Dichromatic (imageKirbyColour)

namespace HandleCalculus

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] [IsSpherical C]
  [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
  [Fintype (Canon.SimpleClass D)] [Canon.IsFusionCategory k D]
  [∀ s : Canon.SimpleClass D, Canon.HasScalarEnd_o k s.rep]
  {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]

/-- The colour `FΩ_C` absorbs each of its simple objects. -/
theorem absorbs_imageKirbyColour (hD : IsPremodular k θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F)
    {a : Canon.SimpleClass D} (ha : imageKirbyColour k F (otherSimpleClassEquiv a) ≠ 0) :
    letI := toOtherRibbonCategory θ hD.2
    ∀ [Canon.IsFiniteSemisimpleSpherical k D],
      Absorbs (fun t : Canon.SimpleClass D => t.rep)
        (fun s => imageKirbyColour k F (otherSimpleClassEquiv s)) a.rep := by
  classical
  let _ := toOtherRibbonCategory θ hD.2
  intro _
  obtain ⟨a₀, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let R : RightRigidCategory C := inferInstance
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := PivotalCategoryB.toOther C
  have := IsSpherical.toOther (C := C)
  have := IsFusion.toOtherFusionCategory k C
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (isSimpleObject_of_isFusion k s.rep)
  have : Canon.HasScalarEnd_o k (𝟙_ C) := inferInstance
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofEquiv _ otherSimpleClassEquiv.symm
  have hw : ∀ s : Canon.SimpleClass D, imageWeight (k := k) F (fun x : Canon.SimpleClass C => x.rep)
      (fun t : Canon.SimpleClass D => t.rep) s =
      imageKirbyColour k F (otherSimpleClassEquiv s) := fun s => by
    rw [imageWeight, imageKirbyColour, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv otherSimpleClassEquiv _ _ fun x => by
      rw [PivotalCategoryB.qdim_toOther, out_otherSimpleClassEquiv, out_otherSimpleClassEquiv]
  rw [show (fun s => imageKirbyColour k F (otherSimpleClassEquiv s)) = _ from
    (funext hw).symm]
  exact absorbs_of_imageWeight_ne_zero F hF (Canon.isCompleteSimpleFamily_rep k)
    (Canon.isCompleteSimpleFamily_rep k) (by rwa [hw])

end HandleCalculus

end
