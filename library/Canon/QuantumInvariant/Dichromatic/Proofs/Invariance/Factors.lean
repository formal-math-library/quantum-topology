/-
The weights and factors of the dichromatic invariant as scalars of a ribbon category.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Other.Proofs.Category.MuegerCentre

/-!
# The factors of the dichromatic invariant

For a linear pivotal functor `F : C ⥤ D` the coefficients of `FΩ_C`, read on the classes of the
ribbon category of `θ`, are self-dual, their dimension is that of `Ω_C`, and the dimension of
`Ω_D` times that of their transparent part is the factor of a dotted circle with its partner.

## Main results

* `HandleCalculus.exists_dualClasses`: taking duals permutes the classes and keeps both weights.
* `HandleCalculus.sum_imageKirbyColour_mul_qdim`: the dimension of `FΩ_C`.
* `HandleCalculus.sphericalDim_mul_sum_transparent`: the factor of a cancelling pair.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open Dichromatic (kirbyDim transparentDim imageKirbyColour)

namespace HandleCalculus

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)]
  [Canon.HasScalarEnd_o k (𝟙_ D)] [Fintype (Canon.SimpleClass D)]
  {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal]

omit [Canon.HasScalarEnd_o k (𝟙_ D)] [Fintype (Canon.SimpleClass D)] in
/-- Taking duals permutes the classes and keeps the dimensions and the coefficients of `FΩ_C`. -/
theorem exists_dualClasses [IsSpherical C] (hD : IsPremodular k θ) :
    ∃ t : Canon.SimpleClass D ≃ Canon.SimpleClass D,
      (∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : D))) ∧
      (∀ a, ribbonScalarDim k θ (t a).rep = ribbonScalarDim k θ a.rep) ∧
      ∀ a, imageKirbyColour k F (otherSimpleClassEquiv (t a)) =
        imageKirbyColour k F (otherSimpleClassEquiv a) := by
  have := hD.1
  let σ : Equiv.Perm (SimpleClass D) := (SimpleClass.dual_involutive k).toPerm _
  refine ⟨(otherSimpleClassEquiv.trans σ).trans otherSimpleClassEquiv.symm, fun s => ?_,
    fun a => hD.2.ribbonScalarDim_dual_out k (otherSimpleClassEquiv a),
    fun a => imageKirbyColour_dual (otherSimpleClassEquiv a)⟩
  exact SimpleClass.nonempty_dual_out_iso k (otherSimpleClassEquiv s)
    ((otherSimpleClassEquiv s).outᘁ)

variable [F.Additive] [F.Linear k]

/-- The dimension of the colour `FΩ_C`. -/
theorem sum_imageKirbyColour_mul_qdim (hD : IsPremodular k θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) :
    letI := toOtherRibbonCategory θ hD.2
    ∑ a : Canon.SimpleClass D,
      imageKirbyColour k F (otherSimpleClassEquiv a) * Canon.qdim k a.rep = kirbyDim k C := by
  have := hD.1
  rw [← sum_imageKirbyColour_mul_ribbonScalarDim hD.2 hF]
  exact Fintype.sum_equiv otherSimpleClassEquiv _ _ fun a => by
    rw [qdim_eq_ribbonScalarDim k hD.2, out_otherSimpleClassEquiv]

omit [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)] [F.Monoidal] [F.Additive]
  [F.Linear k] in
open scoped Classical in
/-- The dimension of `Ω_D` times that of the transparent part of `FΩ_C`. -/
theorem sphericalDim_mul_sum_transparent (hD : IsPremodular k θ) :
    letI := toOtherRibbonCategory θ hD.2
    Canon.sphericalDim k D *
        ∑ a : Canon.SimpleClass D with Canon.muegerCentre D a.rep,
          imageKirbyColour k F (otherSimpleClassEquiv a) * Canon.qdim k a.rep =
      premodularDim k θ * transparentDim k θ F := by
  let _ := toOtherRibbonCategory θ hD.2
  rw [otherSphericalDim_eq k hD.2 hD, transparentDim, finsum_eq_sum_of_fintype, Finset.sum_filter]
  refine congrArg _ (Fintype.sum_equiv otherSimpleClassEquiv _ _ fun a => ?_)
  rw [Dichromatic.transparentPart, qdim_eq_ribbonScalarDim k hD.2, out_otherSimpleClassEquiv,
    ite_mul, zero_mul]
  exact if_congr Iff.rfl rfl rfl

end HandleCalculus

end
