import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.Lemmas.BraidedDualizability.VectFunctorUnique
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Regular

/-!
# Central functors from vector spaces along a monoidal functor

Cocontinuous monoidal functors from vector spaces to two centres correspond, crossing along
every cocontinuous monoidal functor between the tensor categories.

## Main results

* `BraidedDualizability.BrTensModel.Duals.exists_scalar_comparison`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

universe u

variable {k : Type u} [Field k]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Central functors from vector spaces correspond along every monoidal functor. -/
theorem exists_scalar_comparison (hE : IsPrTensor k E) (F : D ⥤ E) [F.Monoidal]
    (hF : IsCocontinuousLinear k F)
    (K : ModuleCat.{u} k ⥤ Center E) [K.Monoidal]
    (hK : IsCocontinuousLinear k (K ⋙ Center.forget E))
    (L : ModuleCat.{u} k ⥤ Center D) [L.Monoidal]
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget D)) :
    ∃ ρ : K ⋙ Center.forget E ≅ (L ⋙ Center.forget D) ⋙ F,
      NatTrans.IsMonoidal ρ.hom ∧ ∀ v, CrossesAlong F (K.obj v) (L.obj v) (ρ.hom.app v) := by
  have hLF := hL.comp k hF
  have := hK.1
  have := hK.2.1
  have := hK.2.2
  have := hLF.1
  have := hLF.2.1
  have := hLF.2.2
  have : ∀ x : E, PreservesColimitsOfSize.{u, u} (tensorRight x) :=
    fun x => hE.preservesColimits_tensorRight x
  obtain ⟨ρ, hρ⟩ := exists_monoidal_natIso_of_moduleCat (k := k) (K ⋙ Center.forget E)
    ((L ⋙ Center.forget D) ⋙ F)
  refine ⟨ρ, hρ, crossesAlong_of_dense hE hF hK hL ρ TensDual.isCocontDense_unit fun _ => ?_⟩
  have h : ρ.hom.app (𝟙_ (ModuleCat.{u} k)) = (η K).f ≫ ε F ≫ F.map (ε L).f := by
    refine (cancel_epi (ε (K ⋙ Center.forget E))).1 (hρ.unit.trans ?_)
    have hK' : ε (K ⋙ Center.forget E) = (ε K).f := Category.id_comp _
    have hL' : ε ((L ⋙ Center.forget D) ⋙ F) = ε F ≫ F.map (ε L).f :=
      congrArg (fun t => ε F ≫ F.map t) (Category.id_comp _)
    have he : (ε K).f ≫ (η K).f = 𝟙 _ := congrArg Center.Hom.f (Functor.Monoidal.ε_η (F := K))
    rw [hK', hL']
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans
      (Category.id_comp _))).symm
  change CrossesAlong F (K.obj (𝟙_ (ModuleCat.{u} k))) (L.obj (𝟙_ (ModuleCat.{u} k)))
    (ρ.hom.app (𝟙_ (ModuleCat.{u} k)))
  rw [h]
  exact CrossesAlong.comp F (crossesAlong_ε F) (η K) (ε L)

end BraidedDualizability.BrTensModel.Duals
