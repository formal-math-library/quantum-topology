/-
Reduction of the existence of the modular functor to small categories and simple labels.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.SmallModel
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.GaussSum
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Assembly
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Transport
import Canon.TensorCat.Modular

/-!
# Reduction to simple labels in a small category

A modular category gives a modular functor with the moves of the category as soon as every
modular category with objects in `Type 1`, morphisms in `Type` and duals on both sides gives one
on simple labels.

## Main results

* `BordismPresentation.ModularFunctor.exists_extendedModularFunctor_of_labelCore`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- **The modular functor of a modular category from those of small categories on simple labels.**
It suffices that every small modular category has a square root `r` of its dimension and a
modular functor on simple labels with the moves of the category for `r`. -/
theorem exists_extendedModularFunctor_of_labelCore
    (hcore : ∀ {D : Type 1} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [RigidCategory D]
      (θ : 𝟭 D ≅ 𝟭 D), IsModular ℂ θ →
        ∃ r : ℂ, r ^ 2 = premodularDim ℂ θ ∧ Nonempty (LabelCore θ r))
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular ℂ θ) :
    ∃ r : ℂ, r ^ 2 = premodularDim ℂ θ ∧
      ∃ τ : ExtendedModularFunctor C θ hθ.1.2
        ⟨hθ.1.1.toIsMultifusion.toIsSemisimple, hθ.2.choose⟩,
        τ.HasModularData r := by
  have : IsFusion ℂ C := hθ.1.1
  obtain ⟨D, _, _, _, _, _, _, _, _, θ', H, _, hA, hL, hE, hH, hm, hdim⟩ :=
    exists_small_modular_target hθ
  obtain ⟨r, hr, ⟨K⟩⟩ := hcore θ' hm
  obtain ⟨K'⟩ := nonempty_labelCore_of_equivalence (H := H) hH K
  have hd : premodularDim ℂ θ ≠ 0 := hθ.premodularDim_ne_zero ℂ
  refine ⟨r, hr.trans hdim, K'.exists_extendedModularFunctor hθ.1.2 _ (hr.trans hdim)
    (div_ne_zero ?_ ?_)⟩
  · rintro rfl
    exact hd ((hr.trans hdim).symm.trans (zero_pow two_ne_zero))
  · intro h0
    have h1 := hθ.gaussSum_mul_gaussSum ℂ
    rw [h0, mul_zero] at h1
    exact hd h1.symm

end BordismPresentation.ModularFunctor

end
