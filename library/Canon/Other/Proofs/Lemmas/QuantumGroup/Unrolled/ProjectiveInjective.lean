import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveSplitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Colours
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The coevaluation embeds the unit

The coevaluation of a module that is not zero is injective.

## Main results

* `Canon.UnrolledWeightModule.injective_coevaluation`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y V : UnrolledWeightModule r}

/-- The coevaluation of a module with a non-zero vector is injective. -/
lemma injective_coevaluation [Nontrivial V.obj] : Function.Injective (linearMap (η_ V Vᘁ)) := by
  refine fun (x y : ℂ) hxy => ?_
  by_contra hne
  have h0 : η_ V Vᘁ = 0 := hom_ext_linearMap (LinearMap.ext_ring (by
    have h : (x - y) • linearMap (η_ V Vᘁ) (1 : ℂ) = 0 :=
      ((map_smul (linearMap (η_ V Vᘁ)) (x - y) (1 : ℂ)).symm.trans
        ((congrArg (linearMap (η_ V Vᘁ)) (mul_one (x - y))).trans
          ((map_sub (linearMap (η_ V Vᘁ)) x y).trans (sub_eq_zero.2 hxy))))
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)))
  have hz := ExactPairing.evaluation_coevaluation (X := V) (Y := (Vᘁ : UnrolledWeightModule r))
  rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
  have hid : 𝟙 V = 0 := by
    rw [← cancel_mono (ρ_ V).inv, ← cancel_epi (λ_ V).hom, Category.id_comp, Limits.zero_comp,
      Limits.comp_zero, hz]
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
  exact hv (congrArg (fun f : V ⟶ V => linearMap f v) hid)

end Canon.UnrolledWeightModule

end
