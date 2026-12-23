import Canon.Lemmas.ComplementaryLemmas.Localization.LineBundleSections

/-!
# Tests for equivariant modules over the differential operators on an affine group
-/

noncomputable section

namespace ComplementaryLemmas.RegularFunctions

open CategoryTheory
open scoped ModuleCat

universe u

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

/-- An action of the differential operators on `G` and an action of `B` on a vector space make it a
module over the equivariant operators if and only if `b (P v)` is `(R P R⁻¹) (b v)`, for the right
translation `R` by `b`.
Catalogue: infrastructure (the modules of rt-con-derived-intertwining-functor). -/
theorem exists_module_iff {V : Type u} [AddCommGroup V] [Module k V]
    (f : S.Operators →ₐ[k] Module.End k V) (ρ : Representation k B V) :
    (∃ (M : ModuleCat.{u} (S.EquivariantOperators B)) (e : V ≃ₗ[k] M),
      (∀ b v, e (ρ b v) = translation M b (e v)) ∧ ∀ P v, e (f P v) = operator M P (e v)) ↔
      ∀ b P v, ρ b (f P v) = f (b • P) (ρ b v) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨M, e, h, h'⟩ b P v
    refine e.injective ?_
    rw [h, h', h', h]
    exact (mul_smul _ _ (e v)).symm.trans
      ((congrArg (· • e v) (ofGroup_mul_ofOperator b P)).trans (mul_smul _ _ (e v)))
  · exact ⟨ofActions f ρ fun b P ↦ LinearMap.ext fun v ↦ (h b P v).symm, toOfActions f ρ _,
      fun b v ↦ (translation_ofActions f ρ _ b v).symm,
      fun P v ↦ (operator_ofActions f ρ _ P v).symm⟩

end ComplementaryLemmas.RegularFunctions

end
