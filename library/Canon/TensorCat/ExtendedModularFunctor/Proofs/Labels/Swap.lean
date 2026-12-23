/-
The two pairings of a simple object with one of the class of its dual.
-/
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Space

/-!
# Exchanging the two circles of a gluing

An identification of the dual of a simple object `p` with the simple object `q` has one partner
`p ≅ qᘁ` under which the evaluation of `q` on the other side is that of `p`, and the two pairings
which these give differ by the braiding and the twist.

## Main results

* `BordismPresentation.ModularFunctor.Labels.exists_swap_iso`,
  `BordismPresentation.ModularFunctor.Labels.swap_coupon`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- An identification of the dual of a simple object with a simple object has a partner. -/
theorem exists_swap_iso {p q : SimpleClass C} (d : (p.out)ᘁ ≅ q.out) :
    ∃ t : p.out ≅ (q.out)ᘁ, (d.hom ⊗ₘ t.hom) ≫ rightEval θ q.out = ε_ p.out (p.out)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.simple_of_exactPairing ℂ q.out ((q.out)ᘁ : C)
  let := IsLocallyFinite.toAbelian ℂ C
  let e : p.out ⊗ q.out ⟶ 𝟙_ C := (β_ q.out p.out).inv ≫ θ.inv.app q.out ▷ p.out ≫
    d.inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ
  let t : p.out ⟶ (q.out)ᘁ :=
    tensorRightHomEquiv p.out q.out (q.out)ᘁ (𝟙_ C) e ≫ (λ_ _).hom
  have he : t ▷ q.out ≫ ε_ q.out (q.out)ᘁ = e := by
    refine Eq.trans ?_
      ((tensorRightHomEquiv p.out q.out (q.out)ᘁ (𝟙_ C)).symm_apply_apply e)
    simp [t, tensorRightHomEquiv, unitors_inv_equal]
  have ht : (d.hom ⊗ₘ t) ≫ rightEval θ q.out = ε_ p.out (p.out)ᘁ := by
    rw [rightEval, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      MonoidalCategory.tensorHom_def, Category.assoc]
    simp only [Functor.id_obj]
    rw [BraidedCategory.braiding_naturality_right_assoc, he]
    simp [e]
  have ht0 : t ≠ 0 := fun h => by
    rw [h, MonoidalPreadditive.tensor_zero, Limits.zero_comp] at ht
    refine SimpleClass.id_out_ne_zero p ?_
    have hz := ExactPairing.evaluation_coevaluation (X := p.out) (Y := (p.out)ᘁ)
    rw [← ht, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at hz
    have h2 := congrArg (fun f => (λ_ p.out).inv ≫ f ≫ (ρ_ p.out).hom) hz
    simpa using h2.symm
  have := isIso_of_hom_simple ht0
  exact ⟨asIso t, ht⟩

/-- The pairings of the two orders of a glued pair. -/
theorem swap_coupon {i q : SimpleClass C} (di : (i.out)ᘁ ≅ q.out) (dq : (q.out)ᘁ ≅ i.out)
    (s : (i.out)ᘁ ≅ q.out) (t : i.out ≅ (q.out)ᘁ)
    (h : (s.hom ⊗ₘ t.hom) ≫ rightEval θ q.out = ε_ i.out (i.out)ᘁ) {a b : ℂ}
    (ha : t.hom ≫ dq.hom = a • 𝟙 i.out) (hb : di.inv ≫ s.hom = b • 𝟙 q.out) :
    (b * a) • (θ.hom.app q.out ▷ i.out ≫ (β_ q.out i.out).hom ≫ dq.inv ▷ q.out ≫
        ε_ q.out (q.out)ᘁ) =
      di.inv ▷ i.out ≫ ε_ i.out (i.out)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have ht : t.hom = a • dq.inv := by
    have h1 := congrArg (· ≫ dq.inv) ha
    simpa using h1
  rw [← h, ← tensorHom_id di.inv, tensorHom_comp_tensorHom_assoc, Category.id_comp, hb, ht,
    rightEval]
  simp [MonoidalCategory.tensorHom_def, smul_smul, whisker_exchange_assoc, mul_comm]

end BordismPresentation.ModularFunctor.Labels

end
