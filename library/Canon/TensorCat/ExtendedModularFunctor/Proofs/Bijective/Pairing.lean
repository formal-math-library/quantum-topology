/-
Morphisms pairing the representatives of two classes of simple objects.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Gluing

/-!
# Pairings of simple objects

Morphisms `q ⊗ p ⟶ 𝟙`, `pᘁ ⟶ q` and `𝟙 ⟶ p ⊗ q` of representatives of classes of simple objects
vanish unless `q` is the class of the duals of `p`, and then they are all multiples of one.

## Main results

* `BordismPresentation.ModularFunctor.eq_dual_of_pairing_ne_zero`, `exists_smul_pairing`.
* `BordismPresentation.ModularFunctor.exists_smul_of_dual_hom`.
* `BordismPresentation.ModularFunctor.hom_pairWord_eq_zero`, `finrank_pairWord_le_one`.
-/

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Morphisms between representatives are multiples of any one which is not zero. -/
theorem exists_smul_out_hom {a b : SimpleClass C} {f : a.out ⟶ b.out} (hf : f ≠ 0)
    (g : a.out ⟶ b.out) : ∃ z : ℂ, g = z • f := by
  obtain rfl : a = b := by_contra fun h => hf (Labels.eq_zero_of_ne h f)
  obtain ⟨x, rfl⟩ := Labels.exists_eq_smul_id a f
  obtain ⟨y, rfl⟩ := Labels.exists_eq_smul_id a g
  refine ⟨y / x, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ fun h => hf (by rw [h, zero_smul])]

/-- The morphisms out of the dual of a representative are those out of the dual class. -/
def dualHomEquiv (p q : SimpleClass C) :
    ((p.out)ᘁ ⟶ q.out) ≃ₗ[ℂ] ((SimpleClass.dual ℂ p).out ⟶ q.out) :=
  Linear.homCongr ℂ (dualOutIso p) (Iso.refl _)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A morphism out of the dual of a representative into that of another class is zero. -/
theorem dual_hom_eq_zero {p q : SimpleClass C} (h : q ≠ SimpleClass.dual ℂ p)
    (f : (p.out)ᘁ ⟶ q.out) : f = 0 :=
  (dualHomEquiv p q).map_eq_zero_iff.1 (Labels.eq_zero_of_ne (Ne.symm h) _)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The morphisms between the dual and a representative are multiples of one. -/
theorem exists_smul_of_dual_hom {p q : SimpleClass C} {f : (p.out)ᘁ ⟶ q.out} (hf : f ≠ 0)
    (g : (p.out)ᘁ ⟶ q.out) : ∃ z : ℂ, g = z • f :=
  let ⟨z, hz⟩ := exists_smul_out_hom ((dualHomEquiv p q).map_ne_zero_iff.2 hf) (dualHomEquiv p q g)
  ⟨z, (dualHomEquiv p q).injective (hz.trans (map_smul _ z f).symm)⟩

/-- The pairings as morphisms into the dual class. -/
def pairingHomEquiv (p q : SimpleClass C) :
    (q.out ⊗ p.out ⟶ 𝟙_ C) ≃ₗ[ℂ] (q.out ⟶ (SimpleClass.dual ℂ p).out) :=
  (tensorRightHomLinearEquiv q.out p.out (p.out)ᘁ (𝟙_ C)).trans
    (Linear.homCongr ℂ (Iso.refl _) (λ_ _ ≪≫ dualOutIso p))

/-- **A pairing which is not zero pairs a class with its dual.** -/
theorem eq_dual_of_pairing_ne_zero {p q : SimpleClass C} {c : q.out ⊗ p.out ⟶ 𝟙_ C}
    (hc : c ≠ 0) : q = SimpleClass.dual ℂ p :=
  by_contra fun h => hc ((pairingHomEquiv p q).map_eq_zero_iff.1 (Labels.eq_zero_of_ne h _))

/-- The pairings of two classes are multiples of one. -/
theorem exists_smul_pairing {p q : SimpleClass C} {c : q.out ⊗ p.out ⟶ 𝟙_ C} (hc : c ≠ 0)
    (d : q.out ⊗ p.out ⟶ 𝟙_ C) : ∃ z : ℂ, d = z • c :=
  let ⟨z, hz⟩ := exists_smul_out_hom ((pairingHomEquiv p q).map_ne_zero_iff.2 hc)
    (pairingHomEquiv p q d)
  ⟨z, (pairingHomEquiv p q).injective (hz.trans (map_smul _ z c).symm)⟩

/-- The morphisms into the word of two letters as morphisms between representatives. -/
def pairWordEquiv (p q : SimpleClass C) :
    (𝟙_ C ⟶ tensorWord [p.out, q.out]) ≃ₗ[ℂ] ((SimpleClass.dual ℂ p).out ⟶ q.out) :=
  (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso p.out (ρ_ q.out))).trans
    ((tensorLeftHomLinearEquiv (𝟙_ C) p.out (p.out)ᘁ q.out).symm.trans
      ((Linear.homCongr ℂ (ρ_ _) (Iso.refl _)).trans (dualHomEquiv p q)))

/-- **A sphere word of two classes that are not dual has no invariants.** -/
theorem hom_pairWord_eq_zero {p q : SimpleClass C} (h : q ≠ SimpleClass.dual ℂ p)
    (u : 𝟙_ C ⟶ tensorWord [p.out, q.out]) : u = 0 :=
  (pairWordEquiv p q).map_eq_zero_iff.1 (Labels.eq_zero_of_ne (Ne.symm h) _)

/-- A word of two letters has at most one invariant. -/
theorem finrank_pairWord_le_one (p q : SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorWord [p.out, q.out]) ≤ 1 := by
  rw [(pairWordEquiv p q).finrank_eq]
  by_cases h : SimpleClass.dual ℂ p = q
  · subst h
    exact finrank_le_one _ fun f => ⟨_, (Labels.eq_coef_smul rfl f).symm⟩
  · refine finrank_le_one 0 fun f => ⟨0, ?_⟩
    rw [Labels.eq_zero_of_ne h f, smul_zero]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The mate is onto. -/
theorem mate_surjective (p q : C) : Function.Surjective (mate (p := p) (q := q)) := fun f =>
  ⟨(tensorRightHomEquiv q p pᘁ (𝟙_ C)).symm (f ≫ (λ_ pᘁ).inv), by
    simp only [mate, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

end BordismPresentation.ModularFunctor

end
