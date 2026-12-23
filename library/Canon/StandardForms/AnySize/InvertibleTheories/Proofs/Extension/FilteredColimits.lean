import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Filtered colimits of weak equivalences of Kan complexes

A filtered colimit of Kan complexes is a Kan complex, and the map of colimits of a natural weak
equivalence between two filtered diagrams of Kan complexes is a weak equivalence, because horns,
simplices and their boundaries are finite.

## Main results

* `StandardForms.AnySize.kanComplex_of_isColimit`
* `StandardForms.AnySize.isWeakEquivalence_of_isColimit`
-/

universe w

open CategoryTheory Simplicial Limits HomotopicalAlgebra HigherCat
open CobordismLurie.AnyUniverse

open scoped SSet.modelCategoryQuillen

namespace StandardForms.AnySize

variable {J : Type w} [SmallCategory J] [IsFiltered J] {F G : J ⥤ SSet.{w}}

/-- A filtered colimit of Kan complexes is a Kan complex. -/
theorem kanComplex_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, SSet.KanComplex (F.obj j)) : SSet.KanComplex c.pt := by
  have := Cardinal.fact_isRegular_aleph0.{w}
  have : IsCardinalFiltered J Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {σ₀ _} _ => ?_⟩
  obtain ⟨j, σ, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hc σ₀
  have := hF j
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.hornFilling σ
  exact ⟨⟨{ l := τ ≫ c.ι.app j
            fac_left := by rw [reassoc_of% hτ]
            fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

/-- **Filtered colimits of weak equivalences of Kan complexes are weak equivalences.** -/
theorem isWeakEquivalence_of_isColimit {c : Cocone F} (hc : IsColimit c) {d : Cocone G}
    (hd : IsColimit d) (hF : ∀ j, SSet.KanComplex (F.obj j)) (hG : ∀ j, SSet.KanComplex (G.obj j))
    (τ : F ⟶ G) (hτ : ∀ j, IsWeakEquivalence (τ.app j)) (m : c.pt ⟶ d.pt)
    (hm : ∀ j, c.ι.app j ≫ m = τ.app j ≫ d.ι.app j) : IsWeakEquivalence m := by
  have := Cardinal.fact_isRegular_aleph0.{w}
  have : IsCardinalFiltered J Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  have := kanComplex_of_isColimit hc hF
  have := kanComplex_of_isColimit hd hG
  refine isWeakEquivalence_of_factors m fun l σ ρ h => ?_
  obtain ⟨i, a, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hc σ
  obtain ⟨j, b, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hd ρ
  obtain ⟨k, u, v, e⟩ := IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{w} hd
    (a ≫ τ.app i) (∂Δ[l].ι ≫ b) (by rw [Category.assoc, ← hm, ← Category.assoc, h, Category.assoc])
  exact ⟨F.obj k, G.obj k, hF k, hG k, τ.app k, c.ι.app k, d.ι.app k, hτ k, hm k,
    a ≫ F.map u, b ≫ G.map v, by rw [Category.assoc, c.w], by rw [Category.assoc, d.w],
    by rw [Category.assoc, τ.naturality, ← Category.assoc, e, Category.assoc]⟩

end StandardForms.AnySize
