import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

/-!
# The product of two spectra

The product of two spectra of simplicial sets is taken in every level.

## Main definitions

* `Published2.SpectrumProduct.product E W`: the product of `E` and `W`.
* `Published2.SpectrumProduct.fst E W`: the projection to the first factor.
* `Published2.SpectrumProduct.inl E W`: the inclusion of the first factor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace Published2.SpectrumProduct

/-- The product `E × W` of two spectra of simplicial sets: `(E × W)ₙ = Eₙ × Wₙ`, with base point
`(∗, ∗)` and structure map `((e, w), t) ↦ (σₙ(e, t), σₙ(w, t))`.

See more: standard textbooks -/
def product (E W : SSet.Spectrum.{u}) : SSet.Spectrum.{u} where
  X n := E.X n ⊗ W.X n
  base n := lift (E.base n) (W.base n)
  σ n := lift ((fst (E.X n) (W.X n) ▷ Δ[1]) ≫ E.σ n) ((snd (E.X n) (W.X n) ▷ Δ[1]) ≫ W.σ n)
  σ_base n := by
    simp only [comp_lift, ← comp_whiskerRight_assoc, lift_fst, lift_snd, E.σ_base, W.σ_base]
  σ_boundary n := by
    simp only [comp_lift, whisker_exchange_assoc, E.σ_boundary, W.σ_boundary, comp_toUnit_assoc]

/-- The projection `E × W → E` of a product of spectra, `(e, w) ↦ e` in every level.

See more: standard textbooks -/
def fst (E W : SSet.Spectrum.{u}) : product E W ⟶ E where
  app n := CartesianMonoidalCategory.fst (E.X n) (W.X n)
  base _ := lift_fst _ _
  σ _ := lift_fst _ _

/-- The inclusion `E → E × W` of a factor, `e ↦ (e, ∗)` in every level.

See more: standard textbooks -/
def inl (E W : SSet.Spectrum.{u}) : E ⟶ product E W where
  app n := lift (𝟙 (E.X n)) (toUnit (E.X n) ≫ W.base n)
  base n := by
    simp only [product, comp_lift, Category.comp_id, comp_toUnit_assoc, toUnit_unit,
      Category.id_comp]
  σ n := by
    simp only [product, comp_lift, Category.comp_id, comp_toUnit_assoc, ← comp_whiskerRight_assoc,
      lift_fst, lift_snd, id_whiskerRight, Category.id_comp]
    rw [comp_whiskerRight_assoc, W.σ_base, comp_toUnit_assoc]

end Published2.SpectrumProduct
