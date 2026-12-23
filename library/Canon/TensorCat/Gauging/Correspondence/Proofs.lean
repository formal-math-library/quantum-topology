/-
Equivariantization and de-equivariantization are inverse equivalences of bicategories.
-/
import Canon.TensorCat.Gauging.Correspondence.Statements
import Canon.Lemmas.TensorCat.Gauging.Correspondence.LocalEquivalence
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Surjective

/-!
# Equivariantization and de-equivariantization are inverse 2-equivalences

The proof of `TensorCat.equivariantization_deEquivariantization_inverse`: the equivariantization
is a pseudofunctor which is an equivalence on categories of functors and which reaches every
braided fusion category containing `Rep(G)` from its de-equivariantization.
-/

noncomputable section

namespace TensorCat

open CategoryTheory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Bicategory

universe w u

/-- **Equivariantization and de-equivariantization are inverse 2-equivalences.**

Route: Drinfeld, Gelaki, Nikshych and Ostrik show that the equivariantization is a 2-equivalence by
comparing both 2-categories with a third one, of categories with an action of `G × G`. They use
Theorem 4.18: an equivariantization is fusion (`TensorCat.Equivariant.isFusion`), and a category
over the representations, there those of `G × G`, is the equivariantization of its
de-equivariantization (here for `G`, `TensorCat.Gauging.exists_isEquivalence_freeEquivariant`).
Departure: no third 2-category, so neither the observation of Joyal and Street on relative braidings
nor the functor to the Drinfeld centre is needed. The equivariantization is built directly
(`Gauging.equivariantization`, an equivariantization functor by
`Gauging.isEquivariantizationFunctor_equivariantization`). It is an equivalence on categories of
1-morphisms (`Gauging.isEquivalence_mapFunctor_equivariantization`: full faithfulness by retracts of
induced objects, essential surjectivity by the recovery of a category from its equivariantization),
and it sends the de-equivariantization `D_G` of each category `D` to that category
(`Gauging.exists_isDeEquivariantizationOf_equivalent`). Whitehead's criterion for bicategories
(`Gauging.exists_quasiInverse`) then gives the de-equivariantization as a pseudofunctor with both
equivalences to the identities. -/
theorem equivariantization_deEquivariantization_inverse_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (G : Type w) [Group G] [Finite G] :
    ∃ (Φ : BraidedGCrossedFusion.{w, w, w, max u w} k G ⥤ᵖ
          BraidedFusionContainingRep.{w, w, max u w} k G)
      (Ψ : BraidedFusionContainingRep.{w, w, max u w} k G ⥤ᵖ
          BraidedGCrossedFusion.{w, w, w, max u w} k G),
      IsEquivariantizationFunctor Φ ∧ (∀ Y, (Ψ.obj Y).IsDeEquivariantizationOf Y) ∧
        Φ.IsEquivalence ∧
          Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Φ.comp Ψ) ∧
            Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Ψ.comp Φ) := by
  obtain ⟨Ψ, hΨ⟩ := Gauging.exists_quasiInverse
    (Gauging.equivariantization.{w, w, max u w} (k := k) (G := G))
    Gauging.isEquivalence_mapFunctor_equivariantization
    Gauging.exists_isDeEquivariantizationOf_equivalent
  exact ⟨_, Ψ, Gauging.isEquivariantizationFunctor_equivariantization, hΨ⟩

end TensorCat

end
