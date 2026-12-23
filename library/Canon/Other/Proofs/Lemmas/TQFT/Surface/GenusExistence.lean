import Canon.Other.Proofs.Lemmas.TQFT.Surface.ComponentData
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelInduction

/-!
# Every surface bordism has component genera

The cylinders and the four models have component genera and these pass to disjoint unions and
composites, so every bordism of closed one-manifolds has them once bordisms with one critical
point are models.

## Main results

* `Bordism.exists_isComponentGenus`: the genera of the components of a bordism.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, TQFT.IsStandardMorse W f →
    {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    TQFT.IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- Every bordism of closed one-manifolds has a genus for each component. -/
theorem exists_isComponentGenus {X Y : ClosedOrientedManifold 1} (W : Bordism X Y) :
    ∃ g, W.IsComponentGenus g := by
  obtain ⟨W', hW, g, hg⟩ := TQFT.hom_induction_models hmodel
    (motive := fun {A B : Bord 1} φ ↦ ∃ W : Bordism A.manifold B.manifold,
      Bord.homMk W = φ ∧ ∃ g, W.IsComponentGenus g)
    (fun {A B C} φ ψ ⟨W, hW, g, hg⟩ ⟨V, hV, g', hg'⟩ ↦ by
      classical
      have := Fintype.ofFinite (ConnectedComponents B.manifold.carrier)
      have := Fintype.ofFinite (ConnectedComponents W.carrier)
      have := Fintype.ofFinite (ConnectedComponents V.carrier)
      obtain ⟨G, -, hG⟩ := W.exists_isComponentGenus_comp V hg hg'
      exact ⟨W.comp V, hW ▸ hV ▸ (Bord.homMk_comp W V).symm, G, hG⟩)
    (fun {A B A' B'} φ ψ ⟨W, hW, g, hg⟩ ⟨V, hV, g', hg'⟩ ↦ by
      obtain ⟨e, -, -, he⟩ := W.exists_equiv_sum V
      exact ⟨W.sum V, hW ▸ hV ▸ rfl, _, he g g' hg hg'⟩)
    (fun σ hσ ↦ ⟨_, rfl, 0, (exists_equiv_cylinder σ hσ).choose_spec.2.2⟩)
    ⟨_, rfl, 0, isComponentGenus_models.2.2.1⟩ ⟨_, rfl, 0, isComponentGenus_models.2.2.2⟩
    ⟨_, rfl, 0, isComponentGenus_models.1⟩ ⟨_, rfl, 0, isComponentGenus_models.2.1⟩
    (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W)
  obtain ⟨e, -, -, he⟩ := W'.exists_equiv_of_isEquivalent (Bord.homMk_eq_iff.1 hW)
  exact ⟨_, he g hg⟩

end Canon.Bordism

end
