import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Continuous.Proofs.Deformations
import Canon.TangleGeneral.Smoothing.Proofs.Forget

/-!
# Curves with framed heights are local in all curves

Let the marked curves at each multi-index compare by a weak equivalence with the continuous
families of a model, and those with framed heights with the families in a class of members.  If
every continuous family in the class over the boundary extends to a family over the simplex times
the interval which ends in the class and stays in it over the boundary, then the marked curves
with framed heights are local in all marked curves.

## Main results

* `TangleGeneral.Generation.isLocal_framedCurves_ι_of_models`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (pointwiseSub)
open TangleGeneral.Local (Sub IsLocal)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- **Framed heights are local** in the marked curves, from comparisons with models of continuous
families and extensions of families into the class. -/
theorem isLocal_framedCurves_ι_of_models
    (F : (Fin (k + 1) → SimplexCategory)ᵒᵖ → FamilyModel) (Q : ∀ K, (F K).Member → Prop)
    (ψ : ∀ K, (Marked k).obj K ⟶ (F K).cont)
    (φ : ∀ K, (framedCurves k).toDiagram.obj K ⟶ (pointwiseSub (F K) (Q K) : SSet.{0}))
    (hw : ∀ K, φ K ≫ (pointwiseSub (F K) (Q K)).ι = (framedCurves k).ι.app K ≫ ψ K)
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ K)) (hψ : ∀ K, HigherCat.IsWeakEquivalence (ψ K))
    (h : ∀ K {l : ℕ} (v : (F K).cont _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) → Q K (v.1 s)) →
      ∃ W : Canon.TopologicalSimplex l × I → (F K).Member,
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l × I)),
          (F K).IsFamily (W ∘ w)) ∧
        (∀ s, W (s, 0) = v.1 s) ∧ (∀ s, Q K (W (s, 1))) ∧
        ∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) → ∀ r, Q K (W (s, r))) :
    IsLocal (framedCurves k).ι := by
  refine Local.isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right (hψ K) ?_
  rw [← hw K]
  exact (hφ K).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Continuous.isWeakEquivalence_pointwiseSub_ι (F K) (Q K) (h K)))

end TangleGeneral.Generation
