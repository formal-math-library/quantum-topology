import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze

/-!
# The squeeze depends on the folds alone

Profiles with the same folds and the same values on them squeeze equal families to one family.

## Main results

* `TangleGeneral.Higher.squeezeFold_congr_of_eq`: the squeezed families agree.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Labels (LabelledSimplex Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}

/-- Profiles with the same folds squeeze one family to one. -/
theorem squeezeFold_congr_of_eq {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l} (hσ : σ = σ')
    {C : StarProfile (lastTwoIntervals σ.I)} {C' : StarProfile (lastTwoIntervals σ'.I)}
    (h : IsFoldFamily σ.toPBordSimplex C) (h' : IsFoldFamily σ'.toPBordSimplex C')
    (hC : IsSmoothProfile C.profile) (hC' : IsSmoothProfile C'.profile) (hn : 0 < n)
    (w : Fin (l + 1) → ℝ) (hfold : ∀ t, C'.foldSet t = C.foldSet t ∧
      ∀ X ∈ C.foldSet t, C'.profile (X, t) = C.profile (X, t)) :
    squeezeFold σ' C' h' hC' hn w = squeezeFold σ C h hC hn w := by
  subst hσ
  exact squeezeFold_congr σ C h hC hn w C' h' hC' (fun t ↦ (hfold t).1) fun t ↦ (hfold t).2

end TangleGeneral.Higher
