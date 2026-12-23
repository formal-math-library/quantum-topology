import Canon.TangleGeneral.Higher.Proofs.Birth.Chain

/-!
# A deformation after another

A deformation of data applied to the end of another deformation is again one.  It starts there
when the first one starts at the identity, so stages each defined on a whole part join end to end.

## Main definitions

* `TangleGeneral.Higher.SimplexData.Stage.after Ψ Φ`: `Ψ` applied to the end of `Φ`.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.toSimplex_after`: it is computed by any data of the end.
* `TangleGeneral.Higher.SimplexData.Stage.toSimplex_after_zero`: it starts at the end of `Φ`.
-/

open CategoryTheory Opposite

noncomputable section

namespace TangleGeneral.Higher.SimplexData.Stage

variable {X : SSet.{0}} {S : SimplexData X} (Ψ Φ : S.Stage)

/-- **A deformation applied to the end of another.** -/
def after : S.Stage where
  deform w D := Ψ.deform w (Φ.deform (fun _ ↦ 1) D)
  congr w _ _ h := Ψ.congr w (Φ.congr _ h)
  natural f w D := by
    refine (Ψ.congr _ (D' := S.comap f (Φ.deform (fun _ ↦ 1) D)) ?_).trans (Ψ.natural f w _)
    rw [S.toSimplex_comap]
    exact Φ.natural f (fun _ ↦ 1) D

/-- It is computed by any data of the end. -/
theorem toSimplex_after {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    {E : S.Data L} (h : S.toSimplex (Φ.deform (fun _ ↦ 1) D) = S.toSimplex E) :
    S.toSimplex ((Ψ.after Φ).deform w D) = S.toSimplex (Ψ.deform w E) :=
  Ψ.congr w h

/-- **It starts at the end of the first** when the second starts at the identity. -/
theorem toSimplex_after_zero
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (Ψ.deform (fun _ ↦ 0) D) = S.toSimplex D)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((Ψ.after Φ).deform (fun _ ↦ 0) D) =
      S.toSimplex (Φ.deform (fun _ ↦ 1) D) :=
  h₀ L _

end TangleGeneral.Higher.SimplexData.Stage
