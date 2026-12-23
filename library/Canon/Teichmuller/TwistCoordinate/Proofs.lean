/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.DecoratedFormula
import Canon.Teichmuller.TwistCoordinate.Statements

/-!
# The Weil–Petersson form in lambda lengths: proof

* `Teichmuller.weilPeterssonPullback_lambdaLength_proved`: the formula for a map that forgets the
  horocycles in the coordinates.
* `FurtherTheory.isDecoratedWeilPeterssonForm_lambdaLength_proved`: Penner's formula.
-/

open Topology

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E κ : Type*} [Fintype F] [Fintype E] [Fintype κ]

namespace Teichmuller

/-- Penner's formula with the sides of the faces counterclockwise, for a map `X` of the coordinate
space that forgets the horocycles. -/
theorem weilPeterssonPullback_lambdaLength_proved (hS : Surface.IsPuncturedSurface ι g n)
    (_hn : 1 ≤ n) (_hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    (c : κ → C(Circle, S)) (hc : IsPantsSystem c) :
    let lam : DecoratedSpace ι → E → ℝ := fun x e =>
      DecoratedSpace.lambdaLength x (T.edgeSet e)
    (∀ e, DecoratedSpace.IsRealAnalytic fun x => lam x e) ∧
    (∀ y : E → ℝ, (∀ e, 0 < y e) → ∃ x, lam x = y) ∧
    (∃ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) ∧
    ∀ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      (∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) →
      ∃ X : (E → ℝ) → FiniteAreaSpace S, (∀ x, X (lam x) = x.forget) ∧
        ∀ (x : DecoratedSpace ι),
          (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (lam x) ∧
            DifferentiableAt ℝ (fun u => twistLength (c i) (τ i) (X u)) (lam x)) ∧
          ∀ v w : E → ℝ,
            weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam x) v w =
              -2 * ∑ f, ∑ k : Fin 3, dlogWedge (lam x) v w (T.side f k) (T.side f (k + 1)) := by
  have h : ∀ (x : DecoratedSpace ι) (A : Set S), DecoratedSpace.lambdaLength x A =
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x A)) := fun x A => by
    rw [DecoratedSpace.lambdaLength, Real.sqrt_mul zero_le_two, Real.exp_half]
  simp only [h, dlogWedge]
  exact FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc

end Teichmuller

namespace FurtherTheory

open Teichmuller

/-- **Penner's formula for the Weil–Petersson form.**

Route: the lambda lengths are analytic coordinates by `Teichmuller.exists_homeomorph_lambdaLength`;
pants decompositions exist by `Teichmuller.exists_isPantsSystem`.
Route: the formula is `FurtherTheory.isDecoratedWeilPeterssonForm_triangleTwoForm`; for every pants
decomposition and all its twists it is `FurtherTheory.exists_chart_lambdaLength`, from the formula
for a map that forgets the horocycles,
`Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants`.
Route: Wolpert's duality of twist and length is `Teichmuller.Penner.exists_twistField`.  The form
does not depend on the triangulation (`Teichmuller.Penner.sideForm_eq_of_liesOver`): elementary
moves keep it (`Teichmuller.Penner.sideForm_eq_of_isFlip`) and join any two triangulations
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`).
Route: departures: no symplectic normal form; a form with the twist fields dual to the lengths is
`∑ dℓ ∧ dτ` once it vanishes on the slice `τ = 0` (`Teichmuller.Penner.eq_sum_wedge`), which the
reflection in the seams preserves (`Teichmuller.FurtherTheory.exists_forget_formula`).  The
hypothesis `n ≥ 1` follows from the triangulation and is not used. -/
theorem isDecoratedWeilPeterssonForm_lambdaLength_proved (hS : Surface.IsPuncturedSurface ι g n)
    (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) :
    (∀ e, DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace ι =>
      x.lambdaLength (T.edgeSet e)) ∧
    (Set.range fun (x : DecoratedSpace ι) e => x.lambdaLength (T.edgeSet e)) =
      {y | ∀ e, 0 < y e} ∧
    IsDecoratedWeilPeterssonForm T fun (x : DecoratedSpace ι) v w =>
      2 * triangleTwoForm T (fun e => x.lambdaLength (T.edgeSet e)) v w := by
  obtain ⟨Ψ, hsource, htarget, hΨ, -⟩ := exists_chart_lambdaLength hS T
  obtain ⟨m, c, hc⟩ := exists_isPantsSystem hS hgn
  have hval : (fun (x : DecoratedSpace ι) e => x.lambdaLength (T.edgeSet e)) = Ψ :=
    (funext fun x => funext (hΨ x)).symm
  refine ⟨(weilPeterssonPullback_lambdaLength_proved hS hn hgn T c hc).1, ?_,
    isDecoratedWeilPeterssonForm_triangleTwoForm hS hgn T⟩
  rw [hval, ← Set.image_univ, ← hsource, Ψ.image_source_eq_target, htarget]

end FurtherTheory
