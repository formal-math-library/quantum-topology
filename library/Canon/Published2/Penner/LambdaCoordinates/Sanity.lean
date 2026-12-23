/-
Tests for Penner's lambda-length coordinates.
-/
import Canon.Lemmas.Links2.Penner.LambdaCoordinates
import Canon.Lemmas.Links2.Penner.TorusPoint
import Canon.Published2.Penner.LambdaCoordinates

/-!
# Tests for the lambda-length coordinates

* The coordinate of a class is the lambda length of every member (`lambdaCoordinates_mk`).
* Penner's theorem: on a punctured surface the lambda lengths of an ideal triangulation are a
  homeomorphism onto the families of positive numbers (`isHomeomorph`).
* A flip of an ideal triangulation changes them by a Ptolemy move (`isPtolemyMove`).
* Values on the once-punctured torus, with a flip of the diagonal of the square (`torus_flip`).
* Non-example: on a surface with its punctures forgotten the lambda lengths are no coordinates
  (`not_isHomeomorph_id`).
-/

namespace Published2.Penner.LambdaCoordinatesSanity

open Teichmuller Teichmuller.DecoratedSpace

universe u

variable {S : Type u} {Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {g n : ℕ}

/-- The coordinate of a class is the lambda length of every member of the class. -/
theorem lambdaCoordinates_mk (hS : Surface.IsPuncturedSurface ι g n) (x : DecoratedSpace ι)
    {τ : Set (IsotopyClass S)} (A : Set S) (hA : IsotopyClass.mk A ∈ τ) :
    (lambdaCoordinates x τ (⟨IsotopyClass.mk A, hA⟩ : τ) : ℝ) = lambdaLength x A :=
  coe_lambdaCoordinates_mk hS x A hA

/-- Penner's theorem: the lambda lengths of an ideal triangulation of a punctured surface are
coordinates. -/
theorem isHomeomorph (hS : Surface.IsPuncturedSurface ι g n) {τ : Set (IsotopyClass S)}
    (hτ : IsotopyClass.IsIdealTriangulation τ) :
    IsHomeomorph fun x : DecoratedSpace ι => lambdaCoordinates x τ :=
  isHomeomorph_lambdaCoordinates hS hτ

/-- A flip of an ideal triangulation of a punctured surface changes the lambda lengths by a Ptolemy
move. -/
theorem isPtolemyMove (hS : Surface.IsPuncturedSurface ι g n) {F E : Type} [DecidableEq F]
    {T T' : Surface.IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (x : DecoratedSpace ι) :
    IsotopyClass.IsPtolemyMove
      ⟨Set.range fun e => IsotopyClass.mk (T.edgeSet e), lambdaCoordinates x _⟩
      ⟨Set.range fun e => IsotopyClass.mk (T'.edgeSet e), lambdaCoordinates x _⟩ :=
  isPtolemyMove_lambdaCoordinates hS hne h x

/-- On the once-punctured torus there is a point for which the two sides of the square and its
diagonal have the lambda lengths `√2`, `2√2` and `√2`.  The other diagonal then has the lambda
length `5√2`. -/
theorem torus_flip :
    ∃ (x : DecoratedSpace torusInclusion)
      (T' : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3)),
      Surface.IdealTriangulation.puncturedTorus.IsDiagonalExchange T' 0 2 1 0 ∧
        (∀ e, (lambdaCoordinates x Set.univ ⟨IsotopyClass.mk
          (Surface.IdealTriangulation.puncturedTorus.edgeSet e), trivial⟩ : ℝ) =
            √2 * ![1, 2, 1] e) ∧
        (lambdaCoordinates x Set.univ ⟨IsotopyClass.mk (T'.edgeSet 2), trivial⟩ : ℝ) = √2 * 5 := by
  obtain ⟨x, T', hT, hx, h10⟩ := exists_torus_flip
  have hS := isPuncturedSurface_torusInclusion
  refine ⟨x, T', hT, fun e =>
    (coe_lambdaCoordinates_mk hS x (τ := Set.univ) _ trivial).trans (hx e),
    (coe_lambdaCoordinates_mk hS x (τ := Set.univ) _ trivial).trans ?_⟩
  rw [hx 2] at h10
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  refine mul_left_cancel₀ (Real.sqrt_pos.2 two_pos).ne' ?_
  simpa [← mul_assoc, h2, show (2 : ℝ) * 5 = 10 by norm_num] using h10

/-- Without punctures all arcs have the default lambda length. -/
private theorem lambdaLength_id (x : DecoratedSpace (id : S → S)) (A : Set S) :
    lambdaLength x A = √2 := by
  have h : {δ | HasSignedLength x A δ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun δ h => ?_
    obtain ⟨_, _, _, _, _, _, _, q, _⟩ := h
    exact q.2 ⟨q.1, rfl⟩
  rw [lambdaLength, signedLength, h, Real.sSup_empty, zero_div, Real.exp_zero, mul_one]

/-- Non-example: with the inclusion of the surface in itself, which misses no point, there are no
punctures, and the lambda lengths are no coordinates. -/
theorem not_isHomeomorph_id {τ : Set (IsotopyClass S)} (c : τ) :
    ¬ IsHomeomorph fun x : DecoratedSpace (id : S → S) => lambdaCoordinates x τ := by
  intro h
  obtain ⟨x, hx⟩ := h.surjective fun _ => ⟨1, one_pos⟩
  have h2 : √2 = 1 := (lambdaLength_id x _).symm.trans (congrArg Subtype.val (congrFun hx c))
  norm_num at h2

end Published2.Penner.LambdaCoordinatesSanity
