/-
Penner's formula for the Weil–Petersson form in lambda lengths.
-/
import Canon.Surface.Punctured
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.TwistCoordinate.DecoratedForm

/-!
# The Weil–Petersson form in lambda lengths

## Main statements

* `FurtherTheory.isDecoratedWeilPeterssonForm_lambdaLength`: Penner's formula.
-/

open Teichmuller

namespace FurtherTheory

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*} [Fintype F] [Fintype E]

/-- **Penner's formula for the Weil–Petersson form.**  Let `S` be a closed surface of genus `g`
with `n ≥ 1` punctures, `2g - 2 + n > 0`, oriented so that the faces of the ideal triangulation
`T` list their sides counterclockwise.  The lambda lengths of the arcs of `T` are real-analytic
functions on the decorated Teichmüller space; they are positive and take all positive values.
The pullback of `ω_WP` to the decorated space, where `ω_WP = ∑ dℓᵢ ∧ dτᵢ` in the length and twist
coordinates of every pants decomposition, is twice the two-form of `T` in the lambda lengths: `-2`
times the sum over the faces, with sides `a, b, c` counterclockwise, of
`d log λa ∧ d log λb + d log λb ∧ d log λc + d log λc ∧ d log λa`.

Catalogue: qt-thm-w-penner-s-lambda-length-formula-for-the-weilpeter
Convention: the orientation is that of the triangulation; a form on the decorated space is evaluated on vectors `v`, `w` of the coordinate space, `d log λa (v) = v a / λa`; sides taken clockwise change the sign, so `2` stands for `-2`.
First proved or stated (we believe): Penner (1987), The moduli space of punctured surfaces; Penner (1992), Weil–Petersson volumes. -/
theorem isDecoratedWeilPeterssonForm_lambdaLength (hS : Surface.IsPuncturedSurface ι g n)
    (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) :
    (∀ e, DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace ι =>
      x.lambdaLength (T.edgeSet e)) ∧
    (Set.range fun (x : DecoratedSpace ι) e => x.lambdaLength (T.edgeSet e)) =
      {y | ∀ e, 0 < y e} ∧
    IsDecoratedWeilPeterssonForm T fun (x : DecoratedSpace ι) v w =>
      2 * triangleTwoForm T (fun e => x.lambdaLength (T.edgeSet e)) v w :=
  sorry

end FurtherTheory
