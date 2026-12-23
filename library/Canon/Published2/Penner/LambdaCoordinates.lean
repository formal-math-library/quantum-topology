/-
Penner's lambda-length coordinates on a set of isotopy classes of arcs.
-/
import Canon.Teichmuller.IdealArc
import Canon.Teichmuller.LambdaLength

/-!
# Lambda-length coordinates

A point of the decorated Teichmüller space gives every ideal arc its lambda length.  On a punctured
surface the lambda lengths of the arcs of an ideal triangulation are coordinates, and a flip changes
them by a Ptolemy move.  These are theorems of Penner, proved in
`Canon.Lemmas.Links2.Penner.LambdaCoordinates`.

## Main definitions

* `Published2.Penner.lambdaCoordinates x τ`: the lambda lengths at `x` of the arcs in `τ`.
-/

namespace Published2.Penner

open Teichmuller Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The *lambda-length coordinates* of the point `x` of the decorated Teichmüller space along a set
`τ` of isotopy classes of arcs: the lambda length of every class, a positive number.

See more: kashaev-quantization-teichmuller p.4 ; penner-cell-decomposition-compactification p.8
Convention: a class has the lambda length of a member of it, and on a punctured surface all members have the same. -/
noncomputable def lambdaCoordinates (x : DecoratedSpace ι) (τ : Set (IsotopyClass S)) (c : τ) :
    {r : ℝ // 0 < r} :=
  ⟨lambdaLength x (Quot.out c.1), mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)⟩

end Published2.Penner
