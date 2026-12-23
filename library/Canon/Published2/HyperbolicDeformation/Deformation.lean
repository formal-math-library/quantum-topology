/-
Deformations of hyperbolic structures on 3-manifolds and the Dehn surgery coefficients that they
give.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.GeneralizedDehnSurgery

/-!
# Deformations of hyperbolic structures

The complete hyperbolic structure of a 3-manifold with cusps can be deformed to incomplete ones. An
end of the manifold then has a generalized Dehn surgery coefficient, a pair of real numbers, or it
is still a cusp, with coefficient `∞`.

## Main definitions

* `Published2.HyperbolicDeformation.IsDeformation P φ`: the family `φ` of hyperbolic structures is a
  deformation of the structure `P`.
* `Published2.HyperbolicDeformation.deformedCoefficients S m l`: the coefficients that the ends of a
  manifold with the complete structure `S` get in the deformations of `S`.
-/

open Hyperbolic

namespace Published2.HyperbolicDeformation

variable {X : Type*} [TopologicalSpace X]

/-- The one-parameter family `φ s`, `0 ≤ s ≤ 1`, of hyperbolic structures on a 3-manifold is a
**deformation** of the hyperbolic structure `P`: the developing map of `φ s` depends continuously
on `s`, for uniform convergence on compact subsets of the universal cover, and for `s = 0` it is
that of `P`. For the complete structure of a quotient of `H³`, the family starts with the identity
of `H³`.

See more: standard textbooks
Convention: the structures are given with developing maps on a fixed universal cover; the charts of `φ 0` may be other charts of the structure `P`. -/
def IsDeformation {E Γ : Type*} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e)
    (φ : unitInterval → DevelopingPair e) : Prop :=
  Continuous φ ∧ (φ 0).dev = P.dev

/-- The **Dehn surgery coefficients of the deformations** of the complete hyperbolic structure `S`
on `X`: the families `d` of points of `ℝ² ∪ {∞}` for which the complete structure can be deformed to
a hyperbolic structure on `X` whose `i`-th end has the generalized Dehn surgery coefficient `d i`,
for every `i`. The group of the `i`-th end, a cusp of `S`, has the generators `m i` and `l i`.

See more: thurston-gt3m-notes p.116 ; thurston-gt3m-notes p.114
Convention: the ends considered need not be all the ends of `X`; the deformations need not be small. -/
def deformedCoefficients (S : CompleteStructure X) {ι : Type*} (m l : ι → S.Γ) :
    Set (ι → OnePoint (ℝ × ℝ)) :=
  {d | ∃ φ, IsDeformation S.developingPair φ ∧
    ∀ i, (φ 1).HasDehnSurgeryCoefficient (m i) (l i) (d i)}

end Published2.HyperbolicDeformation
