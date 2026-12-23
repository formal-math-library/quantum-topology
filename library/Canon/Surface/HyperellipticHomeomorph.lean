/-
Hyperelliptic involutions among homeomorphisms.
-/
import Canon.Surface.Basic
import Canon.Surface.Homeotopy
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Hyperelliptic involutions as homeomorphisms

`Surface.IsHyperellipticInvolution` is about diffeomorphisms and smooth mapping classes.  Here is
the same notion for homeomorphisms.

## Main definition

* `Surface.IsHyperellipticHomeomorph o g τ`: an orientation-preserving involution of a closed
  surface of genus `g` with `2 g + 2` fixed points.
-/

open scoped Manifold

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- An orientation-preserving homeomorphism `τ` of a space `S` is a *hyperelliptic involution* of
genus `g` when `S` is a closed surface of genus `g`, `τ ∘ τ` is the identity and `τ` has exactly
`2 g + 2` fixed points.  For an orientation-preserving homeomorphism this is, in every genus, order
two with minus the identity as action on first homology.

See more: margalit-winarski-birman-hilden-theory p.5
See more: standard textbooks
Convention: sources differ (p.5: order two, `-1` on `H₁`; entry 3104: preserves orientation, six fixed points in genus 2); `2 g + 2` fixed points are asked: equal for `g ≥ 1`; in genus 0, where `H₁ = 0`, deck maps of double covers branched at two points: not every involution, only those preserving orientation. -/
def IsHyperellipticHomeomorph (o : Manifold.Orientation I S) (g : ℕ)
    (τ : homeoGroup o (∅ : Set S)) : Prop :=
  (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ∧
    (Function.fixedPoints (τ : S ≃ₜ S)).ncard = 2 * g + 2 ∧ IsOfType S g 0 0

end Surface
