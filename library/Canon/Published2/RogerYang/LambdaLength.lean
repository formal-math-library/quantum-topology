/-
Lambda lengths of arcs that may cross themselves.
-/
import Canon.Published2.Penner.CuspVector
import Canon.Teichmuller.Decorated

/-!
# Lambda lengths of arcs with crossings

A decorated hyperbolic structure on a punctured surface gives a number to every arc between
punctures, even if the arc crosses itself.

## Main definitions

* `Published2.RogerYang.HasLambdaLength x k r`: at the point `x` of decorated Teichmüller space the
  arc `k` has the lambda length `r`.
-/

open Filter Matrix Teichmuller Topology UpperHalfPlane
open scoped MatrixGroups

namespace Published2.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- At the point `x` of decorated Teichmüller space the arc `k` has the *lambda length* `r`.

The arc runs through the surface during `(0, 1)`, from a puncture to a puncture, and may cross
itself.  For a hyperbolic metric and horocycles that represent `x`, a lift of `k` to the hyperbolic
plane runs from a cusp to a cusp.  The horocycles there are given by two vectors of the real plane,
up to sign, and `r` is the absolute value of their determinant.

See more: fock-goncharov-moduli-local-systems p.168
See more: roger-yang-skein-algebra-arcs p.14
Convention: for all arcs, as in Roger and Yang, where `r = exp (δ / 2)` with `δ` the signed length of the geodesic between the two horocycles; an arc that can be shrunk into a puncture, for which there is no such geodesic, has the lambda length `0`. -/
def HasLambdaLength (x : DecoratedSpace ι) (k : ℝ → Sbar) (r : ℝ) : Prop :=
  ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (l : ℝ → ℍ) (q₀ q₁ : Puncture ι)
    (g₀ g₁ : SL(2, ℝ)),
    FiniteAreaSpace.mk p hp = x.forget ∧ ContinuousOn l (Set.Ioo 0 1) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ι (p (l t)) = k t) ∧
    IsCuspCoordinate ι p q₀ g₀ ∧ IsCuspCoordinate ι p q₁ g₁ ∧
    Tendsto (fun t => g₀⁻¹ • l t) (𝓝[>] 0) atImInfty ∧
    Tendsto (fun t => g₁⁻¹ • l t) (𝓝[<] 1) atImInfty ∧
    r = |det (of ![Penner.cuspVector g₀ (x.horocycleLength q₀),
      Penner.cuspVector g₁ (x.horocycleLength q₁)])|

end Published2.RogerYang
