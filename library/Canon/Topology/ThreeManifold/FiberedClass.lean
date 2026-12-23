import Canon.Topology.FiberBundle.Classical
import Canon.Topology.FibersOverCircle
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The class induced by a map to the circle

A continuous map `f : N → S¹` induces a homomorphism `π₁(N, x) → π₁(S¹, f x) = ℤ`. The
identification with `ℤ` is the winding number `Circle.windingNumber`, so that the loop going
once counterclockwise around the circle goes to `+1`.

## Main definitions

* `Circle.inducedClassOfMap f x`: the induced class, on `FundamentalGroup.Concat N x`.
* `FibersOverCircle N x φ`: some fibre bundle projection `N → S¹` induces `φ`.
-/

universe u

noncomputable section

namespace Circle

/-- The class induced by a continuous map `f : N → S¹` at a base point `x`: the homomorphism
`π₁(N, x) → ℤ` that sends the class of a loop `γ` at `x` to the winding number of the loop
`f ∘ γ` in the circle.

See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: `π₁(S¹, f x) = ℤ` is the winding number, `+1` on the counterclockwise generator; `N` is any topological space with a base point, the source's 3-manifolds being a case; `ℤ` is written multiplicatively and loop classes multiply in concatenation order. -/
def inducedClassOfMap {N : Type u} [TopologicalSpace N] (f : C(N, Circle)) (x : N) :
    FundamentalGroup.Concat N x →* Multiplicative ℤ :=
  ((windingNumber (f x)).comp (FundamentalGroup.map f x)).fromOpposite fun _ _ => Commute.all _ _

end Circle

end

/-- The pair `(N, φ)` fibers over the circle: some locally trivial fibre bundle projection
`f : N → S¹`, with any space as fibre, induces the class `φ` on fundamental groups.

See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: `N` is any topological space with a base point `x` and `φ` any class, zero or not; the source's pairs of a 3-manifold and a nonzero class are a case. -/
def FibersOverCircle (N : Type u) [TopologicalSpace N] (x : N)
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ) : Prop :=
  ∃ (F : Type u) (_ : TopologicalSpace F) (f : C(N, Circle)), Bundle.IsFiberBundle F f ∧
    Circle.inducedClassOfMap f x = φ
