import Canon.Published2.SpinSign
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The twisted trace of a framed knot

A representation of the fundamental group of a 3-manifold in `SL₂` attaches a trace to every knot.
A spin structure attaches a sign to every framed knot, and the product of the two numbers is the
value of the knot in the Kauffman bracket skein module with the parameter `A = 1`: under a change of
the representation by signs and a corresponding change of the spin structure it stays the same.

## Main definitions

* `Published2.IsTwistedTrace σ ρ b c`: the twisted trace of a framed knot.
-/

open scoped Manifold MatrixGroups
open Manifold

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {R : Type*} [CommRing R]

/-- The element `c` of the ring `R` is the **twisted trace** `(-1) ^ σ(K) Tr ρ(K)` of a framed knot
`K` in the connected oriented 3-manifold `M`, for the spin structure `σ` and the representation `ρ`
of the fundamental group in `SL₂(R)`. Here `Tr ρ(K)` is the trace of `ρ` on the elements of the
fundamental group that `K` represents, and `σ(K)` is the monodromy of the framing of `K`, so that
`(-1) ^ σ(K)` is minus the sign of the framed knot. The knot is given by a band `b`: it is the curve
`t ↦ b (t, 0)`, of period `1`, framed by the derivative across the band.

See more: bonahon-wong-representations-I p.11
Convention: for any connected oriented 3-manifold, which is `S × [0, 1]` in the source, and any commutative ring, which is `ℂ` there; the knot is run in either direction. -/
def IsTwistedTrace {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB o p₀) {x : M} (ρ : FundamentalGroup M x →* SL(2, R)) (b : ℝ × ℝ → M)
    (c : R) : Prop :=
  ∃ (ε : ℤˣ) (κ : C(Circle, M)) (γ : FundamentalGroup M x),
    IsSpinSign σ (fun _ : Fin 1 => b) ε ∧ (∀ t : ℝ, κ (Circle.exp (2 * Real.pi * t)) = b (t, 0)) ∧
      FundamentalGroup.RepresentsLoop γ κ ∧
        c = -((ε : ℤ) : R) * (ρ γ : Matrix (Fin 2) (Fin 2) R).trace

end Published2
