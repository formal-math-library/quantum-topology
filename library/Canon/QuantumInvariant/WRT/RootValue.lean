import Canon.QuantumInvariant.WRT
import Canon.RootSystem.LacingNumber

/-!
# The quantum invariant of a simple Lie algebra at a root of unity of admissible order

For a simple Lie algebra with lacing number `d` the quantum invariant of closed oriented
3-manifolds is taken at the roots of unity whose order is a multiple of `d`.

## Main definitions

* `WRT.Lie.IsQuantumValue C ξ M o z`: the number `z` is that invariant of `(M, o)` at `ξ`.
-/

open scoped Manifold ContDiff
open QuantumGroup

namespace WRT

namespace Lie

/-- The complex number `z` is the quantum invariant `τ_ξ^𝔤(M)` of the oriented closed
3-manifold `(M, o)`, for the simple Lie algebra `𝔤` with Cartan datum `C` and lacing number `d`,
at a root of unity `ξ` whose order is divisible by `d`: it is a value at `ξ` of the surgery
formula of Witten, Reshetikhin and Turaev (`WRT.Lie.IsValueAt`), normalised to `1` on the
3-sphere, for a root `ζ` of `ξ` at which the Kirby colour is a strong one.

See more: ohtsuki-problems-invariants p.119
See more: ohtsuki-problems-invariants p.99
See more: habiro-le-unified-simple-lie p.5
See more: habiro-le-unified-simple-lie p.5
Convention: a relation, one value for each admissible choice of the root `ζ` of `ξ`; at an order at which no root gives a strong Kirby colour it has no value, and the values that are fixed there by agreement are not part of it; the lacing number is `CartanDatum.rootLengthRatio`. -/
def IsQuantumValue {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ξ : ℂ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  IsOfFinOrder ξ ∧ C.rootLengthRatio ∣ orderOf ξ ∧ IsValueAt C ξ M o z

end Lie

end WRT
