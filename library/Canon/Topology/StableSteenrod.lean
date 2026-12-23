import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.Topology.FormalSuspension
import Canon.Topology.StableSpace

/-!
# Steenrod squares on the cohomology of formal suspensions

The reduced cohomology of a formal suspension `E = (X, n)` of a pointed space in degree `i` is
the cohomology of `X` relative to its base point in degree `i - n`.  The Steenrod squares of the
pair of `X` and its base point therefore act on the reduced cohomology modulo 2 of `E`, raising
the degree by `k`: this is the action of the Steenrod squares on the cohomology of the spectrum
that `E` stands for.

## Main definition

* `Topology.FormalSuspension.sq k E i`: the Steenrod square
  `Sqᵏ : H̃ⁱ(E; ℤ/2) → H̃ⁱ⁺ᵏ(E; ℤ/2)`.
-/

universe u

namespace Topology

namespace FormalSuspension

/-- **The Steenrod square** `Sqᵏ : H̃ⁱ(E; ℤ/2) → H̃ⁱ⁺ᵏ(E; ℤ/2)` on the reduced cohomology
modulo 2 of a formal suspension `E = (X, n)` of a pointed space: the Steenrod square
`Sqᵏ : Hⁱ⁻ⁿ(X, x₀; ℤ/2) → Hⁱ⁻ⁿ⁺ᵏ(X, x₀; ℤ/2)` of the space `X` relative to its base point `x₀`,
and the zero map when `i < n`, where the reduced cohomology of `E` in degree `i` is zero.  On
the families of classes by which the reduced cohomology is given, the component of `Sqᵏ c` in
degree `m` is `Sqᵏ` of the component of `c` in degree `m - k` when `k ≤ m`, and `0` otherwise.
As the Steenrod squares of spaces are stable, this is how they act on the cohomology of the
suspension spectrum of `X`, formally suspended `n` times.

See more: lipshitz-sarkar-steenrod-square p.5
See more: lipshitz-sarkar-steenrod-square p.2
Convention: the squares of a formal suspension `(X, n)` are those of the space `X` relative to its base point, moved by `n` degrees; no identification with a suspension of `X` is made. -/
noncomputable def sq (k : ℕ) (E : FormalSuspension.{u}) (i : ℤ) :
    E.reducedCohomology (ZMod 2) (ZMod 2) i →ₗ[ZMod 2]
      E.reducedCohomology (ZMod 2) (ZMod 2) (i + k) :=
  LinearMap.pi fun m : {m : ℕ // (m : ℤ) + E.degree = i + k} =>
    if h : k ≤ m.1 then
      (AlgebraicTopology.steenrodSq k {E.space.pt} (Nat.sub_add_cancel h)).comp
        (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E
          (show ((m.1 - k : ℕ) : ℤ) + E.degree = i by have := m.2; omega)).toLinearMap
    else 0

end FormalSuspension

end Topology
