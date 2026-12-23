import Canon.Kirby.Surgery
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Published3.WRT.KirbyColour

/-!
# The invariant of 3-manifolds of a Kirby colour

Let `Ω` be a Kirby colour of the simple Lie algebra of the Cartan datum `C` at the root of unity
`ζ`.  The value at `ζ` of a framed link with all components coloured by `Ω` is an invariant of
framed links that does not change under handle slides.  Divided by the values of unknots with the
framings `1` and `-1`, as many as the linking matrix has positive and negative eigenvalues, it is an
invariant of the 3-manifold obtained by surgery along the link.

## Main definitions

* `Published3.WRT.Lie.IsKirbyColourValue C ζ Ω L z`: the normalised value of the framed link `L`.
* `Published3.WRT.Lie.IsKirbyColourInvariant C ζ Ω M o z`: the invariant of the oriented 3-manifold
  `(M, o)`.
-/

open scoped Manifold
open Metric QuantumGroup

namespace Published3

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂ)
  (Ω : (I → ℤ) → RatFunc ℂ)

/-- The number `z` is the value at the framed link `L` in the 3-sphere of the surgery formula of the
Kirby colour `Ω` at the root of unity `ζ`:

`ev_ζ (J_L (Ω, …, Ω) / (J_{U₊} (Ω) ^ σ₊ * J_{U₋} (Ω) ^ σ₋))`,

where `U₊` and `U₋` are the unknots with the framings `1` and `-1`, and `σ₊` and `σ₋` are the
numbers of positive and of negative eigenvalues of the linking matrix of `L`.

See more: habiro-le-unified-simple-lie p.92
Convention: the three invariants are evaluated at `ζ` before they are divided. -/
def IsKirbyColourValue {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (z : ℂ) : Prop :=
  IsKirbyColour C ζ Ω ∧ ∃ x a b : ℂ, IsColouredValue C ζ L (fun _ => Ω) x ∧
    IsColouredValue C ζ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ (fun _ => Ω) a ∧
    IsColouredValue C ζ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ (fun _ => Ω) b ∧
    z = x / (a ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
      b ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}

/-- The number `z` is the invariant `τ_M (Ω)` of the oriented 3-manifold `(M, o)`, for the Kirby
colour `Ω` of the simple Lie algebra of `C` at the root of unity `ζ`: the manifold is obtained by
surgery on the 3-sphere along a framed link where the surgery formula of `Ω` has the value `z`.

See more: habiro-le-unified-simple-lie p.92
Convention: a relation, as it is a theorem that all framed links that give `M` have one value. -/
def IsKirbyColourInvariant (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
    (o : Manifold.Orientation J M) (z : ℂ) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
    Kirby.IsSurgery L M o ∧ IsKirbyColourValue C ζ Ω L z

end Lie

end WRT

end Published3
