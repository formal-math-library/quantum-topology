import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour

/-!
# Witten–Reshetikhin–Turaev invariants for simple Lie algebras

The invariant of a strong Kirby colour, and the roots of unity at which the colour `Ω_g` is one.

## Main definitions

* `Canon.CartanDatum.IsWRTRoot`: the roots of unity at which the invariant is defined.
* `Canon.ClosedOrientedManifold.IsLieWRTInvariant`: the invariant itself.
-/

noncomputable section

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The set `Z'_g`, for a simple Lie algebra with short roots of squared length two, of roots of
unity `ζ` for which `Ω_g(ζ)` is a strong Kirby colour.


-/
def IsWRTRoot (ζ : ℂˣ) : Prop :=
  IsOfFinOrder ζ ∧ D.IsStrongKirbyColour ζ (D.kirbyCandidate ζ) ∧ D.IsNormalisedSimple

end CartanDatum

namespace SpatialFramedLink

variable {I : Type*} [Fintype I] (L : SpatialFramedLink) (D : CartanDatum I)

/-- `x` is the number `τ(Ω)` of a framed link at `ζ`: the value with every component coloured by
`Ω`, divided by those of the unknots framed `±1` to the powers of the two inertia indices of the
linking matrix.


-/
def IsKirbyColourValue (ζ : ℂˣ) (Ω : CartanDatum.Colour I ℂ) (x : ℂ) : Prop :=
  ∃ (y : ℂ) (u : ℤˣ → ℂ), D.IsLinkColourValue ζ L (fun _ => Ω) y ∧
    (∀ ε : ℤˣ, u ε ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ : Unit => Ω) (u ε)) ∧
    x = y / (u 1 ^ L.sigmaPos * u (-1) ^ L.sigmaNeg)

end SpatialFramedLink

namespace ClosedOrientedManifold

variable {I : Type*} [Fintype I] (M : ClosedOrientedManifold 3) (D : CartanDatum I)

/-- `x` is a value `τ_M(Ω)` at `ζ` for a Kirby colour `Ω`: the number of some framed link that
presents `M`.


-/
def IsKirbyColourInvariant (ζ : ℂˣ) (Ω : CartanDatum.Colour I ℂ) (x : ℂ) : Prop :=
  D.IsKirbyColour ζ Ω ∧
    ∃ L : SpatialFramedLink, M.IsPresentedBy L ∧ L.IsKirbyColourValue D ζ Ω x

/-- `x` is a value `τ^g_M(ξ; ζ)` of the invariant of `M` for a simple Lie algebra at `ζ` in
`Z'_g`: the one of the colour `Ω_g(ζ)`.


-/
def IsLieWRTInvariant (ζ : ℂˣ) (x : ℂ) : Prop :=
  D.IsWRTRoot ζ ∧ M.IsKirbyColourInvariant D ζ (D.kirbyCandidate ζ) x

end ClosedOrientedManifold

end Canon

end
