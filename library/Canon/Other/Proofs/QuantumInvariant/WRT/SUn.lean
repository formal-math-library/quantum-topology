import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The SU(n) quantum invariant in Witten's normalisation

At the level `k` the parameter is `v = exp (πi/(k + n))`, the colour is the sum of `dim_q V_λ`
times `V_λ` over the weights `λ` of level at most `k`, and the value `τ_M(Ω)` of this colour is
multiplied by a power of `𝒟⁻¹`, `𝒟² = ∑ (dim_q V_λ)²`, so that `S¹ × S²` gets `1` and the
three-sphere `𝒟⁻¹`.

## Main definitions

* `Canon.CartanDatum.levelWeights`, `Canon.CartanDatum.suLevelRoot`,
  `Canon.CartanDatum.levelColour`, `Canon.CartanDatum.levelScale`: the weights, the parameter, the
  colour and the number `𝒟⁻¹`;
* `Canon.ClosedOrientedManifold.IsWittenSUInvariant`: the invariant.
-/

noncomputable section

namespace Canon

namespace CartanDatum

variable (n k : ℕ)

/-- The dominant weights of `sl_n` of level at most `k`: coordinates with sum at most `k`. -/
def levelWeights : Finset (Fin (n - 1) → ℕ) :=
  {w ∈ Fintype.piFinset fun _ : Fin (n - 1) => Finset.range (k + 1) | ∑ i, w i ≤ k}

/-- The root `ζ = exp (πi/(n (k + n)))` of order `n` of `v = exp (πi/(k + n))`, that of the
level `ℓ = k + n` for `sl_n`. -/
def suLevelRoot : ℂˣ :=
  (typeA (n - 1)).levelRoot (k + n)

/-- The colour of the level `k`: the sum of `dim_q V_λ` times `V_λ` over the weights of level at
most `k`. -/
def levelColour : Colour (Fin (n - 1)) ℂ :=
  ∑ w ∈ levelWeights n k,
    Finsupp.single w ((typeA (n - 1)).weylQuantumDimension ((typeA (n - 1)).quantumParameter (suLevelRoot n k)) w)

/-- The number `𝒟⁻¹`, `𝒟` the positive square root of the sum of the squares of the quantum
dimensions of the weights of level at most `k`, which are real. -/
def levelScale : ℝ :=
  (Real.sqrt (∑ w ∈ levelWeights n k,
    ‖(typeA (n - 1)).weylQuantumDimension ((typeA (n - 1)).quantumParameter (suLevelRoot n k)) w‖ ^ 2))⁻¹

end CartanDatum

namespace SpatialFramedLink

/-- The factor `𝒟 ^ (-1 - ν)`, `ν` the nullity of the linking matrix, that takes the value
`τ(Ω)` of a framed link at the level `k` to Witten's normalisation. -/
def wittenSUFactor (L : SpatialFramedLink) (n k : ℕ) : ℂ :=
  ((CartanDatum.levelScale n k : ℝ) : ℂ) ^ (1 + (L.numComponents - (L.sigmaPos + L.sigmaNeg)))

end SpatialFramedLink

namespace ClosedOrientedManifold

/-- `z` is the value `Z_k` of the quantum `SU(n)` invariant of the oriented manifold at the level
`k`, in Witten's normalisation `τ_r(M) / τ_r(S¹ × S²)`, `r = k + n`. Here `τ_r` is the invariant
`ω(L) x ^ (-|L|) y ^ (-σ)` of Crane, Kauffman and Yetter for the category `SU(n)_k`, whose simple
objects are the weights of level at most `k`, with `x = 𝒟` and `y = a₊ / 𝒟` for the values `a_±`
of the unknots framed `±1`. As `a₊ a₋ = 𝒟²` and `τ_r (S¹ × S²) = 𝒟`, the quotient is
`𝒟 ^ (-1 - ν)` times `ω(L) / (a₊ ^ σ₊ a₋ ^ σ₋)`, with `ν` the nullity of the linking matrix.


-/
def IsWittenSUInvariant (M : ClosedOrientedManifold 3) (n k : ℕ) (z : ℂ) : Prop :=
  (∃ (L : SpatialFramedLink) (y : ℂ), M.IsPresentedBy L ∧
    L.IsKirbyColourValue (CartanDatum.typeA (n - 1)) (CartanDatum.suLevelRoot n k)
      (CartanDatum.levelColour n k) y) ∧
  ∀ (L : SpatialFramedLink) (y : ℂ), M.IsPresentedBy L →
    L.IsKirbyColourValue (CartanDatum.typeA (n - 1)) (CartanDatum.suLevelRoot n k)
      (CartanDatum.levelColour n k) y →
    z = L.wittenSUFactor n k * y

end ClosedOrientedManifold

end Canon

end
