import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The invariant of a simple Lie group in Witten's normalisation

A compact simple simply connected group enters through its normalised Cartan datum. At the level
`k` the parameter is `v = exp (πi/ℓ)`, `ℓ = m (k + h^∨)` with `m` the lacing number, the colour is
the sum of `dim_q V_λ` times `V_λ` over the weights `λ` of the fundamental alcove at `ℓ`, and the
value `τ_M(Ω)` of this colour is multiplied by a power of `𝒟⁻¹`, `𝒟² = ∑ (dim_q V_λ)²`, so that
`S¹ × S²` gets `1`.

## Main definitions

* `Canon.CartanDatum.shiftedLevel`, `Canon.CartanDatum.shiftedLevelRoot`: the integer `ℓ` and the
  root of unity;
* `Canon.CartanDatum.alcoveWeights`, `Canon.CartanDatum.alcoveColour`,
  `Canon.CartanDatum.alcoveScale`: the weights, the colour and the number `𝒟⁻¹`;
* `Canon.ClosedOrientedManifold.IsWittenLieInvariant`: the invariant.
-/

noncomputable section

namespace Canon

namespace CartanDatum

variable {I : Type*} (D : CartanDatum I) (k : ℕ)

/-- The integer `ℓ = m (k + h^∨)` of the level `k`, `m` the lacing number and `h^∨` the dual
Coxeter number. -/
def shiftedLevel : ℕ :=
  D.lacingNumber * (k + D.dualCoxeterNumber)

/-- The root `ζ = exp (πi/(ℓ N))`, `N` the connection index, of order `N` of the parameter
`v = exp (πi/ℓ)` of the level `k`. -/
def shiftedLevelRoot : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (D.shiftedLevel k * D.connectionIndex)))
    (Complex.exp_ne_zero _)

variable [Fintype I]

/-- The dominant weights of the fundamental alcove at `ℓ = m (k + h^∨)`, those of level at most
`k`; for a normalised simple datum each of their coordinates is less than `ℓ`. -/
def alcoveWeights : Finset (I → ℕ) :=
  open scoped Classical in
  {w ∈ Fintype.piFinset fun _ : I => Finset.range (D.shiftedLevel k) |
    (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove (D.shiftedLevel k)}

/-- The colour of the level `k`: the sum of `dim_q V_λ` times `V_λ` over the weights of the
fundamental alcove. -/
def alcoveColour : Colour I ℂ :=
  ∑ w ∈ D.alcoveWeights k,
    Finsupp.single w (D.weylQuantumDimension (D.quantumParameter (D.shiftedLevelRoot k)) w)

/-- The number `𝒟⁻¹`, `𝒟` the positive square root of the sum of the squares of the quantum
dimensions of the weights of the fundamental alcove, which are real. -/
def alcoveScale : ℝ :=
  (Real.sqrt (∑ w ∈ D.alcoveWeights k,
    ‖D.weylQuantumDimension (D.quantumParameter (D.shiftedLevelRoot k)) w‖ ^ 2))⁻¹

end CartanDatum

namespace SpatialFramedLink

/-- The factor `𝒟 ^ (-1 - ν)`, `ν` the nullity of the linking matrix, that takes the value `τ(Ω)`
of a framed link at the level `k` of a simple Lie algebra to Witten's normalisation. -/
def wittenLieFactor (L : SpatialFramedLink) {I : Type*} [Fintype I] (D : CartanDatum I) (k : ℕ) :
    ℂ :=
  ((D.alcoveScale k : ℝ) : ℂ) ^ (1 + (L.numComponents - (L.sigmaPos + L.sigmaNeg)))

end SpatialFramedLink

namespace ClosedOrientedManifold

/-- `z` is the value `Z_k^G(M) = τ_r^G(M) / τ_r^G(S¹ × S²)`, `r = k + h^∨`, of the quantum invariant
of the oriented manifold for the compact simple simply connected group `G` with normalised Cartan
datum `D`. Here `τ_r^G` is the invariant `ω(L) x ^ (-|L|) y ^ (-σ)` of Crane, Kauffman and Yetter
for the category `G_k`, at `q = exp (πi/ℓ)`, `ℓ = m (k + h^∨)`, whose simple objects are the
weights of the fundamental alcove at `ℓ`, with `x = 𝒟` and `y = a₊ / 𝒟` for the values `a_±` of
the unknots framed `±1`. As `a₊ a₋ = 𝒟²` and `τ_r^G (S¹ × S²) = 𝒟`, the quotient is
`𝒟 ^ (-1 - ν)` times `ω(L) / (a₊ ^ σ₊ a₋ ^ σ₋)`, with `ν` the nullity of the linking matrix.


-/
def IsWittenLieInvariant {I : Type*} [Fintype I] (M : ClosedOrientedManifold 3)
    (D : CartanDatum I) (k : ℕ) (z : ℂ) : Prop :=
  D.IsNormalisedSimple ∧
  (∃ (L : SpatialFramedLink) (y : ℂ), M.IsPresentedBy L ∧
    L.IsKirbyColourValue D (D.shiftedLevelRoot k) (D.alcoveColour k) y) ∧
  ∀ (L : SpatialFramedLink) (y : ℂ), M.IsPresentedBy L →
    L.IsKirbyColourValue D (D.shiftedLevelRoot k) (D.alcoveColour k) y →
    z = L.wittenLieFactor D k * y

end ClosedOrientedManifold

end Canon

end
