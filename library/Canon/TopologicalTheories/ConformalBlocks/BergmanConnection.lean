/-
The projective connection of the bidifferential normalised on a Lagrangian subgroup.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.TopologicalTheories.ConformalBlocks.Periods

/-!
# The normalised projective connection

The bidifferential `B(z, w)` of a compact Riemann surface normalised on a Lagrangian subgroup `L`
has vanishing periods in `z` along `L` and is `dz dw / (z - w)²` plus a holomorphic term near the
diagonal.  Expanded in powers of `w` at a point with coordinate `ξ`, its coefficient of `w ^ m` is
`m + 1` times the form with the single pole `dξ / ξ ^ (m + 2)` and zero periods on `L`.  Six
times the finite part on the diagonal is the projective connection `S_L`.

## Main definitions

* `FarTopology.ConformalBlocks.IsNormalisedSecondKind`: these forms with one pole.
* `FarTopology.ConformalBlocks.IsProjectiveConnectionSeries`: the Taylor series of `S_L` in a
  coordinate.
-/

noncomputable section

open AlgebraicTopology BordismB
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable (S : ClosedOrientedManifold 2) [ChartedSpace ℂ S.carrier]

/-- `η` is the normalised differential of the second kind of order `m + 2` at the point `x` for
the coordinate `ξ`, with expansion `c`: it is holomorphic off `x`, its periods against `L`
vanish, and near `x` it is `c(ξ) dξ`, where the only term of `c` of negative degree is
`ξ ^ (-(m + 2))`. -/
def IsNormalisedSecondKind (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (x : S.carrier) (ξ : OpenPartialHomeomorph S.carrier ℂ) (m : ℕ)
    (η : CovectorField S.carrier) (c : LaurentSeries ℂ) : Prop :=
  IsHolomorphicFormOn η {x}ᶜ ∧ HasZeroPeriods S η {x}ᶜ L ∧
    (∀ k : ℤ, k < 0 → c.coeff k = if k = -((m : ℤ) + 2) then 1 else 0) ∧
    ∃ f : ℂ → ℂ, c.IsExpansionAtZero f ∧
      ∀ y ∈ ξ.source \ {x}, ∀ v : TangentSpace (𝓡 2) y,
        η y v = f (ξ y) * coordinateDifferential ξ y v

/-- **The projective connection of the bidifferential normalised on `L`**, by its Taylor series
`s` at the point `x` in the coordinate `ξ`: with `B = (1 / (z - w)² + ∑ bₙₘ zⁿ wᵐ) dz dw` the
bidifferential whose periods in `z` against `L` vanish, `s` is the series of `6 ∑ bₙₘ zⁿ⁺ᵐ`.
The coordinate `ξ` is a holomorphic chart centred at `x`.
The numbers `bₙₘ / (m + 1)` are read off the normalised differentials of the second kind, whose
singular parts are those of the expansion of `dz dw / (z - w)²` in powers of `w`.

See more: standard textbooks
Convention: standard for a complex structure of `S` (smooth positively oriented holomorphic atlas) and `L` with `S.IsCupLagrangian L` split by components: then `s` exists uniquely. Else a default outside the domain, none or many series. Periods on loops dual to `L` (cohomology as homology). Six: Schwarzian. -/
def IsProjectiveConnectionSeries (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (x : S.carrier) (ξ : OpenPartialHomeomorph S.carrier ℂ) (s : LaurentSeries ℂ) : Prop :=
  (ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier ∧ x ∈ ξ.source ∧ ξ x = 0) ∧
  ∃ (η : ℕ → CovectorField S.carrier) (c : ℕ → LaurentSeries ℂ),
    (∀ m, IsNormalisedSecondKind S L x ξ m (η m) (c m)) ∧
      (∀ k : ℤ, k < 0 → s.coeff k = 0) ∧
        ∀ k : ℕ, s.coeff (k : ℤ) =
          6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (c m).coeff ((k : ℤ) - m)

end FarTopology.ConformalBlocks

end
