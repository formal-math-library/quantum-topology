import Canon.RepresentationTheory.Smooth.ShalikaGerm
import Mathlib.Order.Filter.Germ.Basic

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable (K : Type*) [Field K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤]
  [TopologicalSpace 𝔤] (G : Type*) [Group G] [MulAction G 𝔤]

/-- A nice conjugation-invariant function on `𝔤` for the measure `dX`: `F` is invariant under
`Ad(G)` on `𝔤_rs` (`F(Ad(g)X) = F(X)` for `X` and `g • X` regular; `Ad` preserves `𝔤_rs`, so
for `Ad` this is every regular `X`), locally constant on `𝔤_rs` (in its subspace topology), and
its extension by zero from `𝔤_rs` to `𝔤` is locally integrable for `dX`. Values of `F` off
`𝔤_rs` play no role, for any action of `G`.
See more: clay-harmonic-analysis-trace-formula, §13.8, unnumbered.
Catalogue: nt-def-nice-conjugation-invariant-function-on-g. -/
def IsNiceInvariantFunction [MeasurableSpace 𝔤] (dX : Measure 𝔤) (F : 𝔤 → ℂ) : Prop :=
  (∀ (g : G) (X : 𝔤), IsRegular K X → IsRegular K (g • X) → F (g • X) = F X) ∧
    (∀ X : 𝔤, IsRegular K X → ∀ᶠ Y in 𝓝[{Y : 𝔤 | IsRegular K Y}] X, F Y = F X) ∧
    LocallyIntegrable ({X : 𝔤 | IsRegular K X}.indicator F) dX

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- See more: clay-harmonic-analysis-trace-formula, §17.2, following Theorem 17.1.
Catalogue: nt-def-shalika-germ-2. -/
def IsProvisionalShalikaGerms (𝒯 : Set (Subgroup G))
    (μ : ∀ T : 𝒯, QuotientHaarData G (T : Subgroup G)) {ι : Type*} [Fintype ι] (N : ι → 𝔤)
    (ν : ∀ i, QuotientHaarData G (MulAction.stabilizer G (N i)))
    (γ : ι → Filter.Germ (𝓝[{X : 𝔤 | IsRegular K X}] 0) ℂ) : Prop :=
  ∀ f ∈ smoothCompactSupport 𝔤,
    ((fun X => MulAction.regularSemisimpleOrbitalIntegral 𝒯 μ X f : 𝔤 → ℂ) :
        Filter.Germ (𝓝[{X : 𝔤 | IsRegular K X}] 0) ℂ) =
      ∑ i, (ν i).orbitalIntegral (N i) f • γ i

end LieAlgebra

namespace MeasureTheory.QuotientHaarData

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [MulAction G V] [TopologicalSpace V]

/-- The orbital integral `O_X` as a distribution on `V` (`V = 𝔤`): the linear form
`f ↦ O_X(f) = ∫_{G_X\G} f(g⁻¹Xg) dḡ` on `C_c^∞(V)`, for the quotient measure `dḡ = μ.quot` on
`G_X \ G`. The integrals converge (`hX`; a theorem of the source for `G` reductive `p`-adic).
See more: clay-harmonic-analysis-trace-formula, Introduction, unnumbered, prose, p. 396.
Catalogue: nt-def-orbital-integral-5. -/
def orbitalDistribution (X : V) (μ : QuotientHaarData G (MulAction.stabilizer G X))
    (hX : ∀ f ∈ smoothCompactSupport V, Integrable (fun q => f (q.out⁻¹ • X)) μ.quot) :
    Module.Dual ℂ (smoothCompactSupport V) where
  toFun f := QuotientHaarData.orbitalIntegral μ X f
  map_add' f f' := integral_add (hX f f.2) (hX f' f'.2)
  map_smul' c _ := integral_const_mul c _

end MeasureTheory.QuotientHaarData

namespace LieAlgebra

/-- The nilpotent orbital integral `µ_O` of the nilpotent orbit `O = Ad(G) N`: the invariant
distribution `f ↦ ∫_{G_N\G} f(g⁻¹Ng) dḡ`, integration over `O` against the invariant measure
`dḡ = ν.quot`. Nilpotence is read through `ρ` (`ρ(N)` nilpotent).
See more: clay-harmonic-analysis-trace-formula, §17.2, unnumbered.
Catalogue: nt-def-nilpotent-orbital-integral. -/
def nilpotentOrbitalIntegral {k W 𝔤 : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup W] [Module k W] [TopologicalSpace 𝔤] {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤] (ρ : 𝔤 →ₗ⁅k⁆ Module.End k W)
    (N : {X : 𝔤 // IsNilpotent (ρ X)}) (ν : QuotientHaarData G (MulAction.stabilizer G (N : 𝔤)))
    (hN : ∀ f ∈ smoothCompactSupport 𝔤, Integrable (fun q => f (q.out⁻¹ • (N : 𝔤))) ν.quot) :
    Module.Dual ℂ (smoothCompactSupport 𝔤) :=
  QuotientHaarData.orbitalDistribution (N : 𝔤) ν hN

end LieAlgebra

namespace OpenPartialHomeomorph

/-- The transport of a function `F` on `𝔤` to `G` through the chart `c : 𝔤 ⊇ U → G` (the
exponential map from a neighbourhood `U` of `0` onto a neighbourhood `c(U)` of `1`):
`F(c⁻¹(g))` for `g ∈ c(U)`, and `0` off `c(U)`. Applied to the nice functions `μ̂_i`.
See more: clay-harmonic-analysis-trace-formula, §27.7, prose.
Catalogue: nt-con-transport-of-the-nice-functions-i-to-a-neighborhood-of-1-in. -/
def transport {V G : Type*} [TopologicalSpace V] [TopologicalSpace G]
    (c : OpenPartialHomeomorph V G) (F : V → ℂ) : G → ℂ :=
  Set.indicator c.target (F ∘ c.symm)

end OpenPartialHomeomorph
