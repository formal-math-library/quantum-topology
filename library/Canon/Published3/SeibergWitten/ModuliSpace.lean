/-
The Seiberg-Witten moduli space of a three-manifold, closed or with ends.
-/
import Canon.Manifold.FrameSobolev
import Canon.SeibergWitten.MonopoleGaugeEquivalent

/-!
# The Seiberg-Witten moduli space of a three-manifold

Let `M` be a three-manifold with a global frame `e`, orthonormal for the metric, and with the spin-c
structure of a smooth vector field `u` without zeros.  A smooth configuration is a pair of a spinor
and a gauge field.  When `M` is closed the moduli space is the set of all monopoles up to gauge.
When `M` has ends one takes the monopoles that have the limits of a given configuration there.

## Main definitions

* `Published3.Monopole.IsAsymptoticMonopole he u η R c`: the configuration `c` is a monopole and
  has the limits of `R`.
* `Published3.Monopole.SmoothGaugeEquivalent he u c c'`: a smooth gauge transformation carries `c`
  to `c'`.
* `Published3.Monopole.ModuliSpace he u η R`: the moduli space.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold SeibergWitten

namespace Published3.Monopole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Two smooth configurations `c = (ψ, A)` and `c' = (ψ', A')` are **gauge equivalent**: for some
smooth map `γ` from `M` to the complex numbers of modulus one, `ψ' = γ⁻¹ ψ` and `A' = A + 2 γ⁻¹ dγ`.

See more: bohn-intro-sw-3-manifolds p.17
Convention: frame model: `e` is orthonormal, the spin-c structure is that of the field `u`, smooth and without zeros (nothing is claimed for other `u`), and `A = A₀ + i a` with the three components of the one-form `a` in `e`; `M` need not be closed. -/
def SmoothGaugeEquivalent (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c c' : SmoothConfiguration I M) : Prop :=
  ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
    ∀ x, (c' x).1 = spinorSMul (direction he u x) (γ x)⁻¹ (c x).1 ∧
      ∀ i, (c' x).2 i = (c x).2 i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im

/-- The smooth configuration `c` is an **`η`-monopole with the limits of the configuration `R`** on
the ends of `M`: it solves the Seiberg-Witten equations perturbed by `i η`, and its difference from
`R` is of Sobolev class `L²₁`.

See more: bohn-intro-sw-3-manifolds p.66
Convention: frame model, as for `SmoothGaugeEquivalent`, with `u` smooth and without zeros; the source's `M` is closed, where the condition on the limits holds for every `R`; on a manifold with ends the limits are prescribed by `R`. -/
structure IsAsymptoticMonopole [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (R c : SmoothConfiguration I M) : Prop where
  seibergWittenAt_eq_zero (x : M) :
    seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0
  memFrameL2Sobolev_sub : MemFrameL2Sobolev he 1 fun x => c x - R x

/-- The **Seiberg-Witten moduli space** `M_η(σ)` of the three-manifold `M` with the spin-c structure
`σ` of the vector field `u`: the set of gauge equivalence classes of `η`-monopoles.  When `M` has
ends, only the monopoles are taken whose limits there are those of the configuration `R`.

See more: bohn-intro-sw-3-manifolds p.66
Convention: frame model, as for `SmoothGaugeEquivalent`, with `u` smooth and without zeros; smooth monopoles and smooth gauge transformations; the source's `M` is closed, where the moduli space does not depend on `R`; on a manifold with ends the limits are prescribed by `R`. -/
def ModuliSpace [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (R : SmoothConfiguration I M) : Type _ :=
  Quot fun c c' : {c : SmoothConfiguration I M // IsAsymptoticMonopole he u η R c} =>
    SmoothGaugeEquivalent he u c c'

end Published3.Monopole
