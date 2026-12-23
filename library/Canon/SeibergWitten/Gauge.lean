/-
Gauge transformations of Seiberg-Witten configurations in the frame model.
-/
import Canon.SeibergWitten.Monopole

/-!
# Gauge transformations

On a three-manifold `M` with a frame `e` and a nowhere vanishing vector field `u`, the group of
gauge transformations consists of the maps `γ : M → ℂ` of Sobolev class `L²_2` with values of
modulus one.  It acts on configurations by `γ · (ψ, A) = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`.

## Main definitions

* `SeibergWitten.IsGaugeTransformation he γ`: `γ` is a gauge transformation of class `L²_2`.
* `SeibergWitten.IsGaugeImage he u γ c c'`: the formula of the action, for any function `γ`.
* `SeibergWitten.GaugeCarries he u γ c c'`: `γ` is a gauge transformation, `u` is smooth and
  nowhere zero and the configuration `c'` is `γ · c`.
* `SeibergWitten.GaugeEquivalent he u c c'`: some gauge transformation carries `c` to `c'`.
* `SeibergWitten.IsIrreducible he u c`: `M` is compact, `u` is smooth and nowhere zero and only
  the constant `1` fixes `c`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The function `γ : M → ℂ` is a gauge transformation of Sobolev class `L²_2`: it is of class
`L²_2` for the frame `e` (`Manifold.MemFrameL2Sobolev`) and its values have modulus one almost
everywhere.  The metric is the one making `e` orthonormal, and the condition on the values is
asked almost everywhere, a Sobolev function being a class of functions.  On the closed manifolds
of the source these are the maps of class `L²_2` to the circle.  The manifold is not asked to be
closed: a gauge transformation is square integrable and of modulus one, so there is none when
the volume of `e` is infinite.

See more: bohn-intro-sw-3-manifolds p.27
Convention: frame model: `e` orthonormal, `L²_2` by iterated weak derivatives along `e`, modulus one almost everywhere; the source's `M` is closed, which is not asked: where the volume of `e` is infinite no function is a gauge transformation, the constants not being square integrable. -/
def IsGaugeTransformation (he : IsLocalFrameOn I E ∞ e univ) (γ : M → ℂ) : Prop :=
  MemFrameL2Sobolev he 2 γ ∧ ∀ᵐ x ∂frameVolume e, ‖γ x‖ = 1

/-- The configuration `c' = (ψ', A₀ + i a')` is given from `c = (ψ, A₀ + i a)` by the formula of
the gauge action for the function `γ`: almost everywhere `ψ' = γ⁻¹ ψ`, for the complex structure
of the direction of `u`, and `a' (e i) = a (e i) + 2 Im (γ⁻¹ (e i γ))` with `e i γ` a weak
derivative of `γ` along `e i`.  Nothing is asked of `γ` and `u` here; the relation of the gauge
action is `SeibergWitten.GaugeCarries`. -/
def IsGaugeImage (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (γ : M → ℂ) (c c' : Configuration he) : Prop :=
  ∃ dγ : Fin 3 → M → ℂ, (∀ i, IsWeakFrameDeriv he i γ (dγ i)) ∧
    ∀ᵐ x ∂frameVolume e,
      (c'.1 x).1.1 = spinorSMul (direction he u x) (γ x)⁻¹ (c.1 x).1.1 ∧
        ∀ i, (c'.1 x).1.2 i = (c.1 x).1.2 i + 2 * ((γ x)⁻¹ * dγ i x).im

/-- The gauge transformation `γ` carries the configuration `c = (ψ, A₀ + i a)` to the
configuration `c' = (ψ', A₀ + i a')`: `γ` is a gauge transformation of class `L²_2`, the field
`u` of the spin-c structure is smooth and nowhere zero, and almost everywhere `ψ' = γ⁻¹ ψ`, for
the complex structure of the direction of `u`, and `i a' = i a + 2 γ⁻¹ dγ`, that is
`a' (e i) = a (e i) + 2 Im (γ⁻¹ (e i γ))` with `e i γ` a weak derivative of `γ` along `e i`
(`γ⁻¹ dγ` is purely imaginary, `γ` being of modulus one).  This is the relation `c' = γ · c` for
the action of the gauge group on configurations, in the Sobolev classes of the source's
moduli space.  The manifold is not asked to be closed; where the volume of `e` is infinite
there is no gauge transformation and nothing is carried.

See more: bohn-intro-sw-3-manifolds p.17
Convention: frame model: the action as its graph `c' = γ · c`, almost everywhere, in the source's Sobolev completions (p.27): `γ` of class `L²_2`, configurations `L²_1`; `i` acts on spinors by right multiplication by `-u/|u|`; `M` need not be closed; if `u` is not smooth or has a zero nothing is carried. -/
def GaugeCarries (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (γ : M → ℂ) (c c' : Configuration he) : Prop :=
  IsGaugeTransformation he γ ∧
    (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
    IsGaugeImage he u γ c c'

/-- Two configurations are gauge equivalent: some gauge transformation of class `L²_2` carries
the first to the second. -/
def GaugeEquivalent (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c c' : Configuration he) : Prop :=
  ∃ γ : M → ℂ, GaugeCarries he u γ c c'

/-- The configuration `c` is irreducible: the manifold is compact, the field `u` of the spin-c
structure is smooth and nowhere zero, and the stabiliser of `c` in the group of gauge
transformations is trivial, that is every gauge transformation of class `L²_2` which carries `c`
to itself is equal to `1` almost everywhere.  The source's manifolds are closed and its fields
smooth and nowhere zero; all this is asked because on a manifold of infinite volume, and for a
field which is not smooth or has a zero, no gauge transformation carries anything and the
condition on the stabiliser would hold for every configuration.

See more: bohn-intro-sw-3-manifolds p.18
Convention: frame model: `u` the field of the spin-c structure, configurations of class `L²_1`, gauge transformations of class `L²_2`, the identity the class of the constant `1`; `M` compact and `u` smooth and nowhere zero are asked, as in the source: otherwise no configuration is irreducible. -/
def IsIrreducible (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) : Prop :=
  CompactSpace M ∧
    (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
    ∀ γ : M → ℂ, GaugeCarries he u γ c c → ∀ᵐ x ∂frameVolume e, γ x = 1

end SeibergWitten
