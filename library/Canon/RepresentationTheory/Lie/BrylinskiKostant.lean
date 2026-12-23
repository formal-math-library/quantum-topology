import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.PontryaginDual

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace LieModule

variable (K L M : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The Brylinski–Kostant filtration `N_i M = ker (N^{i+1})`, `i = 0, 1, 2, …`, of a Lie module
`M` by an element `N` acting through `toEnd`; the sources take `N` principal nilpotent. It is
increasing and exhausts `M` when `N` acts nilpotently.
See more: zhu-intro-affine-grassmannians, (5.6.5)-(5.6.6), p. 84.
Catalogue: rt-con-brylinski-kostant-filtration. -/
def brylinskiKostantFiltration (N : L) (i : ℕ) : Submodule K M :=
  LinearMap.ker (toEnd K L M N ^ (i + 1))

/-- The Brylinski–Kostant filtration of the weight space `V(λ)` for a torus `H`:
`N_i V(λ) = V(λ) ∩ ker (N^{i+1})`, with `V(λ)` the `χ`-weight space of `H` (`χ = dλ`).
See more: zhu-intro-affine-grassmannians, (5.6.5)-(5.6.6), p. 84.
See more: ginzburg-perverse-loop-group, §1.11, unnumbered (p. 22).
Catalogue: rt-con-brylinski-kostant-filtration,
rt-con-filtration-weight-space-powers-principal-nilpotent. -/
def brylinskiKostantWeightFiltration (H : LieSubalgebra K L) (χ : H → K) (N : L) (i : ℕ) :
    Submodule K M :=
  (weightSpace M χ : Submodule K M) ⊓ brylinskiKostantFiltration K L M N i

variable {K L M}

/-- Membership in the Brylinski–Kostant filtration: `m ∈ N_i M ↔ N^{i+1} m = 0`.
See more: zhu-intro-affine-grassmannians, (5.6.5)-(5.6.6), p. 84.
Catalogue: rt-con-brylinski-kostant-filtration. -/
@[simp]
lemma mem_brylinskiKostantFiltration (N : L) (i : ℕ) (m : M) :
    m ∈ brylinskiKostantFiltration K L M N i ↔ (toEnd K L M N ^ (i + 1)) m = 0 :=
  LinearMap.mem_ker

/-- Membership in the weight-space filtration: `m ∈ N_i V(λ) ↔ m ∈ V(λ) ∧ m ∈ N_i V`.
See more: zhu-intro-affine-grassmannians, (5.6.5)-(5.6.6), p. 84.
See more: ginzburg-perverse-loop-group, §1.11, unnumbered (p. 22).
Catalogue: rt-con-brylinski-kostant-filtration,
rt-con-filtration-weight-space-powers-principal-nilpotent. -/
@[simp]
lemma mem_brylinskiKostantWeightFiltration (H : LieSubalgebra K L) (χ : H → K) (N : L) (i : ℕ)
    (m : M) : m ∈ brylinskiKostantWeightFiltration K L M H χ N i ↔
      m ∈ (weightSpace M χ : Submodule K M) ∧ m ∈ brylinskiKostantFiltration K L M N i :=
  Submodule.mem_inf

end LieModule

namespace FDRep

variable {k G : Type*} [Field k] [Monoid G]

/-- The graded character `Ch(γ, V) = Σ_{j ≥ 0} Tr(γ, V_j) q^{-j}` of a graded representation
`V = ⊕_{j ≥ 0} V_j`, given by its pieces `V j`, as a power series in `t = q⁻¹`.
See more: fgkv-geometric-whittaker, §6.5, prose, p. 29.
Catalogue: rt-not-graded-character. -/
def gradedCharacter (V : ℕ → FDRep k G) (γ : G) : PowerSeries k :=
  PowerSeries.mk fun j => (V j).character γ

end FDRep

namespace RootPairing.Base

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
  [DiscreteTopology M] {P : RootPairing ι ℤ M N} (b : P.Base)
  [MeasurableSpace (PontryaginDual (Multiplicative M))]
  [BorelSpace (PontryaginDual (Multiplicative M))]

open scoped Classical in
/-- The measure `dμ̃(γ) = |W|⁻¹ Π_{α > 0} |1 − e^α(γ)|² dγ` on the compact torus
`^LT^u = Hom(M, U(1))` of the dual group with weight lattice `M` and root datum `P`, where `dγ` is
the Haar probability measure: the Weyl integration measure, pushing the Haar measure of `^LG^u`
forward along class functions, so that `∫ Tr(γ, V(λ)) conj Tr(γ, V(ν)) dμ̃ = δ_{λ,ν}`.
See more: fgkv-geometric-whittaker, §6.2, formula (6.7), p. 24.
Catalogue: rt-con-measure-d-orthogonalizing-characters-irreducibles. -/
def weylIntegrationMeasure : Measure (PontryaginDual (Multiplicative M)) :=
  (Nat.card P.weylGroup : ℝ≥0∞)⁻¹ • (Measure.haarMeasure ⊤).withDensity fun t =>
    ∏ i ∈ Finset.univ.filter b.IsPos, ‖(1 : ℂ) - t (Multiplicative.ofAdd (P.root i))‖ₑ ^ 2

end RootPairing.Base
