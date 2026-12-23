/-
The modified quantum master equation over a gauge fixing.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.FeynmanData

/-!
# The modified quantum master equation of a gauge fixing

For a polarised manifold, a gauge fixing and coordinates on its residual fields the operator
`ħ² Δ + Ω₀ + Ω_pert` acts on functionals of residual and composite boundary fields.  Its
perturbative part has as coefficients integrals over the faces where subgraphs collapse at the
boundary; for the propagator of a gauge fixing they exist and give smooth forms.

## Main definitions

* `QuantisationTheory.BVBFV.SolvesModifiedQME`: a solution of the modified master equation.
-/

open scoped Manifold ContDiff
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {ι : Type}

/-- The functional `F` of the residual fields in the coordinates `c` and of the composite fields on
`∂M` **solves the modified quantum master equation** `(ħ² Δ + Ω) F = 0` of the interaction `V`,
where `Ω = Ω₀ + Ω_pert` is the boundary operator of the gauge fixing: at every list of fields the
values of `ħ² Δ F`, `Ω₀ F` and `Ω_pert F` add up to zero.

See more: cmr-perturbative-quantum-gauge p.22
See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.63
Convention: the operators of a BF-like theory with field shift one; `F` lives in the coordinates of `c`, without a reference half-density; for every gauge fixing the integrals of `Ω_pert` converge to smooth forms, so nothing is asked of them here. -/
def SolvesModifiedQME [Fintype ι] (V : Interaction n P.M ι) (c : ResidualBases gf)
    (F : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∀ l, constantCoefficient 1 2 * residualLaplacian c.gaugeData F l +
    (boundaryDeRhamOperator c.gaugeData F l +
      perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F l) = 0

end QuantisationTheory.BVBFV
