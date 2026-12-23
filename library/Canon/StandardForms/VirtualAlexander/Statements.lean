/-
The standard form of the invariance of the generalised Alexander polynomial.
-/
import Canon.StandardForms.VirtualAlexander

/-!
# The generalised Alexander polynomial of virtual links: statement

* `StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_standard`: invariance up to
  powers of `st`, independence of the numbering, and the comparison with the crossing relations.
-/

namespace StandardForms.VirtualAlexander

open Virtual Virtual.OrientedDiagram

/-- **Invariance of the generalised Alexander polynomial of virtual links.**  Write
`Δ_D = det (M_D - P_D)` at the variables `s`, `t` of `ℤ[s, s⁻¹, t, t⁻¹]`, zero when some component
meets no classical crossing.

1. Diagrams of one oriented virtual link have `Δ`s that differ by a factor `(st)ᵏ`, `k` an integer.
2. When every component meets a classical crossing, the determinant of `M_D - P_D` formed from any
   numbering of the crossings is one and the same, namely `Δ_D`.
3. `Δ_D = (-1)^{n₊} (st)^{n₋} G_D(s⁻¹, t⁻¹)` for every numbering.

Catalogue: qt-thm-w-std-invariance-of-the-generalised-alexander-polynomi

See more: boden-chrisman-virtual-concordance-generalized p.5 -/
theorem generalizedAlexanderPolynomial_standard :
    (∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ,
      Y.generalizedAlexanderPolynomial sUnit tUnit =
        (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
          X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    (∀ (X : OrientedDiagram) (n : ℕ) (ν : Numbering X n),
      X.numCrossingFreeComponents = 0 →
        (crossingBlocks X ν sUnit tUnit - successorMatrix X ν).det =
          X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    ∀ (X : OrientedDiagram) (n : ℕ) (ν : Numbering X n),
      X.generalizedAlexanderPolynomial sUnit tUnit =
        (-1) ^ numPositive X *
          (((sUnit * tUnit) ^ numNegative X : AlexanderRingˣ) : AlexanderRing) *
            relationDeterminant X ν
              !![(↑tUnit⁻¹ : AlexanderRing), 1 - ↑sUnit⁻¹ * ↑tUnit⁻¹; 0, ↑sUnit⁻¹] := by
  sorry

end StandardForms.VirtualAlexander
