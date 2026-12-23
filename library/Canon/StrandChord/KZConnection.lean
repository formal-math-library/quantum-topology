/-
The Knizhnik–Zamolodchikov connection form with values in chord diagrams on three strands.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.StrandChord.Completion

/-!
# The Knizhnik–Zamolodchikov connection form

The form `ω = A ω₀ + B ω₁` on the complex plane without the points `0` and `1`, where
`ω₀ = dz / z`, `ω₁ = dz / (z - 1)` and `A`, `B` are the two diagrams with one chord on three
strands, joining the first two strands and the last two strands, each divided by `2 π i`.  Its
values lie in the completed algebra of chord diagrams on three strands.
-/

namespace StrandChord

open CompletedChordAlgebra

/-- The Knizhnik–Zamolodchikov connection form `ω(z) = A ω₀(z) + B ω₁(z)`, a form of degree one
on the complex plane without `0` and `1` with values in the completed algebra of chord diagrams
on three strands.  Here `ω₀(z) = dz / z` and `ω₁(z) = d(1 - z) / (1 - z) = dz / (z - 1)`, and
`A = a / (2 π i)`, `B = b / (2 π i)` for the diagrams `a` and `b` with one chord, `a` joining the
first two strands and `b` the last two.  The form is given by its value at a point `z` on a
tangent vector `v`, a complex number, which is `(v / z) A + (v / (z - 1)) B`.

See more: cdm-vassiliev-book p.284
See more: cdm-vassiliev-book p.285
See more: cdm-vassiliev-book p.284
Convention: the strands are numbered 0, 1, 2; a form of degree one with values in the algebra is the map sending a point and a tangent vector, both complex numbers, to its value, linear over the complex numbers in the vector; at the points 0 and 1, outside the domain of the form, the inverse of zero is zero. -/
noncomputable def kzConnectionForm (z : ℂ) : ℂ →ₗ[ℂ] CompletedChordAlgebra ℂ (Fin 3) :=
  (z⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).smulRight
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (Diagram.chord (0 : Fin 3) 1)) +
    ((z - 1)⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).smulRight
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (Diagram.chord (1 : Fin 3) 2))

end StrandChord
