import Canon.Aarhus.SeriesPairing
import Canon.GukovManolescu.Plumbing
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.WheelsPairing.Series
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The LMO invariant of a plumbed rational homology sphere

The framed link of a plumbing tree is an iterated connected sum of Hopf links. Its wheeled
Kontsevich integral is known, and integrating it gives the invariant of the plumbed manifold in
closed form.

## Main definitions

* `Published2.PlumbingLMO.treeSeries Γ`: the series of Jacobi diagrams that is integrated.
* `Published2.PlumbingLMO.value Γ`: the value of the LMO invariant for the plumbing tree `Γ`.
-/

noncomputable section

namespace Published2.PlumbingLMO

open Jacobi

variable {s : ℕ}

/-- The series of Jacobi diagrams that is integrated for a plumbing tree `Γ` with the linking matrix
`Λ`:

`exp (½ ∑ Λ_{uv} s_{uv}) ⊔ ∏ Ω_v ^ (2 - deg v)`.

Here `s_{uv}` is the strut from the vertex `u` to the vertex `v`, and `Ω_v` is the wheels element
with its legs coloured by `v`. The wheeled Kontsevich integral of the link of the tree has the
exponents `1 - deg v`, and the surgery multiplies it by one more wheels element for every component.

See more: bar-natan-lawrence-rational-surgery-formula p.49
See more: bar-natan-lawrence-rational-surgery-formula p.38
Convention: the sources have a Hopf link and a Hopf chain, whose iterated connected sums are the links of trees; complex coefficients. -/
def treeSeries (Γ : Plumbing.Graph s) : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s)) :=
  quadraticExp (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ)) *
    (List.ofFn fun v => wheelsColour ℂ v ^ 2 * Ring.inverse (wheelsColour ℂ v) ^ Γ.degree v).prod

/-- The value of the LMO invariant, that is, of the Århus integral, of the rational homology sphere
plumbed along a tree `Γ` with the linking matrix `Λ`, the weights `a_v` and the signature `σ`:

`⟨Ω, Ω⟩⁻¹ · exp ((3 σ - ∑ a_v) θ / 48) · ∫ exp (½ ∑ Λ_{uv} s_{uv}) ⊔ ∏ Ω_v ^ (2 - deg v)`.

Here `∫` is the formal Gaussian integral over all colours, of the series `treeSeries Γ`.

See more: bar-natan-lawrence-rational-surgery-formula p.49
See more: bar-natan-lawrence-rational-surgery-formula p.38
Convention: meant for trees with invertible linking matrix, integral framings; the source's integral surgery formula for the link of the tree, whose integral is that of p. 38 for a Hopf chain; complex coefficients. -/
def value (Γ : Plumbing.Graph s) : Space.Completed ℂ :=
  Ring.inverse (Aarhus.seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) *
    Aarhus.thetaExp ((3 * (((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia : ℂ) -
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) - ∑ v, (Γ.weight v : ℂ)) / 48) *
    gaussianIntegral (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ)) (treeSeries Γ)

end Published2.PlumbingLMO

end
