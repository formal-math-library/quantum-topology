import Canon.Topology.Knot.Polynomial.JonesSlope.Linear
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

open scoped LaurentPolynomial Manifold

namespace ColoredJones

noncomputable def kauffmanToHalfV (J : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun m : ℤ => -2 * m) J.coeff (fun a _ b _ h => by dsimp only at h; omega))

end ColoredJones

noncomputable def FramedLink.linearDegreeSlopes (K : FramedLink (ℝ × ℝ × ℝ)) [Unique K.ι]
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
      euclideanChart ∈ SkeinCube.orientedCharts o})
    (h0 : ∀ k, K.IsFramingNumber k 0) : Set ℝ :=
  ColoredJones.linearDegreeSlopes fun n =>
    ColoredJones.kauffmanToHalfV (K.coloredJonesUniform o ⟨fun _ => 0, h0⟩ n)
