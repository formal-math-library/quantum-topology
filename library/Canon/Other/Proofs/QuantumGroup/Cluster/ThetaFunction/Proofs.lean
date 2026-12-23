import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Assembly
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BraceletIsTheta
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Embedding
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMap
import Canon.Other.Proofs.Algebra.FractionDivisionRing
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface
import Canon.Other.Proofs.QuantumGroup.Cluster.ThetaFunction
import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra
import Canon.Other.Proofs.Skein.Marked.LocalizedBracelets

/-!
# Bracelets and theta functions: proof

The localised skein algebra of an unpunctured surface embeds in the quantum upper cluster algebra
of each triangulation, and there the bracelets of laminations are theta functions. Every exponent
is that of a lamination with integer weights on boundary arcs, so these are all theta functions.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

open IdealTriangulation

/-- Proof of `localizedBracelets_eq_thetaFunctions`.

Route: Mandel and Qin take the embedding from Muller; here it is `exists_localized_embedding`, from
traces. From Gross, Hacking, Keel and Kontsevich and from Davison and Mandel they take the mutation
invariance of the scattering diagram and theta functions at cluster chambers; here these are
`QuantumSeed.IsMutationAt.weylCoeff_transported_leftFactor` and
`QuantumSeed.IsPointedExpansion.isThetaFunction_of_tropicalSteps`. That chambers of triangulations
are dense, which they quote from Yurikusa, is
`IdealTriangulation.exists_tropicalSteps_smul_add_one_nonneg`. Departure: no broken lines and no
reduction to annuli; the bracelet of every lamination meets a support criterion in all
triangulations, by the signings of state sums (`isThetaFunction_quantumBracelet`). That laminations
give all exponents, which they quote from shear coordinates, is
`exists_lamination_sum_colourExponent_eq`. -/
theorem localizedBracelets_eq_thetaFunctions_proved (S : MarkedSurface) (hb : S.BoundaryMarked)
    (hp : S.IsPuncturedBordered) (T : IdealTriangulation S) :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℤ[T;T⁻¹] D)
      (ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D)
      (Q : QuantumSeed halfVariable D T.gluing.interiorEdges),
      IsFractionDivisionRing ι ∧ T.IsTriangulationSeed ι Q) ∧
    ∀ {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
      (ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D), IsFractionDivisionRing ι →
      ∀ Q : QuantumSeed halfVariable D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q →
      (∀ m, ∃ θ, Q.IsThetaFunction m θ) ∧
      ∃ e : LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D,
        Function.Injective e ∧
        e.comp (MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable) = ι ∧
        e.range ≤ Q.quantumUpperClusterAlgebra ∧
        e '' localizedBracelets S hb hp.2 = {θ | ∃ m, Q.IsThetaFunction m θ} := by
  refine ⟨exists_fractionDivisionRing_seed hb T halfVariable, fun ι hι Q hQ => ?_⟩
  obtain ⟨B⟩ := exists_shiftBoxes hb
  obtain ⟨e, he, hcomp, hle⟩ := exists_localized_embedding hb hι hQ
  obtain ⟨hθ, himg⟩ := image_localizedBracelets_eq_thetaFunctions hb he hcomp hQ
    (fun X c hc => X.isThetaFunction_quantumBracelet hb hι hQ hc)
    (exists_lamination_sum_colourExponent_eq hb B T)
  exact ⟨hθ, e, he, hcomp, hle, himg⟩

end Canon.MarkedSurface

end
