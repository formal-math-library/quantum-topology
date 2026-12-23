import Canon.VolumeConjecture.Kashaev.Statements
import Canon.Bridge.Proofs.JSJ.Complement
import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Bridge.Proofs.KnotPolynomial.KashaevGrowth
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# Kashaev's conjecture implies the volume conjecture: proof

A knot of the 3-sphere that is hyperbolic or a sum of hyperbolic knots is carried to period one,
where the values at roots of unity multiply and a torus decomposition of the complement is known;
all geometric decompositions of the complement have one volume.
-/

open scoped Manifold
open Filter

namespace VolumeConjecture

-- the charts of space are those of the statement
attribute [local instance 2000] chartedSpaceSelf

/-- Kashaev's conjecture implies the volume conjecture for hyperbolic knots and their connected
sums.

Route: as in the source, which rests on three cited facts. Kashaev's invariant is the value of the
coloured Jones polynomial at the root of unity
(`Canon.Kashaev.kashaevInvariant_eq_reducedColoredJonesValue`, carried over by
`Kashaev.ofLink_eq_kashaevInvariant`); these values multiply under connected sum
(`Canon.Knot.IsConnectedSum.reducedColoredJonesValue_mul`); the simplicial volume is additive.
Departure: the last fact is not quoted but proved from a torus decomposition of the complement of a
sum built by hand (`Canon.Knot.IsConnectedSumList.hasJSJVolume`), all decompositions having one
volume (`Manifold3.jsjVolume_eq_of_hasJSJVolume`). -/
theorem volumeConjecture_of_kashaev_proved
    (hKashaev : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsHyperbolic →
      ∃ L : ℝ,
        Filter.Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N)
          Filter.atTop (nhds L) ∧
        ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) =
          ((2 * Real.pi * L : ℝ) : EReal))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic ∨
      ∃ (Ks : List (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ks, P.toSphere.IsHyperbolic) ∧ Knot.IsIteratedConnectedSum Ks K₀ ∧
          K₀.toSphere.IsotopicB K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      ∃ L : ℝ,
        Filter.Tendsto
          (fun N : ℕ =>
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ / N)
          Filter.atTop (nhds L) ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) := by
  obtain ⟨v, hv, h₀, hlim⟩ := Knot.Link.exists_hasJSJVolume_and_tendsto_of_kashaev hKashaev K hK
  refine ⟨h₀, v / (2 * Real.pi), hlim, ?_⟩
  have := K.pathConnectedSpace_complement_knot
  have hvol : Manifold3.jsjVolume ↥K.complement = ENNReal.ofReal v :=
    Manifold3.jsjVolume_eq_of_hasJSJVolume hv K.isTopologicalManifold_complement
      K.boundary_complement_eq_empty Knot.Link.isOrientableManifold_complement
      K.isOrientableManifold3_complement
  rw [hvol, EReal.coe_ennreal_ofReal, max_eq_left hv.nonneg, mul_div_cancel₀ v (by positivity)]

end VolumeConjecture
