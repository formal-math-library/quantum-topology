/-
The existence of charged D-triangulations of knots in the 3-sphere with the trivial character.
-/
import Canon.Lemmas.SpineCalculus.TameKnot
import Canon.Lemmas.TopManifold.Closed
import Canon.Models.SphereROrientation
import Canon.QuantumHyperbolic.StateSum.Proofs
import Canon.SpineCalculus.KashaevTriangulation.Statements

/-!
# D-triangulations of knots in the 3-sphere: proof

The 3-sphere is a closed connected oriented manifold and a tame knot is a non-empty tame link in
it, so the existence of charged D-triangulations applies to the knot and the trivial character.

## Main results

* `SpineCalculus.exists_dTriangulation_of_isTameKnot_proved`
-/

open Metric
open scoped Manifold

namespace SpineCalculus

/-- A tame knot of the 3-sphere with the trivial character has a charged D-triangulation, even
with the edges of `H` covering the knot itself.

Route: the case `W = S³`, `ρ = 1` of the existence theorem of Baseilhac and Benedetti,
`QuantumHyperbolic.exists_dTriangulation_proved`, whose route gives the lemmas for triangulation,
branching, cocycle and charge. A tame knot is a link in the sense of that theorem by
`SpineCalculus.isTameLink_of_isTameKnot`: it is ambient isotopic to a smooth knot, which has a
tubular neighbourhood. No departure beyond those recorded there. -/
theorem exists_dTriangulation_of_isTameKnot_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.AmbientIsotopic L K ∧
      Nonempty (QuantumHyperbolic.DTriangulation _ L
        (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨μ⟩ := TopManifold.ROrientation.nonempty_sphere ℤ 3
  exact ⟨K, Knot.AmbientIsotopic.refl K, QuantumHyperbolic.exists_dTriangulation_proved
    (TopManifold.isClosedManifold_sphere 3) μ (isTameLink_of_isTameKnot hK)
    (nonempty_of_isTameKnot hK) 1⟩

end SpineCalculus
