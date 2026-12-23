import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A bicollared sphere in the 3-sphere bounds a ball off a given connected set
-/

open Metric Set

namespace Port

/-- The Schoenflies theorem in the form used for knots.  Let `S` be a subset of the 3-sphere that
is homeomorphic to the unit 2-sphere and two-sided, that is bicollared, and let `K` be a nonempty
connected set disjoint from `S`.  Then an embedding of the closed unit 3-ball into the 3-sphere
carries the boundary sphere onto `S` and has image disjoint from `K`.

Catalogue: qt-thm-w-port-exists-ball-disjoint -/
theorem exists_ball_boundary_eq_and_disjoint
    (S K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hS₂ : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(S, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).IsTwoSided)
    (hK : IsConnected K) (hd : Disjoint S K) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding f ∧ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = S ∧
        Disjoint (range f) K :=
  sorry

end Port
