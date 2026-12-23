import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.Reduction
import Canon.Other.Proofs.Manifold.PL.Surface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Homotopy.Contractible

/-!
# Proof of the loop theorem
-/

open Set Topology
open scoped Manifold

namespace Canon

/-- The loop theorem, proved.

Route: the source quotes the theorem without proof. The proof here is the tower of Papakyriakopoulos
with double covers: a loop in the kernel becomes a singular disc in a polyhedron
(`exists_polyhedral_setting`); it is lifted up a tower of double covers
(`exists_isPLDiscIn_of_coincidences_le`), at whose top an embedded disc exists
(`exists_disc_of_walk`); on the way down transversal singular discs (`exists_isTransversalDisc`)
are made embedded by cutting and pasting (`IsTransversalDisc.exists_isPLDiscIn`). Departures:
Euler characteristics and mod 2 cocycles stand in for homology, and general position is had by
perturbing functions that are affine on the faces. -/
theorem loop_theorem_proved (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M] (F : Set M)
    (hFM : F ⊆ (𝓡∂ 3).boundary M) (hF : IsPLSurface (𝓡∂ 3) F) (x : F)
    (hker : ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x)) :
    ∃ f : (Fin 2 → ℝ) → M, IsPLEmbeddingOn (𝓡∂ 3) f (plBall 2) ∧
      f '' plBall 2 ∩ (𝓡∂ 3).boundary M = f '' plSphere 1 ∧
      ∃ γ : C(plSphere 1, F), (∀ t : plSphere 1, (γ t : M) = f t) ∧ ¬ γ.Nullhomotopic := by
  obtain ⟨κ, _, K, V, ρ, f, hK, hX, hV, hf, hfm, ⟨hrim, hne⟩, hback⟩ :=
    exists_polyhedral_setting hFM hF x hker
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential hK hX hV ρ hf hfm hrim hne
  exact hback j hj hess

end Canon
