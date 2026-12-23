import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSphere
import Canon.Other.Proofs.Manifold.PL.Basic
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Proof of the sphere theorem
-/

open Set Topology Geometry
open scoped Manifold Topology.Homotopy

namespace Canon

open SphereTheorem in
/-- The sphere theorem, proved.

Route: the source quotes the theorem without proof. The proof here is one with cuts and the loop
theorem, in the manner of the theorem on ends of groups: an essential square in the universal
covering over a polyhedron gives a cut with two large sides
(`IsCoveredPolyhedron.exists_isLargeCut`), one nested with its translates
(`IsCoveredPolyhedron.exists_nested_isLargeCut`) gives a closed surface with a separating lift
(`IsCoveredPolyhedron.exists_isSeparatingSurface`), which is compressed by the loop theorem until it
is injective on fundamental groups (`IsSeparatingSurface.exists_injective`); orientability then
makes it a sphere, which is essential as both sides of its lift are large. Departures: no towers and
no general position for spheres; second homotopy classes are killed by cocycles on a triangulation
in place of the Hurewicz theorem. -/
theorem sphere_theorem_proved (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M]
    (hM : IsOrientableManifold 3 M) (hπ : ∃ x : M, Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ f : (Fin 3 → ℝ) → M, IsPLEmbeddingOn (𝓡∂ 3) f (plSphere 2) ∧
      ∃ g : C(plSphere 2, M), (∀ t : plSphere 2, g t = f t) ∧ ¬ g.Nullhomotopic := by
  classical
  obtain ⟨X, _, _, p, E, _, _, _, K, ρ, P, S, h, j, hp, hS, hj⟩ :=
    exists_separatingSphere hM hπ
  obtain ⟨hf, g, hg, hinj, hrange⟩ := hS.exists_embedded_sphere hj
  exact ⟨ρ ∘ j, hf, g, hg, hS.not_nullhomotopic hp hinj hrange⟩

end Canon
