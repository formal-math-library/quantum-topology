import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Triangulation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Domain
import Canon.Topology.ThreeManifold.Moise.Statements

/-!
# The triangulation theorem for three-manifolds

## Main results

* `Manifold3.exists_triangulation_proved`
-/

open Canon

universe u

namespace Manifold3

/-- Every topological 3-manifold, possibly with boundary, is triangulated by a countable, locally
finite complex of dimension at most three.

Route: not Moise's piecewise linear approximation. The manifold is a domain with smooth boundary in
its open collar extension, which is smoothed by torus-trick handle straightening
(`Manifold3.exists_smoothDomain`); the domain is triangulated by smooth complexes cut along it
which grow along an exhaustion, in the manner of Whitehead, realised in the nerve of a piecewise
affine partition of unity (`Canon.IsHalfSpaceDomain.exists_triangulation`). -/
theorem exists_triangulation_proved {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (K : Geometry.SimplicialComplex ℝ E),
      K.faces.Countable ∧ K.IsStarFinite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
        Nonempty (K.Polyhedron ≃ₜ M) := by
  obtain ⟨X, _, _, _, _, _, D, hDc, hDloc, ⟨e⟩⟩ := exists_smoothDomain hM
  obtain ⟨E, _, _, K, hcount, hstar, hcard, ⟨g⟩⟩ :=
    IsHalfSpaceDomain.exists_triangulation (D := D) ⟨hDc, hDloc⟩
  exact ⟨E, inferInstance, inferInstance, K, hcount, hstar, hcard, ⟨g.trans e⟩⟩

end Manifold3
