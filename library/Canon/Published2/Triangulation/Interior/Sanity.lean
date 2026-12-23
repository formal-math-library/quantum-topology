/-
Tests for the interior of a space that is glued from truncated tetrahedra.
-/
import Canon.Published2.Triangulation.Interior
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# The interior of a space glued from truncated tetrahedra: tests

The collapse fixes the points far from the truncated corners, moves those near a corner on the ray
from this corner, and shrinks a truncation triangle to its ideal vertex. It is surjective, and the
homeomorphism of the interior is its inverse. The interior of a compact 3-manifold with an ideal
triangulation is the glued complex without its vertices.
-/

namespace Published2.TriangulationInteriorTests

open Set Topology Triangulation
open scoped Manifold

variable (G : TruncatedTetrahedralGluing)

/-- The collapse fixes the points far from the truncated corners. -/
theorem collapse_of_le (p : G.Pieces) (h : ∀ k, G.truncated p.1 k → p.2.1 k ≤ 1 / 2) :
    collapse G (GluedSpace.mk G p) = Quot.mk _ ⟨p.1, p.2.1, p.2.2.1⟩ :=
  congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext
    (radial_of_le (fun _ => stretchFactor_of_le) h))))

/-- The collapse moves the points near a truncated corner on the ray from this corner. -/
theorem exists_collapse_of_ge (p : G.Pieces) {k : Fin 4} (hk : G.truncated p.1 k)
    (h : 1 / 2 ≤ p.2.1 k) : ∃ y : stdSimplex ℝ (Fin 4),
      collapse G (GluedSpace.mk G p) = Quot.mk _ ⟨p.1, y⟩ ∧ y.1 k = 3 * p.2.1 k - 1 ∧
        ∀ i, i ≠ k → y.1 i * (1 - p.2.1 k) = p.2.1 i * (1 - y.1 k) := by
  have h1 := p.2.2.2 k hk
  have h2 : 1 - p.2.1 k ≠ 0 := by linarith
  have hr := radial_of_ge (fun _ => stretchFactor_of_le) p.2.2.1 hk h
  refine ⟨_, rfl, (hr k).trans ?_, fun i hi => ?_⟩
  · rw [if_pos rfl, stretchFactor_of_ge h]
    field_simp
    ring
  · change radial stretchFactor _ _ i * _ = _ * (1 - radial stretchFactor _ _ k)
    rw [hr i, hr k, if_pos rfl, if_neg hi, stretchFactor_of_ge h]
    field_simp
    ring

/-- The collapse shrinks a truncation triangle to its ideal vertex. -/
theorem collapse_eq_vertex (p : G.Pieces) {k : Fin 4} (hk : G.truncated p.1 k)
    (h : p.2.1 k = 2 / 3) :
    collapse G (GluedSpace.mk G p) = G.toTetrahedralGluing.vertex p.1 k := by
  refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_))))
  refine (radial_of_ge (fun _ => stretchFactor_of_le) p.2.2.1 hk (by rw [h]; norm_num) j).trans ?_
  rw [h, stretchFactor_of_ge (by norm_num)]
  change _ = (Pi.single k 1 : Fin 4 → ℝ) j
  rw [Pi.single_apply]
  norm_num

/-- No other points go to ideal vertices. -/
theorem isIdealVertex_collapse_iff (x : GluedSpace G) :
    IsIdealVertex G (collapse G x) ↔ x ∈ truncationTriangles G :=
  isIdealVertex_stretch_iff x

/-- The collapse is the inverse of the homeomorphism. -/
theorem collapse_interiorHomeomorph (x : {x : G.toTetrahedralGluing.space // ¬IsIdealVertex G x}) :
    collapse G (interiorHomeomorph G x) = x :=
  congrArg Subtype.val ((interiorHomeomorph G).symm_apply_apply x)

/-- The interior of a compact 3-manifold with an ideal triangulation is the glued complex without
its vertices. -/
theorem nonempty_homeomorph_interior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : PartiallyIdealTriangulation M)
    (h : ∀ t k, T.gluing.truncated t k) :
    Nonempty (↥T.gluing.toTetrahedralGluing.idealVerticesᶜ ≃ₜ (𝓡∂ 3).interior M) := by
  have h1 : T.gluing.toTetrahedralGluing.idealVerticesᶜ = {x | ¬IsIdealVertex T.gluing x} :=
    Set.ext fun v => not_congr
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, h _ _, e⟩, fun ⟨t, a, _, e⟩ => ⟨(t, a), e⟩⟩
  have h2 (x : GluedSpace T.gluing) :
      x ∉ truncationTriangles T.gluing ↔ gluedHomeo T x ∈ (𝓡∂ 3).interior M := by
    have h3 : gluedHomeo T '' truncationTriangles T.gluing = (𝓡∂ 3).boundary M := by
      rw [← T.image_truncationTriangles, truncationTriangles, ← image_comp]
      rfl
    rw [← ModelWithCorners.compl_boundary, ← h3, mem_compl_iff,
      (gluedHomeo T).injective.mem_set_image]
  exact ⟨(Homeomorph.setCongr h1).trans ((interiorHomeomorph T.gluing).trans
    ((gluedHomeo T).subtype h2))⟩

end Published2.TriangulationInteriorTests
