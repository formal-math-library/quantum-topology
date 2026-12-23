/-
The corners of the tetrahedra of a glued space.
-/
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# Corner points of a glued space

A point with a barycentric coordinate equal to one is a corner in every tetrahedron that it comes
from, so the points with no such coordinate avoid the vertices, and every set of vertices is
closed.

## Main definitions

* `TetrahedralGluing.IsCornerPoint`: a point is a corner.
-/

noncomputable section

open Set Topology

universe v

namespace TetrahedralGluing

/-- A point of a glued space is a corner of one of the tetrahedra it comes from if one of its
barycentric coordinates is `1`; this does not depend on the tetrahedron. -/
def IsCornerPoint {τ : Type v} (g : TetrahedralGluing τ) : g.space → Prop :=
  Quot.lift (fun x => ∃ i, (x.2 : Fin 4 → ℝ) i = 1) fun x y ⟨a, _, _, hc⟩ => propext
    ⟨fun ⟨i, hi⟩ => ⟨g.vertexMap (x.1, a) i, (hc i).trans hi⟩,
      fun ⟨j, hj⟩ => ⟨(g.vertexMap (x.1, a)).symm j, by rw [← hc, Equiv.apply_symm_apply, hj]⟩⟩

lemma isCornerPoint_of_mem {τ : Type v} {g : TetrahedralGluing τ} {p : g.space}
    (hp : p ∈ g.idealVertices) : g.IsCornerPoint p := by
  obtain ⟨⟨t, a⟩, rfl⟩ := hp
  exact ⟨a, Pi.single_eq_same (M := fun _ => ℝ) a 1⟩

lemma not_mem_idealVertices {τ : Type v} (g : TetrahedralGluing τ) {t : τ}
    {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, (x : Fin 4 → ℝ) i ≠ 1) :
    Quot.mk g.Glued ⟨t, x⟩ ∉ g.idealVertices := fun h =>
  let ⟨i, hi⟩ := isCornerPoint_of_mem h
  hx i hi

lemma isClosed_of_subset_idealVertices {τ : Type v} {g : TetrahedralGluing τ} {S : Set g.space}
    (hS : S ⊆ g.idealVertices) : IsClosed S := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
  intro t
  refine Set.Finite.isClosed ((finite_range fun i : Fin 4 =>
    (⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ : stdSimplex ℝ (Fin 4))).subset ?_)
  intro x hx
  obtain ⟨i, hi : x.1 i = 1⟩ := isCornerPoint_of_mem (hS hx)
  refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
  rcases eq_or_ne j i with rfl | hne
  · simp [hi]
  · have h2 := x.2.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi] at h2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => x.2.1 k).1 (by linarith) j
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
    simp [hne, h0]

end TetrahedralGluing

end
