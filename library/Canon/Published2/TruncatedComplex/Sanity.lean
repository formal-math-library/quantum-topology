import Canon.Published2.TruncatedComplex
import Canon.Topology.Triangulation.Ideal

/-!
# Tests for simplicial complexes with truncated vertices
-/

namespace Published2.TruncatedComplex.Sanity

open AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] {S : Set (Finset ι)} {I : Set ι}

/-- One tetrahedron gives the truncated tetrahedron. -/
theorem polyhedron_tetrahedron (T : Fin 4 → Prop) :
    polyhedron {Finset.univ} {k | T k} = truncatedTetrahedron T := by
  ext x
  simp [polyhedron, truncatedTetrahedron, closedFace]

/-- Without ideal vertices nothing is cut off. -/
theorem polyhedron_empty (K : AbstractSimplicialComplex ι) :
    polyhedron K.faces ∅ = K.stdRealization :=
  Set.sep_eq_self_iff_mem_true.2 fun _ _ _ h => h.elim

variable [DecidableEq ι]

/-- An ideal vertex is cut off. -/
theorem single_notMem {v : ι} (hv : v ∈ I) : Pi.single v 1 ∉ polyhedron S I := fun h => by
  have := h.2 v hv
  norm_num at this

/-- The other vertices are kept. -/
theorem single_mem {v : ι} (hv : v ∉ I) (h : {v} ∈ S) : Pi.single v 1 ∈ polyhedron S I := by
  refine ⟨Set.mem_iUnion₂.2 ⟨{v}, h, single_mem_stdSimplex ℝ v, fun i hi => ?_⟩, fun w hw => ?_⟩
  · exact Pi.single_eq_of_ne (by simpa using hi) 1
  · obtain hwv : w ≠ v := fun h => hv (h ▸ hw)
    rw [Pi.single_eq_of_ne hwv]
    norm_num

omit [DecidableEq ι] in
/-- The faces where two different ideal vertices are cut off are disjoint. -/
theorem eq_of_truncated {x : ι → ℝ} (hx : x ∈ polyhedron S I) {v w : ι} (hv : x v = 2 / 3)
    (hw : x w = 2 / 3) : v = w := by
  by_contra h
  obtain ⟨s, -, hs, -⟩ := Set.mem_iUnion₂.1 hx.1
  have h2 : x v + x w ≤ ∑ i, x i := by
    classical
    rw [← Finset.sum_pair h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hs.1 i
  rw [hs.2, hv, hw] at h2
  norm_num at h2

/-- An edge with two ideal ends is truncated to its middle third. -/
theorem polyhedron_edge {x : Fin 2 → ℝ} :
    x ∈ polyhedron {Finset.univ} Set.univ ↔ x 0 + x 1 = 1 ∧ 1 / 3 ≤ x 0 ∧ x 0 ≤ 2 / 3 := by
  have key : x ∈ polyhedron {Finset.univ} Set.univ ↔
      ((0 ≤ x 0 ∧ 0 ≤ x 1) ∧ x 0 + x 1 = 1) ∧ x 0 ≤ 2 / 3 ∧ x 1 ≤ 2 / 3 := by
    simp [polyhedron, closedFace, stdSimplex]
  rw [key]
  constructor
  · rintro ⟨⟨-, h⟩, h0, h1⟩
    exact ⟨h, by linarith, h0⟩
  · rintro ⟨h, h0, h1⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, h⟩, h1, by linarith⟩

end Published2.TruncatedComplex.Sanity
