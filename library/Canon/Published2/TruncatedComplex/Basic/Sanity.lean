/-
Tests of truncated simplicial complexes.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.TruncatedComplex
import Canon.Published2.TruncatedComplex.Basic
import Canon.Topology.Triangulation.Ideal

/-!
# Tests of truncated simplicial complexes

For a single tetrahedron the truncated complex is the library's truncated tetrahedron.  The face
left by a cut is a copy of the link of the vertex that was cut off.
-/

namespace Published2.TruncatedComplex.BasicSanity

open Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {I : Set V}

/-- Link. A tetrahedron truncated at some of its corners is the library's truncated tetrahedron, and
the truncation faces are its truncation triangles. -/
theorem mem_truncation_tetrahedron_iff (T : Fin 4 → Prop) (x : Fin 4 →₀ ℝ) :
    x ∈ truncation ⊤ {k | T k} ↔ (x : Fin 4 → ℝ) ∈ truncatedTetrahedron T := by
  refine and_congr_left fun _ => ?_
  rw [mem_space_onFinsupp_iff_support, coordSum_eq_sum (s := Finset.univ) (by simp)]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  change x.support.Nonempty
  rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
  rintro rfl
  simpa using h.2

/-- Link. If there are finitely many vertices, the truncated complex is the space of the partially
ideal triangulation with the same simplices and the same ideal vertices. -/
theorem mem_truncation_iff_mem_polyhedron [Fintype V] (x : V →₀ ℝ) :
    x ∈ truncation K I ↔ (x : V → ℝ) ∈ polyhedron K.faces I := by
  refine and_congr_left fun _ => ?_
  rw [mem_space_onFinsupp_iff_support, coordSum_eq_sum (s := Finset.univ) (by simp),
    Set.mem_iUnion₂]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨_, h2, ⟨h0, h1⟩, fun v hv => Finsupp.notMem_support_iff.1 hv⟩
  · rintro ⟨s, hs, ⟨h0, h1⟩, h2⟩
    refine ⟨h0, h1, (K.isRelLowerSet_faces hs).2 (fun v hv => ?_) ?_⟩
    · exact not_imp_comm.1 (h2 v) (Finsupp.mem_support_iff.1 hv)
    · rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at h1

/-- Property. Where nothing is cut off the polyhedron is unchanged. -/
theorem truncation_empty : truncation K ∅ = K.realization.space ∧ truncationFaces K ∅ = ∅ := by
  simp [truncation, truncationFaces]

/-- Property. The truncation faces belong to the truncated polyhedron. -/
theorem truncationFaces_subset : truncationFaces K I ⊆ truncation K I := by
  rintro x ⟨hx, v, -, hv⟩
  refine ⟨hx, fun w _ => ?_⟩
  obtain rfl | hne := eq_or_ne w v
  · exact hv.le
  · rw [mem_space_onFinsupp_iff_support] at hx
    have h1 : x v + x w ≤ coordSum V x := by
      rw [coordSum_eq_sum (s := x.support ∪ {v, w}) fun i hi => by simp_all,
        ← Finset.sum_pair hne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun i _ _ => hx.1 i
    rw [hx.2.1] at h1
    linarith

/-- Property. The truncation face at a vertex `v` is a copy of the link of `v`, scaled by one
third. -/
theorem mem_truncationFaces_singleton_iff (v : V) (x : V →₀ ℝ) :
    x ∈ truncationFaces K {v} ↔ ∃ y ∈ (K.link {v}).realization.space,
      x = Finsupp.single v (2 / 3) + (1 / 3 : ℝ) • y := by
  simp only [truncationFaces, mem_space_onFinsupp_iff_support, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨⟨h0, h1, hK⟩, hv⟩
    have hx : Finsupp.single v (2 / 3) + x.erase v = x := by rw [← hv, Finsupp.single_add_erase]
    have hs : coordSum V (x.erase v) = 1 / 3 := by
      have := congrArg (coordSum V) hx
      rw [map_add, coordSum_single, h1] at this
      linarith
    have hy : ((3 : ℝ) • x.erase v).support = x.support.erase v := by
      rw [Finsupp.support_smul_eq three_ne_zero, Finsupp.support_erase]
    have hvx : v ∈ x.support := Finsupp.mem_support_iff.2 (by rw [hv]; norm_num)
    refine ⟨(3 : ℝ) • x.erase v, ⟨fun i => ?_, by rw [map_smul, hs]; norm_num, ?_⟩, ?_⟩
    · rw [Finsupp.smul_apply, Finsupp.erase_apply]
      split_ifs
      · simp
      · exact mul_nonneg three_pos.le (h0 i)
    · rw [hy]
      refine ⟨?_, by simp, ?_⟩
      · rw [← Finsupp.support_erase, Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
        intro h
        rw [h, map_zero] at hs
        norm_num at hs
      · rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvx]
    · rw [smul_smul, one_div_mul_cancel three_ne_zero, one_smul, hx]
  · rintro ⟨y, ⟨h0, h1, -, hd, hK⟩, rfl⟩
    have hyv : y v = 0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_singleton_right.1 hd)
    refine ⟨⟨fun i => ?_, ?_, ?_⟩, by simp [hyv]⟩
    · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
      have := h0 i
      split_ifs <;> simp <;> positivity
    · rw [map_add, coordSum_single, map_smul, h1]
      norm_num
    · convert hK using 1
      ext i
      by_cases hi : i = v
      · simp [hi, hyv]
      · simp [hi]

/-- Non-example. An ideal vertex is cut off. -/
theorem single_notMem_truncation {v : V} (hv : v ∈ I) :
    Finsupp.single v (1 : ℝ) ∉ truncation K I := fun h => by
  have := h.2 v hv
  rw [Finsupp.single_eq_same] at this
  norm_num at this

end Published2.TruncatedComplex.BasicSanity
