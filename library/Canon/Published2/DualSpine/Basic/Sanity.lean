/-
Tests for the butterfly of a tetrahedron and for the dual spine of a gluing of tetrahedra.
-/
import Canon.Lemmas.Links2.DualSpine.Centre
import Canon.Published2.DualSpine.Basic
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Tests for the dual spine

The butterfly agrees with the one by which the library states the 2–3 move on spines, and in
barycentric coordinates it consists of the points whose largest coordinate is attained twice.  The
dual spine of a gluing meets each tetrahedron in its butterfly; it is closed, misses the vertices of
the triangulation, and has a vertex of its own at the centre of each tetrahedron.
-/

namespace Published2.DualSpine.BasicSanity

open Finset

section Butterfly

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Link. In the space `ℝ³` the butterfly is the one by which the library states the 2–3 move on
special spines. -/
theorem butterfly_eq_library (v : Fin 4 → Fin 3 → ℝ) :
    butterfly v = Geometry.SimplicialComplex.butterfly v := by
  rw [butterfly_eq_iUnion, Geometry.SimplicialComplex.butterfly]
  refine Set.iUnion_congr fun i => Set.iUnion_congr fun j => Set.iUnion_congr fun k =>
    Set.iUnion_congr_Prop Iff.rfl fun h => ?_
  have h2 : ({i, j} : Finset (Fin 4)).card = 2 := card_pair h.1
  have h3 : ({i, j, k} : Finset (Fin 4)).card = 3 :=
    card_eq_three.2 ⟨i, j, k, h.1, h.2.1, h.2.2, rfl⟩
  rw [centroid_eq v univ_nonempty, centroid_eq v (insert_nonempty _ _),
    centroid_eq v (insert_nonempty _ _), h2, h3, sum_pair h.1, sum_insert (by simp [h.1, h.2.1]),
    sum_pair h.2.2, Fin.sum_univ_four, card_univ, Fintype.card_fin]
  norm_num [add_assoc]

/-- Property. In barycentric coordinates the butterfly consists of the points of the tetrahedron
whose largest coordinate is attained at two different vertices. -/
theorem mem_butterfly_coordinates (x : Fin 4 → ℝ) :
    x ∈ butterfly (fun i => (Pi.single i 1 : Fin 4 → ℝ)) ↔
      x ∈ stdSimplex ℝ (Fin 4) ∧ ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i :=
  mem_butterfly_single_iff x

/-- Property. An affine map carries the butterfly of a tetrahedron onto that of the image. -/
theorem affine_image_butterfly (f : E →ᵃ[ℝ] F) (v : Fin 4 → E) :
    f '' butterfly v = butterfly (f ∘ v) :=
  image_butterfly f v

/-- Example. The midpoint of an edge lies on the butterfly. -/
theorem midpoint_mem_butterfly (v : Fin 4 → E) {i j : Fin 4} (h : i ≠ j) :
    midpoint ℝ (v i) (v j) ∈ butterfly v := by
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by decide +revert
  rw [butterfly_eq_iUnion]
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨i, j, k, ⟨h, hik, hjk⟩, subset_convexHull ℝ _ (Or.inr (Or.inr ?_))⟩
  rw [Set.mem_singleton_iff, centroid_eq v (insert_nonempty _ _), sum_pair h, card_pair h,
    midpoint_eq_smul_add, invOf_eq_inv]
  norm_num

/-- Non-example. The point of an edge one third of the way from a vertex does not lie on it. -/
theorem third_notMem_butterfly :
    ![2 / 3, 1 / 3, 0, 0] ∉ butterfly fun i => (Pi.single i 1 : Fin 4 → ℝ) := by
  rw [mem_butterfly_single_iff]
  rintro ⟨-, i, j, hij, he, hmax⟩
  have h0 := hmax 0
  fin_cases i <;> fin_cases j <;> simp at hij he h0 <;> linarith

end Butterfly

section DualSpine

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- Property. The dual spine meets every tetrahedron of the triangulation in its butterfly and in
nothing else. -/
theorem mem_dualSpine_iff_mem_butterfly (t : τ) (x : stdSimplex ℝ (Fin 4)) :
    Quot.mk g.Glued ⟨t, x⟩ ∈ dualSpine g ↔
      (x : Fin 4 → ℝ) ∈ butterfly fun i => (Pi.single i 1 : Fin 4 → ℝ) :=
  (mk_mem_dualSpine_iff g t x).trans ⟨fun h => (mem_butterfly_single_iff _).2 ⟨x.2, h⟩,
    fun h => ((mem_butterfly_single_iff _).1 h).2⟩

/-- Property. The dual spine contains no vertex of the triangulation. -/
theorem vertex_notMem_dualSpine (t : τ) (a : Fin 4) : g.vertex t a ∉ dualSpine g := by
  rw [TetrahedralGluing.vertex, mk_mem_dualSpine_iff]
  rintro ⟨i, j, hij, he, hmax⟩
  have h1 := hmax a
  change (Pi.single a 1 : Fin 4 → ℝ) a ≤ (Pi.single a 1 : Fin 4 → ℝ) i at h1
  change (Pi.single a 1 : Fin 4 → ℝ) i = (Pi.single a 1 : Fin 4 → ℝ) j at he
  rw [Pi.single_eq_same] at h1
  obtain rfl : i = a := by
    by_contra h
    rw [Pi.single_eq_of_ne h] at h1
    linarith
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at he
  exact one_ne_zero he

/-- Property. The dual spine is closed. -/
theorem isClosed_dualSpine : IsClosed (dualSpine g) := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
  intro t
  have : Sigma.mk t ⁻¹' (Quot.mk g.Glued ⁻¹' dualSpine g) =
      ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
        {x | x i = x j} ∩ ⋂ k, {x : stdSimplex ℝ (Fin 4) | x k ≤ x i} := by
    ext x
    simp only [Set.mem_preimage, mk_mem_dualSpine_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
  rw [this]
  have hc (i : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => (isClosed_eq (hc i) (hc j)).inter
      (isClosed_iInter fun k => isClosed_le (hc k) (hc i))

/-- Property. The centre of every tetrahedron is a vertex of the dual spine: near it the spine is a
cone over the six edges of a tetrahedron. -/
theorem centre_isVertex (t : τ) :
    ∃ h : Quot.mk g.Glued ⟨t, stdSimplex.barycenter⟩ ∈ dualSpine g,
      (⟨_, h⟩ : dualSpine g) ∈ spineVertices (dualSpine g) :=
  ⟨centre_mem g t, isSpinePointOfKind_centre g t⟩

end DualSpine

end Published2.DualSpine.BasicSanity
