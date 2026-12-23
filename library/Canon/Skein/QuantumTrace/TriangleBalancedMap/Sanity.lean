import Canon.Skein.QuantumTrace.TriangleBalancedMap

/-!
# Tests for the balanced maps `k_i` of the triangle

The values of `k_i` on the three edges, the agreement with the corner maps of a disjoint union of
triangles, and the place of the `k_i` in the module of balanced maps of the triangle: a map is
balanced when its three values add up to an even number, the indicator of one edge is not
balanced, and `k_0, k_1, k_2` form a basis of the module.
-/

namespace CombinatorialTriangulation.TriangleBalancedMapSanity

/-- `k_i` vanishes on the edge `e_i`. -/
theorem triangleBalancedMap_self (i : Fin 3) : (triangleBalancedMap i).1 ((), i) = 0 := by
  fin_cases i <;> rfl

/-- `k_i` takes the value `1` on the edge `e_{i+1}`. -/
theorem triangleBalancedMap_add_one (i : Fin 3) : (triangleBalancedMap i).1 ((), i + 1) = 1 := by
  fin_cases i <;> rfl

/-- `k_i` takes the value `1` on the edge `e_{i+2}`. -/
theorem triangleBalancedMap_add_two (i : Fin 3) : (triangleBalancedMap i).1 ((), i + 2) = 1 := by
  fin_cases i <;> rfl

/-- The values of `k_i` on the three edges of the triangle add up to `2`. -/
theorem triangleBalancedMap_sum (i : Fin 3) :
    (triangleBalancedMap i).1 ((), 0) + (triangleBalancedMap i).1 ((), 1) +
      (triangleBalancedMap i).1 ((), 2) = 2 := by
  fin_cases i <;> rfl

/-- The map `k_i` is the corner map at `i` of the only face of the triangle, the map that the
quantum trace of a triangle assigns to a corner arc. -/
theorem triangleBalancedMap_eq_cornerBalanced (i : Fin 3) :
    triangleBalancedMap i = cornerBalanced () i := by
  refine Subtype.ext (funext fun e ↦ ?_)
  obtain ⟨u, j⟩ := e
  fin_cases i <;> fin_cases j <;> rfl

/-- The maps `k_0, k_1, k_2` are pairwise distinct. -/
theorem triangleBalancedMap_injective : Function.Injective triangleBalancedMap := by
  intro i j h
  have h' := congrArg (fun k : (disjointTriangles Unit).balancedMaps ↦ k.1 ((), i)) h
  simp only [triangleBalancedMap_self] at h'
  by_contra hij
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd h' (by decide)

/-- A map on the edges of the triangle is balanced exactly when its three values add up to an
even number. -/
theorem mem_balancedMaps_triangle (k : (disjointTriangles Unit).Edge → ℤ) :
    k ∈ (disjointTriangles Unit).balancedMaps ↔ Even (k ((), 0) + k ((), 1) + k ((), 2)) :=
  ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- The map with value `1` on `e_i` and `0` on the two other edges, the values of `k_i`
exchanged, is not balanced. -/
theorem indicator_notMem_balancedMaps (i : Fin 3) :
    (fun e : (disjointTriangles Unit).Edge ↦ if e.2 = i then (1 : ℤ) else 0) ∉
      (disjointTriangles Unit).balancedMaps := by
  rw [mem_balancedMaps_triangle]
  fin_cases i <;> decide

/-- The maps `k_0, k_1, k_2` are linearly independent over the integers. -/
theorem linearIndependent_triangleBalancedMap : LinearIndependent ℤ triangleBalancedMap := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ j : Fin 3, g 0 * (if j = 0 then 0 else 1) + g 1 * (if j = 1 then 0 else 1) +
      g 2 * (if j = 2 then 0 else 1) = 0 := fun j ↦ by
    have h : (∑ i, g i • triangleBalancedMap i).1 ((), j) = 0 := by
      rw [hg]
      rfl
    rw [Fin.sum_univ_three] at h
    exact h
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> omega

/-- Every balanced map of the triangle is an integral combination of `k_0, k_1, k_2`: together
with their independence, the three maps form a basis of the module of balanced maps. -/
theorem span_range_triangleBalancedMap :
    Submodule.span ℤ (Set.range triangleBalancedMap) = ⊤ := by
  rw [Submodule.eq_top_iff']
  rintro ⟨k, hk⟩
  obtain ⟨s, hs⟩ := (mem_balancedMaps_triangle k).1 hk
  have e : (⟨k, hk⟩ : (disjointTriangles Unit).balancedMaps) =
      (s - k ((), 0)) • triangleBalancedMap 0 + (s - k ((), 1)) • triangleBalancedMap 1 +
        (s - k ((), 2)) • triangleBalancedMap 2 := by
    refine Subtype.ext (funext fun e ↦ ?_)
    obtain ⟨u, j⟩ := e
    have e0 : k ((), 0) = s - k ((), 1) + (s - k ((), 2)) := by omega
    have e1 : k ((), 1) = s - k ((), 0) + (s - k ((), 2)) := by omega
    have e2 : k ((), 2) = s - k ((), 0) + (s - k ((), 1)) := by omega
    change k ((), j) = (s - k ((), 0)) * (if j = 0 then 0 else 1) +
      (s - k ((), 1)) * (if j = 1 then 0 else 1) + (s - k ((), 2)) * (if j = 2 then 0 else 1)
    fin_cases j
    · simpa using e0
    · simpa using e1
    · simpa using e2
  rw [e]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

end CombinatorialTriangulation.TriangleBalancedMapSanity
