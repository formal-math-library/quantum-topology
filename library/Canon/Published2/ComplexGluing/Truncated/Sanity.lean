/-
Tests of the gluing of truncated tetrahedra given by a simplicial complex.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.ComplexGluing.Basic.Sanity
import Canon.Published2.ComplexGluing.Truncated
import Canon.Published2.SimplicialComplex.Generated
import Canon.Published2.TruncatedComplex.Basic

/-!
# Tests of the gluing of truncated tetrahedra given by a simplicial complex

The truncated tetrahedra are the parts of the truncated polyhedron of the complex.  With one ideal
vertex four of the five tetrahedra in the boundary of a simplex of dimension four are truncated.
-/

namespace Published2.ComplexGluing.TruncatedSanity

variable {V : Type*}

/-- Property. Without ideal vertices no tetrahedron is truncated. -/
theorem not_truncated_empty {τ : Type} [Finite τ] {v : τ → Fin 4 ↪ V} (h : IsClosed v) (t : τ)
    (a : Fin 4) : ¬ (truncatedGluing h ∅).truncated t a :=
  fun ha => ha

open Geometry.SimplicialComplex in
/-- Link. The truncated tetrahedra of the gluing are the parts of the truncated polyhedron in the
tetrahedra of the complex. -/
theorem mem_truncatedTetrahedron_iff {τ : Type} [Finite τ] [DecidableEq V] {v : τ → Fin 4 ↪ V}
    (h : IsClosed v) (I : Set V) (t : τ) (x : stdSimplex ℝ (Fin 4)) :
    (x : Fin 4 → ℝ) ∈ truncatedTetrahedron ((truncatedGluing h I).truncated t) ↔
      ∑ a, Finsupp.single (v t a) (x a) ∈ TruncatedComplex.truncation
        (SimplicialComplex.generatedBy (Set.range fun t => Finset.univ.map (v t))) I := by
  have hval (k : Fin 4) : (∑ a, Finsupp.single (v t a) (x a)) (v t k) = x k := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k (fun a _ ha => ?_) (by simp),
      Finsupp.single_eq_same]
    exact Finsupp.single_eq_of_ne fun h => ha ((v t).injective h.symm)
  have hoff (w : V) (hw : w ∉ Finset.univ.map (v t)) :
      (∑ a, Finsupp.single (v t a) (x a)) w = 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun h => hw (by simp [h])
  have hmem : ∑ a, Finsupp.single (v t a) (x a) ∈ (SimplicialComplex.generatedBy
      (Set.range fun t => Finset.univ.map (v t))).realization.space := by
    refine (mem_space_onFinsupp _ _).2 ⟨Finset.univ.map (v t), ⟨by simp, _, ⟨t, rfl⟩, subset_rfl⟩,
      fun w => ?_, ?_, hoff⟩
    · by_cases hw : w ∈ Finset.univ.map (v t)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hw
        rw [hval]
        exact x.2.1 k
      · exact (hoff w hw).ge
    · rw [Finset.sum_map, Finset.sum_congr rfl fun k _ => hval k]
      exact x.2.2
  refine ⟨fun hx => ⟨hmem, fun w hw => ?_⟩, fun hx => ⟨x.2, fun k hk => ?_⟩⟩
  · by_cases hw' : w ∈ Finset.univ.map (v t)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hw'
      rw [hval]
      exact hx.2 k hw
    · rw [hoff w hw']
      norm_num
  · exact (hval k).symm.trans_le (hx.2 _ hk)

/-- Example. If the vertex `0` is ideal in the boundary of the simplex with the vertices `0`, `1`,
`2`, `3` and `4`, then the four tetrahedra `t` with this vertex are truncated there, at their vertex
number `0`, and at no other vertex.  The tetrahedron `1 2 3 4` is not truncated. -/
theorem truncated_boundary_iff (t : Fin 5) (a : Fin 4) :
    (truncatedGluing BasicSanity.isClosed_boundary {0}).truncated t a ↔ t ≠ 0 ∧ a = 0 :=
  (by decide : ∀ (t : Fin 5) (a : Fin 4), t.succAbove a = 0 ↔ t ≠ 0 ∧ a = 0) t a

end Published2.ComplexGluing.TruncatedSanity
