/-
The triangulated surface whose edges form the complete tripartite graph.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A triangular embedding of the complete tripartite graph

The complete tripartite graph `K_{n,n,n}` has three classes of `n` vertices, and two vertices are
joined by an edge when they belong to different classes.  For `n ≥ 2` it has a triangular embedding
with a cyclic symmetry: it lies in a closed orientable surface, and its complement consists of `2
n²` triangles.

## Main definition

* `Published3.tripartiteSurface n`: this triangulated surface, as a simplicial complex.
-/

namespace Published3

/-- The **cyclic triangular embedding of the complete tripartite graph** `K_{n,n,n}` in a closed
orientable surface, as a simplicial complex.  The vertices of each of the three classes are numbered
by the integers modulo `n`, and there is a triangle with one vertex of each class when their numbers
add up to `0` or to `1`. The simplices are the non-empty sets of vertices of such triangles.

See more: standard notion (Ringel and Youngs, Das Geschlecht des vollständigen dreifärbbaren Graphen)
Convention: the surface is meant for `n ≥ 2`; for `n = 1` the two triangles coincide, and for `n = 0` the classes are the integers and the complex is infinite. -/
def tripartiteSurface (n : ℕ) : AbstractSimplicialComplex (Fin 3 × ZMod n) where
  faces := {s | s.Nonempty ∧
    ∃ a : Fin 3 → ZMod n, (∑ k, a k = 0 ∨ ∑ k, a k = 1) ∧ ∀ v ∈ s, v.2 = a v.1}
  isRelLowerSet_faces := fun _ ⟨hs, a, ha, h⟩ =>
    ⟨hs, fun _ hts ht => ⟨ht, a, ha, fun v hv => h v (hts hv)⟩⟩
  singleton_mem := fun ⟨k, x⟩ => ⟨Finset.singleton_nonempty _,
    fun j => if j = k then x else if j = k + 1 then -x else 0,
    Or.inl (by fin_cases k <;> simp [Fin.sum_univ_three]), by simp⟩

end Published3
