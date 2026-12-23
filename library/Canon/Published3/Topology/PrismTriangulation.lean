/-
The staircase triangulation of the prism over a simplicial complex.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The staircase triangulation of a prism

The prism `Δⁿ × [0, 1]` over a simplex has the bottom vertices `v₀, …, vₙ` and the top vertices
`w₀, …, wₙ`. It is the union of the `n + 1` simplices `[v₀, …, vᵢ, wᵢ, …, wₙ]`, which go up a step
at the place `i` (`Published2.Prism.vertices`). These simplices fit together over all the simplices
of a complex with ordered vertices.

## Main definitions

* `Published3.prismComplex K`: the staircase triangulation of the prism over an ordered simplicial
  complex `K`.
-/

namespace Published3

/-- The **staircase triangulation** of the prism over a simplicial complex `K` with ordered
vertices, as an abstract simplicial complex. It has two copies `(v, 0)` and `(v, 1)` of every vertex
`v` of `K`, in the bottom and in the top. A set of them is a simplex if it lies over a simplex of
`K` and `v ≤ w` holds for all its bottom vertices `(v, 0)` and top vertices `(w, 1)`.

See more: standard textbooks -/
def prismComplex {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (V × Fin 2) where
  faces := {s | s.image Prod.fst ∈ K.faces ∧ ∀ v w, (v, 0) ∈ s → (w, 1) ∈ s → v ≤ w}
  isRelLowerSet_faces := fun _ ⟨h, h'⟩ ↦ ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces h).1,
    fun _ hts ht ↦ ⟨(K.isRelLowerSet_faces h).2 (Finset.image_subset_image hts) (ht.image _),
      fun v w hv hw ↦ h' v w (hts hv) (hts hw)⟩⟩
  singleton_mem v := ⟨K.singleton_mem v.1, by simp +contextual [Prod.ext_iff]⟩

end Published3
