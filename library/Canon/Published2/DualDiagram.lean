/-
The dual of a pointed Heegaard diagram: its two families of circles interchanged.
-/
import Canon.FloerAnalysis.Diagram

/-!
# The dual of a pointed Heegaard diagram

Interchanging the two families of circles of a pointed Heegaard diagram of an oriented
three-manifold `Y` gives a pointed Heegaard diagram of `-Y`, the same manifold with the opposite
orientation.

## Main definition

* `Published2.dualDiagram D`: the diagram `D` with its two families of circles interchanged.
-/

namespace Published2

/-- The *dual* `(Σ, β, α, w)` of the pointed Heegaard diagram `(Σ, α, β, w)`: the diagram with the
same surface, with the same orientation and complex structure, and with the same basepoints, whose
lower circles are the upper circles of the given diagram and whose upper circles are its lower
circles.  If the given diagram is one of the oriented three-manifold `Y`, then its dual is a diagram
of `-Y`.

See more: hendricks-manolescu-involutive-heegaard-floer p.20
Convention: the orientation of the surface is kept; reversing it as well would give a diagram of `Y` again. -/
def dualDiagram (D : FloerAnalysis.PointedDiagram) : FloerAnalysis.PointedDiagram :=
  { D with
    lower := D.upper
    upper := D.lower
    lower_isSmoothEmbedding := D.upper_isSmoothEmbedding
    upper_isSmoothEmbedding := D.lower_isSmoothEmbedding
    lower_disjoint := D.upper_disjoint
    upper_disjoint := D.lower_disjoint
    transverse := fun i j s t h h₀ => D.transverse j i t s h.symm <| by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h₀ ⊢
      linarith
    w_notMem := fun m => by
      rw [Set.union_comm]
      exact D.w_notMem m
    lower_component := D.upper_component
    upper_component := D.lower_component }

end Published2
