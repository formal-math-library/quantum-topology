/-
A Heegaard diagram with its basepoints exchanged for another family of basepoints.
-/
import Canon.Published2.AttachingCircles.Basic

/-!
# Heegaard diagrams with other basepoints

A Heegaard diagram of a knot in a three-manifold `Y` has two families of basepoints, `w` and `z`.
With either family alone its circles form a pointed Heegaard diagram of `Y`.  This file defines the
diagram that uses the second family.

## Main definition

* `Published2.SecondBasepoint.diagram D z`: the pointed diagram with the circles of `D` and the
  basepoints `z`.
-/

open FloerAnalysis Published2.AttachingCircles

namespace Published2.SecondBasepoint

/-- The pointed Heegaard diagram `(Σ, α, β, z)` that a diagram `(Σ, α, β, w, z)` with two families
of basepoints gives when the second family `z` is used in place of the first: the surface and the
circles are those of `D = (Σ, α, β, w)`, and the basepoints are the points `z`.  They have to be
basepoints for both families of circles: off all circles, with exactly one of them in every
component of the complement of the lower circles, and of the upper ones.

See more: ozsvath-szabo-knot-invariants p.19
Convention: any number of pairs of basepoints, one in the source; a point of `z` may also lie in `w`. -/
def diagram (D : PointedDiagram) (z : Fin D.k → D.Surface) (hα : IsPointedSet z D.lower)
    (hβ : IsPointedSet z D.upper) : PointedDiagram :=
  { D with
    w := z
    w_injective := fun m m' h => by
      have hm : z m ∉ ⋃ i, Set.range (D.lower i) := fun hz =>
        let ⟨i, hi⟩ := Set.mem_iUnion.1 hz
        Set.disjoint_left.1 (hα.isCircleSystem.2.2 i) hi ⟨m, rfl⟩
      exact (hα.existsUnique_mem (z m) hm).unique (mem_connectedComponentIn hm)
        (h ▸ mem_connectedComponentIn hm)
    w_notMem := fun m hz => hz.elim
      (fun h => let ⟨i, hi⟩ := Set.mem_iUnion.1 h
        Set.disjoint_left.1 (hα.isCircleSystem.2.2 i) hi ⟨m, rfl⟩)
      fun h => let ⟨j, hj⟩ := Set.mem_iUnion.1 h
        Set.disjoint_left.1 (hβ.isCircleSystem.2.2 j) hj ⟨m, rfl⟩
    lower_component := hα.existsUnique_mem
    upper_component := hβ.existsUnique_mem }

end Published2.SecondBasepoint
