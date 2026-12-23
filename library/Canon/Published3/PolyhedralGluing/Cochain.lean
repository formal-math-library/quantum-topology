/-
Cellular cochains of degree one on gluings of polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Vertex
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Cellular cohomology in degree one

A gluing of polyhedra is a cell decomposition of its manifold. A cochain of degree one gives a value
to every edge with a direction, that is, to every dart, and the opposite value to the edge with the
other direction.

## Main definitions

* `Published3.PolyhedralGluing.coboundary G A`: the coboundary of a function of the vertices.
* `Published3.PolyhedralGluing.oneCocycles G A`: the 1-cocycles with values in `A`.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) (A : Type*) [AddCommGroup A]

/-- The **coboundary** of a function of the vertices of a gluing of polyhedra: its change along
every edge, in the direction of the dart.

See more: standard notion (Friedl, Algebraic Topology I–VI, §74.2, Definition) -/
def coboundary : (G.Vertex → A) →+ D → A where
  toFun f d := f (G.vertexOf (G.next d)) - f (G.vertexOf d)
  map_zero' := funext fun _ => sub_zero 0
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _

/-- The **cellular 1-cocycles** of a gluing of polyhedra, with values in the abelian group `A`: the
functions of the edges with a direction that change their sign with the direction, and whose values
along the boundary of every face add up to zero.

See more: standard notion (Friedl, Algebraic Topology I–VI, §74.2, Definition) -/
def oneCocycles : AddSubgroup (D → A) where
  carrier := {φ | (∀ d, φ (G.flip d) = -φ d) ∧ (∀ d, G.glue d ≠ d → φ (G.glue d) = -φ d) ∧
    ∀ d, ∑ᶠ e ∈ {e | G.next.SameCycle d e}, φ e = 0}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := by
    refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩
    · simp [hφ.1, hψ.1, add_comm]
    · simp [hφ.2.1 d hd, hψ.2.1 d hd, add_comm]
    · exact (finsum_mem_add_distrib (Set.toFinite _)).trans (by rw [hφ.2.2, hψ.2.2, add_zero])
  neg_mem' {φ} hφ := by
    refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩
    · simp [hφ.1]
    · simp [hφ.2.1 d hd]
    · exact (finsum_mem_neg_distrib _ (Set.toFinite _)).trans (by rw [hφ.2.2, neg_zero])

end Published3.PolyhedralGluing
