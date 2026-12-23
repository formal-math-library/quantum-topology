import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Points of chosen components over a given point

A point of the base whose component is in the image of chosen components of a Kan fibration
lies strictly under a point of these components.

## Main results

* `TangleGeneral.Values.exists_vertex_of_mem_image`: a strict point over a point of the base.
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace TangleGeneral.Values

variable {A B : SSet.{u}}

/-- Over a point whose component is in the image of chosen components of a Kan fibration there
is a point of these components. -/
theorem exists_vertex_of_mem_image (r : A ⟶ B) [Fibration r] [SSet.KanComplex B]
    {U : Set (SSet.π₀ A)} {o : B _⦋0⦌} (h : SSet.π₀.mk o ∈ SSet.mapπ₀ r '' U) :
    ∃ y, r.app (op ⦋0⦌) y = o ∧ SSet.π₀.mk y ∈ U := by
  obtain ⟨c, hc, hco⟩ := h
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hco
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq B hco
  obtain ⟨W, hW, hWe⟩ := InfinityCat.exists_edge_of_fibration r y e.edge e.src_eq
  refine ⟨A.δ 0 W, ?_, ?_⟩
  · exact ((SSet.δ_naturality_apply r 0 W).trans
      (congrArg (fun z => B.δ 0 z) hWe)).trans e.tgt_eq
  · rwa [← show SSet.π₀.mk y = SSet.π₀.mk (A.δ 0 W) from
      SSet.π₀.sound (SSet.Edge.mk W hW rfl)]

end TangleGeneral.Values
